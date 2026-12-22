module

public import Rounding.Greedy
public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Algebra.Monoid

/-!
# Lifting aggregate budgets to the expanded set of phases

Maximize the total subject to the rank inequalities and the group caps.
Among maximizers, pick one with the fewest tight rank inequalities.
The union of its tight sets is a union of whole groups. Every other
group has attained its cap. This proves the required min-cut equality.
-/

@[expose] public section

namespace SensorRates

open Finset
open scoped Classical
noncomputable section

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]


variable {f : Finset ι → ℝ} {x y : ι → ℝ} {p : ι → κ} {r : κ → ℝ}

def parts (p : ι → κ) (A : Finset κ) := univ.filter (fun i => p i ∈ A)

def Permit (f : Finset ι → ℝ) (p : ι → κ) (r : κ → ℝ) (x : ι → ℝ) : Prop :=
  (∀ s, mass x s ≤ f s) ∧ (∀ a, mass x (group p a) ≤ r a) ∧ 0 ≤ mass x univ

structure Best (f : Finset ι → ℝ) (p : ι → κ) (r : κ → ℝ) (x : ι → ℝ) : Prop where
  permit : Permit f p r x
  optimum : ∀ y, Permit f p r y → mass y univ ≤ mass x univ
  minimal : ∀ y, Permit f p r y → mass y univ = mass x univ → ¬tight f y ⊂ tight f x

omit [Fintype ι] [DecidableEq ι] in
theorem continuous_mass (s : Finset ι) : Continuous (fun x : ι → ℝ => mass x s) :=
  continuous_finsetSum s (fun i _ => continuous_apply i)

omit [Fintype κ] in
theorem best_exists (h : Rank f) (p : ι → κ) (hr : ∀ a, 0 ≤ r a) :
    ∃ x, Best f p r x := by
  let L : Set (ι → ℝ) := {x | Permit f p r x}
  have closed : IsClosed L := by
    have hu : L = (⋂ s, {x : ι → ℝ | mass x s ≤ f s}) ∩
        ((⋂ a, {x : ι → ℝ | mass x (group p a) ≤ r a}) ∩ {x | 0 ≤ mass x univ}) := by
      ext x
      simp only [L,Permit,Set.mem_ofPred_eq,Set.mem_iInter,Set.mem_inter_iff]
    rw [hu]
    exact (isClosed_iInter (fun s => isClosed_le (continuous_mass s) continuous_const)).inter
      ((isClosed_iInter (fun a => isClosed_le (continuous_mass (group p a)) continuous_const)).inter
      (isClosed_le continuous_const (continuous_mass _)))
  have compact : IsCompact L := by
    have box := isCompact_pi_infinite
      (s := fun _ : ι => Set.Icc (-(f univ)) (1:ℝ)) (fun _ => isCompact_Icc)
    apply box.of_isClosed_subset closed
    intro x hx i
    obtain ⟨hb,_,ht⟩ := (show Permit f p r x from hx)
    have hu : mass x (univ.erase i) + x i = mass x univ := sum_erase_add _ _ (mem_univ i)
    have hv := (hb (univ.erase i)).trans (h.mono _ _ (erase_subset _ _))
    exact ⟨by linarith, by simpa using (hb {i}).trans (h.unit i)⟩
  have ne : L.Nonempty := by
    refine ⟨0,fun s => ?_,fun a => ?_,?_⟩
    · simpa [mass,h.normal] using h.mono ∅ s (empty_subset _)
    · simpa [mass] using hr a
    · simp [mass]
  obtain ⟨z,hz,hmax⟩ := compact.exists_isMaxOn ne (continuous_mass univ).continuousOn
  let C := (univ : Finset (Finset (Finset ι))).filter (fun T => ∃ y ∈ L,
    mass y univ = mass z univ ∧ tight f y = T)
  have hc (y : ι → ℝ) (hy : y ∈ L) (he : mass y univ = mass z univ) : tight f y ∈ C :=
    mem_filter.mpr ⟨mem_univ _,y,hy,he,rfl⟩
  obtain ⟨T,ht,hm⟩ := exists_min_image C Finset.card ⟨tight f z,hc z hz rfl⟩
  obtain ⟨x,hx,he,rfl⟩ := (mem_filter.mp ht).2
  refine ⟨x,hx,?_,?_⟩
  · intro y hy
    rw [he]
    exact hmax hy
  · intro y hy hy' hs
    exact (not_le_of_gt (card_lt_card hs)) (hm _ (hc y hy (hy'.trans he)))

omit [DecidableEq ι] in
theorem local_step (hb : ∀ s, mass x s ≤ f s) (v : ι → ℝ)
    (hv : ∀ s ∈ tight f x, mass v s ≤ 0) :
    ∃ t : ℝ, 0 < t ∧ ∀ u : ℝ, 0 < u → u ≤ t →
      (∀ s, mass (fun i => x i + u*v i) s ≤ f s) ∧
      tight f (fun i => x i + u*v i) ⊆ tight f x := by
  let bound (s : Finset ι) :=
    if 0 < mass v s then (f s - mass x s) / mass v s / 2 else 1
  have hb' (s : Finset ι) (h : 0 < mass v s) : 0 < f s - mass x s := by
    apply sub_pos.mpr
    exact lt_of_le_of_ne (hb s) (fun e => (not_le_of_gt h) (hv s (mem_tight.mpr e)))
  have hp (s : Finset ι) : 0 < bound s := by
    unfold bound
    split
    · rename_i h
      have hh := hb' s h
      positivity
    · exact zero_lt_one
  obtain ⟨a,_,hm⟩ := exists_min_image univ bound univ_nonempty
  refine ⟨bound a,hp a,?_⟩
  intro u hu ht
  have less (s : Finset ι) (hv' : 0 < mass v s) :
      mass (fun i => x i + u*v i) s < f s := by
    have hi := ht.trans (hm s (mem_univ _))
    unfold bound at hi
    rw [ite_eq_left hv'] at hi
    have hpos := div_pos (hb' s hv') hv'
    have hmul := (lt_div_iff₀ hv').mp (show u < (f s - mass x s) / mass v s by linarith)
    rw [step_sum]
    linarith
  constructor
  · intro s
    by_cases h : 0 < mass v s
    · exact (less s h).le
    rw [step_sum]
    linarith [hb s,mul_nonpos_of_nonneg_of_nonpos hu.le (le_of_not_gt h)]
  · intro s hs
    rw [mem_tight] at hs ⊢
    by_cases h : 0 < mass v s
    · exact False.elim ((less s h).ne hs)
    rw [step_sum] at hs
    linarith [hb s,mul_nonpos_of_nonneg_of_nonpos hu.le (le_of_not_gt h)]

end
end SensorRates
