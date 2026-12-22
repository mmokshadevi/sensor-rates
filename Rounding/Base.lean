module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Max
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Union
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp

/-!
# Rounding grouped sums in a real polymatroid base

A tight set consumes all the rank allowed by the submodular function.
A direction that preserves all current tight sums and all designated
group sums can be followed until at least one more constraint is tight.
-/

@[expose] public section

namespace SensorRates

open Finset
open scoped Classical
noncomputable section

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [DecidableEq κ]


def mass (x : ι → ℝ) (s : Finset ι) : ℝ := ∑ i ∈ s, x i

structure Rank (f : Finset ι → ℝ) : Prop where
  normal : f ∅ = 0
  mono : ∀ a b, a ⊆ b → f a ≤ f b
  submod : ∀ a b, f (a ∪ b) + f (a ∩ b) ≤ f a + f b
  unit : ∀ i, f {i} ≤ 1

structure Base (f : Finset ι → ℝ) (x : ι → ℝ) : Prop where
  cap : ∀ s, mass x s ≤ f s
  full : mass x univ = f univ

def tight (f : Finset ι → ℝ) (x : ι → ℝ) : Finset (Finset ι) :=
  univ.filter (fun s => mass x s = f s)

def group (p : ι → κ) (a : κ) : Finset ι := univ.filter (fun i => p i = a)

def Preserves (C : Finset (Finset ι)) (v : ι → ℝ) : Prop :=
  ∀ s ∈ C, mass v s = 0

def Fixed (f : Finset ι → ℝ) (x : ι → ℝ) (p : ι → κ) (A : Finset κ) : Prop :=
  ∀ v : ι → ℝ, Preserves (tight f x) v → (∀ a ∈ A, mass v (group p a) = 0) → v = 0

variable {f : Finset ι → ℝ} {x y : ι → ℝ} {p : ι → κ} {A : Finset κ}

omit [DecidableEq ι] in
@[simp] theorem mem_group {i : ι} {a : κ} : i ∈ group p a ↔ p i = a := by
  simp [group]

omit [DecidableEq ι] in
@[simp] theorem mem_tight {s : Finset ι} : s ∈ tight f x ↔ mass x s = f s := by
  simp [tight]

omit [Fintype ι] [DecidableEq ι] in
@[simp] theorem mass_singleton (z : ι → ℝ) (i : ι) : mass z {i} = z i := by
  simp [mass]

theorem Base.bounds (h : Rank f) (b : Base f x) (i : ι) : 0 ≤ x i ∧ x i ≤ 1 := by
  have he : mass x (univ.erase i) + x i = f univ :=
    (sum_erase_add _ x (mem_univ i)).trans b.full
  have hlo := (b.cap (univ.erase i)).trans (h.mono _ _ (erase_subset _ _))
  have hhi := (b.cap {i}).trans (h.unit i)
  rw [mass_singleton] at hhi
  exact ⟨by linarith,hhi⟩

theorem Base.closed (h : Rank f) (b : Base f x) {a c : Finset ι}
    (ha : a ∈ tight f x) (hc : c ∈ tight f x) :
    a ∪ c ∈ tight f x ∧ a ∩ c ∈ tight f x := by
  have he : mass x (a ∪ c) + mass x (a ∩ c) = mass x a + mass x c :=
    Finset.sum_union_inter
  rw [mem_tight] at ha hc
  rw [mem_tight,mem_tight]
  constructor <;> linarith only [he,ha,hc,b.cap (a ∪ c),b.cap (a ∩ c),h.submod a c]

omit [Fintype ι] [DecidableEq ι] in
theorem step_sum (x v : ι → ℝ) (t : ℝ) (s : Finset ι) :
    mass (fun i => x i + t*v i) s = mass x s + t * mass v s := by
  unfold mass
  rw [sum_add_distrib,Finset.mul_sum]

private theorem positive_set (b : Base f x) {v : ι → ℝ}
    (h : Preserves (tight f x) v) (hv : v ≠ 0) : ∃ s : Finset ι, 0 < mass v s := by
  obtain ⟨i,hi⟩ : ∃ i, v i ≠ 0 := by
    by_contra! h0
    exact hv (funext h0)
  rcases lt_or_gt_of_ne hi with hn|hp
  · have hh := h univ (mem_tight.mpr b.full)
    have he : mass v (univ.erase i) + v i = mass v univ := sum_erase_add _ v (mem_univ i)
    exact ⟨univ.erase i, by linarith⟩
  · exact ⟨{i}, by simpa⟩

private theorem advance (b : Base f x) {v : ι → ℝ}
    (h : Preserves (tight f x) v) (hv : v ≠ 0) :
    ∃ t : ℝ, Base f (fun i => x i + t * v i) ∧
      tight f x ⊂ tight f (fun i => x i + t * v i) := by
  let L := univ.filter (fun s : Finset ι => 0 < mass v s)
  let ratio (s : Finset ι) := (f s - mass x s) / mass v s
  obtain ⟨u,hu⟩ := positive_set b h hv
  obtain ⟨a,ha,hmin⟩ := exists_min_image L ratio
    ⟨u,mem_filter.mpr ⟨mem_univ _,hu⟩⟩
  have hp := (mem_filter.mp ha).2
  have hn : 0 ≤ ratio a := div_nonneg (sub_nonneg.mpr (b.cap a)) hp.le
  have eq (s : Finset ι) (hs : s ∈ tight f x) :
      mass (fun i => x i + ratio a * v i) s = f s := by
    rw [step_sum,h s hs,mul_zero,add_zero,mem_tight.mp hs]
  refine ⟨ratio a,⟨?_,eq univ (mem_tight.mpr b.full)⟩,?_,?_⟩
  · intro s
    rw [step_sum]
    by_cases hz : 0 < mass v s
    · have ht := hmin s (mem_filter.mpr ⟨mem_univ _,hz⟩)
      have hd : ratio a * mass v s ≤ f s - mass x s := (le_div_iff₀ hz).mp ht
      linarith
    · linarith [b.cap s,mul_nonpos_of_nonneg_of_nonpos hn (le_of_not_gt hz)]
  · exact fun s hs => mem_tight.mpr (eq s hs)
  · intro hsub
    have hh : a ∈ tight f (fun i => x i + ratio a * v i) := by
      rw [mem_tight,step_sum]
      unfold ratio
      rw [div_mul_cancel₀ _ (ne_of_gt hp)]
      ring
    exact (ne_of_gt hp) (h a (hsub hh))

/-- Keep the named group totals and every tight constraint, while
eliminating all directions that would preserve them simultaneously. -/
theorem freeze (b : Base f x) (p : ι → κ) (A : Finset κ) :
    ∃ y, Base f y ∧ tight f x ⊆ tight f y ∧
     (∀ a ∈ A, mass y (group p a) = mass x (group p a)) ∧ Fixed f y p A := by
  classical
  let good (y : ι → ℝ) : Prop := Base f y ∧ tight f x ⊆ tight f y ∧
    ∀ a ∈ A, mass y (group p a) = mass x (group p a)
  let C := (univ : Finset (Finset (Finset ι))).filter
    (fun t => ∃ y, good y ∧ tight f y = t)
  have hc (z : ι → ℝ) (hz : good z) : tight f z ∈ C :=
    mem_filter.mpr ⟨mem_univ _,z,hz,rfl⟩
  obtain ⟨t,ht,hm⟩ := exists_max_image C Finset.card
    ⟨tight f x, hc x ⟨b,Subset.rfl,fun _ _ => rfl⟩⟩
  obtain ⟨y,hy,rfl⟩ := (mem_filter.mp ht).2
  refine ⟨y,hy.1,hy.2.1,hy.2.2,?_⟩
  intro v hv hg
  by_contra hne
  obtain ⟨r,hr,hlt⟩ := advance hy.1 hv hne
  have hu : good (fun i => y i + r * v i) := by
    refine ⟨hr,hy.2.1.trans hlt.1,?_⟩
    intro a ha
    rw [step_sum,hg a ha,mul_zero,add_zero,hy.2.2 a ha]
  exact (not_le_of_gt (card_lt_card hlt)) (hm _ (hc _ hu))

end
end SensorRates
