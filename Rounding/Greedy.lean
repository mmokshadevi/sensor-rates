module

public import Rounding.Frozen

/-!
# A greedy vertex within one unit of every prescribed group sum

A larger priority is processed first. The exact conclusion in
`round_groups` uses an injective numerical priority, the difference
of consecutive ranks and a strict bound for every group.
-/

@[expose] public section

namespace SensorRates

open Finset
open scoped Classical
noncomputable section

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]


def earlier (w : ι → ℕ) (i : ι) := univ.filter (fun j => w i < w j)

def Greedy (f : Finset ι → ℝ) (y : ι → ℝ) : Prop :=
  ∃ w : ι → ℕ, Function.Injective w ∧
    ∀ i, y i = f (insert i (earlier w i)) - f (earlier w i)

variable {f : Finset ι → ℝ} {x y : ι → ℝ}

omit [DecidableEq ι] in
private theorem break_ties (r : ι → ℕ) :
    ∃ w : ι → ℕ, Function.Injective w ∧ ∀ i j, r i < r j → w i < w j := by
  let e := Fintype.equivFin ι
  let n := Fintype.card ι
  let w (i : ι) := r i * n + (e i).val
  have hm (i j : ι) (h : r i < r j) : w i < w j := by
    have hu := Nat.mul_le_mul_right n (show r i + 1 ≤ r j from h)
    rw [Nat.add_one_mul] at hu
    have he : (e i).val < n := (e i).isLt
    unfold w
    omega
  refine ⟨w,?_,hm⟩
  intro i j h
  have hr : r i = r j := by
    rcases lt_trichotomy (r i) (r j) with hh|hh|hh
    · exact (ne_of_lt (hm i j hh) h).elim
    · exact hh
    · exact (ne_of_lt (hm j i hh) h.symm).elim
  unfold w at h
  rw [hr] at h
  exact e.injective (Fin.ext (Nat.add_left_cancel h))

theorem greedy_of_singletons (h : Rank f) (b : Base f y)
    (hn : ¬(mobile (code (tight f y))).Nonempty) : Greedy f y := by
  let c := code (tight f y)
  obtain ⟨w,hw,hm⟩ := break_ties (fun i => (c i).card)
  have he (i j : ι) (hh : c i ⊆ c j) : i = j ∨ w i < w j := by
    by_cases h' : c i = c j
    · have h1 : j ∈ group c (c i) := mem_group.mpr h'.symm
      rw [alone (q:=c) (i:=i) (fun u => hn ⟨i,u⟩),mem_singleton] at h1
      exact .inl h1.symm
    exact .inr (hm i j (card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hh,h'⟩)))
  refine ⟨w,hw,?_⟩
  intro i
  have ear (a : ι) (ha : a ∈ earlier w i) (j : ι) (hh : c a ⊆ c j) :
      j ∈ earlier w i := by
    rcases he a j hh with rfl|hu
    · exact ha
    exact mem_filter.mpr ⟨mem_univ _,lt_trans (mem_filter.mp ha).2 hu⟩
  have hs := implied_tight h b (earlier w i) ear
  have ht : insert i (earlier w i) ∈ tight f y := by
    apply implied_tight h b
    intro a ha j hj
    rcases mem_insert.mp ha with ha|ha
    · subst a
      rcases he i j hj with h'|h'
      · exact mem_insert.mpr (.inl h'.symm)
      · exact mem_insert.mpr (.inr (mem_filter.mpr ⟨mem_univ _,h'⟩))
    exact mem_insert.mpr (.inr (ear a ha j hj))
  rw [← mem_tight.mp ht, ← mem_tight.mp hs]
  unfold mass
  rw [sum_insert (by simp [earlier])]
  ring

omit [Fintype κ] in
private theorem round_active (h : Rank f) (p : ι → κ) (A : Finset κ)
    (b : Base f x) :
    ∃ z, Base f z ∧ Greedy f z ∧ tight f x ⊆ tight f z ∧
      ∀ a ∈ A, |mass z (group p a) - mass x (group p a)| < 1 := by
  induction A using Finset.strongInductionOn generalizing x with
  | _ A ih =>
    obtain ⟨y,by',hxy,hg,hfix⟩ := freeze b p A
    by_cases hn : (mobile (code (tight f y))).Nonempty
    · obtain ⟨a,ha,hs⟩ := hfix.rigid.small_group hn
      obtain ⟨z,bz,hz,hyz,hgroup⟩ := ih (A.erase a) (erase_ssubset ha) by'
      refine ⟨z,bz,hz,hxy.trans hyz,?_⟩
      intro c hc
      rw [← hg c hc]
      by_cases he : c = a
      · subst c
        apply one_change h by' bz hyz
        simpa only [mem_group] using hs
      · exact hgroup c (mem_erase.mpr ⟨he,hc⟩)
    · refine ⟨y,by',greedy_of_singletons h by' hn,hxy,?_⟩
      intro c hc
      rw [hg c hc,sub_self,abs_zero]
      exact zero_lt_one

theorem round_groups (h : Rank f) (p : ι → κ) (b : Base f x) :
    ∃ z, Base f z ∧ Greedy f z ∧
      ∀ a, |mass z (group p a) - mass x (group p a)| < 1 := by
  obtain ⟨z,bz,hz,_,he⟩ := round_active h p univ b
  exact ⟨z,bz,hz,fun a => he a (mem_univ _)⟩

/-- After division by the number N of clock phases, every error is below 1/N. -/
theorem round_phases (h : Rank f) (p : ι → κ) (b : Base f x) {N : ℕ} (hn : 0 < N) :
    ∃ z, Base f z ∧ Greedy f z ∧
      ∀ a, |mass z (group p a) / N - mass x (group p a) / N| < 1 / (N : ℝ) := by
  obtain ⟨z,bz,hz,he⟩ := round_groups h p b
  refine ⟨z,bz,hz,?_⟩
  intro a
  have hp : (0:ℝ) < N := by exact_mod_cast hn
  rw [← sub_div,abs_div,abs_of_pos hp]
  exact (div_lt_div_iff_of_pos_right hp).mpr (he a)

end
end SensorRates
