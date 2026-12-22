module

public import Rounding.Budget

/-!
# Grouped rank cuts imply the existence of a suitable ordering

We allow arbitrary nonnegative real caps on a partition of the ground set.
No integrality or strict feasibility is needed.
-/

@[expose] public section

namespace SensorRates

open Finset
open scoped Classical
noncomputable section

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]


variable {f : Finset ι → ℝ} {x : ι → ℝ} {p : ι → κ} {r : κ → ℝ}

def flag (i j : ι) : ℝ := if j = i then 1 else 0

omit [Fintype ι] in
theorem flag_mass (s : Finset ι) (i : ι) : mass (flag i) s = if i ∈ s then 1 else 0 := by
  simp [mass,flag]

omit [Fintype ι] in
theorem transfer_mass (s : Finset ι) (i j : ι) :
    mass (fun a => flag i a - flag j a) s =
      (if i ∈ s then 1 else 0) - (if j ∈ s then 1 else 0) := by
  simp [mass,flag,Finset.sum_sub_distrib]

omit [Fintype κ] in
theorem largest (h : Rank f) (b : Best f p r x) :
    ∃ T ∈ tight f x, ∀ s ∈ tight f x, s ⊆ T := by
  have he : (∅ : Finset ι) ∈ tight f x := mem_tight.mpr (by simp [mass,h.normal])
  obtain ⟨T,ht,hm⟩ := exists_max_image (tight f x) Finset.card ⟨∅,he⟩
  refine ⟨T,ht,?_⟩
  intro s hs
  have hu : T ∪ s ∈ tight f x := by
    have hh : mass x (T ∪ s) + mass x (T ∩ s) = mass x T + mass x s :=
      Finset.sum_union_inter
    rw [mem_tight] at ht hs ⊢
    linarith only [ht,hs,hh,b.permit.1 (T ∩ s),b.permit.1 (T ∪ s),h.submod T s]
  have heq : T = T ∪ s := eq_of_subset_of_card_le subset_union_left (hm _ hu)
  exact (heq.symm ▸ (subset_union_right : s ⊆ T ∪ s))

omit [Fintype κ] in
/-- If an index belongs to no tight rank inequality, its group has used
its entire cap. Otherwise we could increase that coordinate alone. -/
theorem Best.used (b : Best f p r x) (i : ι)
    (hi : ∀ s ∈ tight f x, i ∉ s) : mass x (group p (p i)) = r (p i) := by
  by_contra hn
  have hlt : 0 < r (p i) - mass x (group p (p i)) :=
    sub_pos.mpr (lt_of_le_of_ne (b.permit.2.1 _) hn)
  have hv : ∀ s ∈ tight f x, mass (flag i) s ≤ 0 := by
    intro s hs
    rw [flag_mass,ite_eq_right (hi s hs)]
  obtain ⟨t,ht,hu⟩ := local_step b.permit.1 (flag i) hv
  let d := min t (r (p i) - mass x (group p (p i)))
  have hd : 0 < d := lt_min ht hlt
  let y (a : ι) := x a + d * flag i a
  have hy : mass y univ = mass x univ + d := by
    unfold y
    rw [step_sum,flag_mass,ite_eq_left (mem_univ i),mul_one]
  have hp : Permit f p r y := by
    refine ⟨(hu _ hd (min_le_left _ _)).1,?_,by linarith [b.permit.2.2]⟩
    intro a
    unfold y
    rw [step_sum,flag_mass]
    by_cases h : i ∈ group p a
    · rw [ite_eq_left h,mul_one,← mem_group.mp h]
      have := show d ≤ r (p i) - mass x (group p (p i)) from min_le_right _ _
      linarith
    · rw [ite_eq_right h,mul_zero,add_zero]
      exact b.permit.2.1 _
  linarith [b.optimum y hp]

omit [Fintype κ] in
/-- If one coordinate can increase, every other member of the same
group also belongs to no tight set. Transfer a small amount to the
first coordinate and use minimality of the tight family. -/
theorem Best.transfer (b : Best f p r x) (i j : ι) (he : p i = p j)
    (hi : ∀ s ∈ tight f x, i ∉ s) : ∀ s ∈ tight f x, j ∉ s := by
  intro s hs hj
  let v (k : ι) := flag i k - flag j k
  have hv : ∀ t ∈ tight f x, mass v t ≤ 0 := by
    intro t ht
    unfold v
    rw [transfer_mass,ite_eq_right (hi t ht)]
    split <;> norm_num
  obtain ⟨d,hd,hu⟩ := local_step b.permit.1 v hv
  let y (k : ι) := x k + d * v k
  have hy : mass y univ = mass x univ := by
    unfold y v
    rw [step_sum,transfer_mass]
    simp
  have hp : Permit f p r y := by
    refine ⟨(hu _ hd le_rfl).1,?_,hy.symm ▸ b.permit.2.2⟩
    intro a
    unfold y v
    rw [step_sum,transfer_mass]
    simp only [mem_group,he,sub_self,mul_zero,add_zero]
    exact b.permit.2.1 a
  apply b.minimal y hp hy
  refine ⟨(hu _ hd le_rfl).2,?_⟩
  intro he'
  have hey := mem_tight.mp (he' hs)
  change mass y s = f s at hey
  unfold y v at hey
  rw [step_sum,transfer_mass,ite_eq_right (hi s hs),ite_eq_left hj] at hey
  linarith [mem_tight.mp hs]

omit [DecidableEq ι] [Fintype κ] in
theorem sum_parts (y : ι → ℝ) (p : ι → κ) (A : Finset κ) :
    ∑ a ∈ A, mass y (group p a) = mass y (parts p A) := by
  unfold parts group mass
  simp_rw [sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  simp

/-- A special case of the polymatroid intersection min-max identity. -/
theorem tight_cut (h : Rank f) (b : Best f p r x) :
    ∃ A : Finset κ, mass x univ = f (parts p A) + mass r (univ \ A) := by
  obtain ⟨T,hT,ht⟩ := largest h b
  let A := univ.filter (fun a => group p a ⊆ T)
  have he : T = parts p A := by
    ext j
    simp only [parts,A,mem_filter,mem_univ,true_and]
    constructor
    · intro hj i hi
      by_contra hu
      exact b.transfer i j (mem_group.mp hi) (fun s hs hm => hu (ht s hs hm)) T hT hj
    · exact fun hsub => hsub (mem_group.mpr rfl)
  have hs (a : κ) (ha : a ∈ univ \ A) : mass x (group p a) = r a := by
    have hn : ¬group p a ⊆ T := fun hu => (mem_sdiff.mp ha).2 (mem_filter.mpr ⟨mem_univ _,hu⟩)
    obtain ⟨i,hi,hne⟩ := Finset.not_subset.mp hn
    rw [← mem_group.mp hi]
    exact b.used i (fun s hs hm => hne (ht s hs hm))
  refine ⟨A,?_⟩
  have hh := Finset.sum_sdiff (f:=fun a => mass x (group p a)) (subset_univ A)
  rw [sum_parts x p A, ← he,mem_tight.mp hT,Finset.sum_congr rfl hs,
      sum_groups p univ x (by simp)] at hh
  unfold mass
  rw [← he]
  exact hh.symm.trans (add_comm _ _)

theorem lift_caps (h : Rank f) (p : ι → κ) (hr : ∀ a, 0 ≤ r a)
    (cuts : ∀ A : Finset κ, f univ ≤ f (parts p A) + mass r (univ \ A)) :
    ∃ z, Base f z ∧ ∀ a, mass z (group p a) ≤ r a := by
  obtain ⟨x,hx⟩ := best_exists h p hr
  obtain ⟨T,ht⟩ := tight_cut h hx
  exact ⟨x, ⟨hx.permit.1,le_antisymm (hx.permit.1 univ) (by rw [ht]; exact cuts T)⟩,
    hx.permit.2.1⟩

/-- This is the finite combinatorial step used in the rate theorem.
Any feasible grouped budget admits an order whose increments exceed
each budget by strictly less than one unit. -/
theorem order_with_caps (h : Rank f) (p : ι → κ) (hr : ∀ a, 0 ≤ r a)
    (cuts : ∀ A : Finset κ, f univ ≤ f (parts p A) + mass r (univ \ A)) :
    ∃ z, Base f z ∧ Greedy f z ∧ ∀ a, mass z (group p a) < r a + 1 := by
  obtain ⟨x,b,hx⟩ := lift_caps h p hr cuts
  obtain ⟨z,hz,hg,he⟩ := round_groups h p b
  exact ⟨z,hz,hg,fun a => by linarith [(abs_lt.mp (he a)).2,hx a]⟩

end
end SensorRates
