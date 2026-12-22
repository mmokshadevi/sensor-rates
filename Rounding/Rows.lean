module
public import Rounding.Phases
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Exact selection of linear observations with integer group quotas

Given abstract vectors (typically rows of a finite sensing matrix), a
greedy order accepts precisely those that increase rank. The strict
one-unit inequality makes integral caps exact.
-/

@[expose] public section
namespace SensorRates

open Finset
open scoped Classical
noncomputable section

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]


variable (K : Type) [Field K] {V : Type} [AddCommGroup V] [Module K V] [FiniteDimensional K V]

open Module

def space (L : ι → V) (s : Finset ι) : Submodule K V :=
  Submodule.span K (L '' (s : Set ι))

def dim (L : ι → V) (s : Finset ι) : ℕ := finrank K (space K L s)

def rowRank (L : ι → V) (s : Finset ι) : ℝ := (dim K L s : ℝ)

variable {L : ι → V} {s t : Finset ι}

omit [Fintype ι] [DecidableEq ι] [FiniteDimensional K V] in
theorem space_mono (h : s ⊆ t) : space K L s ≤ space K L t :=
  Submodule.span_mono (Set.image_mono h)

omit [Fintype ι] [DecidableEq ι] [FiniteDimensional K V] in
theorem in_space {i : ι} (h : i ∈ s) : L i ∈ space K L s :=
  Submodule.subset_span (Set.mem_image_of_mem L h)

omit [Fintype ι] [DecidableEq ι] [FiniteDimensional K V] in
theorem dim_card (L : ι → V) (s : Finset ι) : dim K L s ≤ s.card := by
  classical
  have he : space K L s = Submodule.span K (↑(s.image L) : Set V) := by
    rw [space,coe_image]
  rw [dim,he]
  exact (finrank_span_finset_le_card (R := K) (s.image L)).trans card_image_le

omit [Fintype ι] in
theorem rows_submodular (L : ι → V) : Rank (rowRank K L) := by
  constructor
  · have hh : dim K L ∅ = 0 := Nat.eq_zero_of_le_zero ((dim_card K L ∅).trans (by simp))
    unfold rowRank
    rw [hh,Nat.cast_zero]
  · intro s t h
    exact Nat.cast_le.mpr (Submodule.finrank_mono (space_mono K h))
  · intro s t
    have hu : space K L (s ∪ t) = space K L s ⊔ space K L t := by
      rw [space,coe_union,Set.image_union, Submodule.span_union]
      rfl
    have hi : space K L (s ∩ t) ≤ space K L s ⊓ space K L t :=
      le_inf (space_mono K inter_subset_left) (space_mono K inter_subset_right)
    have hh := Submodule.finrank_sup_add_finrank_inf_eq (space K L s) (space K L t)
    have h : dim K L (s ∪ t) + dim K L (s ∩ t) ≤ dim K L s + dim K L t := by
      unfold dim
      rw [hu, ←hh]
      exact Nat.add_le_add_left (Submodule.finrank_mono hi) _
    unfold rowRank
    exact_mod_cast h
  · intro i
    have h : dim K L {i} ≤ 1 := by simpa using dim_card K L {i}
    unfold rowRank
    exact_mod_cast h

def takeRows (z : ι → ℝ) : Finset ι := univ.filter (fun i => 0 < z i)

omit [Fintype ι] [DecidableEq ι] in
theorem collected {z : ι → ℝ} (h : ∀ i, z i = 0 ∨ z i = 1) (s : Finset ι) :
    mass z s = ((s.filter (fun i => 0 < z i)).card:ℝ) := by
  have he : mass z s = ∑ i ∈ s, if 0 < z i then (1:ℝ) else 0 := by
    apply Finset.sum_congr rfl
    intro i _
    rcases h i with hz|hz <;> simp [hz]
  simp [he]

theorem increments_binary {z : ι → ℝ} (b : Base (rowRank K L) z) (hg : Greedy (rowRank K L) z) :
    ∀ i, z i = 0 ∨ z i = 1 := by
  obtain ⟨w,_,hw⟩ := hg
  intro i
  obtain ⟨hl,hu⟩ := b.bounds (rows_submodular K L) i
  have hs : (dim K L (insert i (earlier w i)):ℝ) = dim K L (earlier w i) + z i := by
    have he := hw i
    unfold rowRank at he
    linarith
  have hn : dim K L (earlier w i) ≤ dim K L (insert i (earlier w i)) := by
    exact_mod_cast (show (dim K L (earlier w i):ℝ) ≤ dim K L (insert i (earlier w i)) by linarith)
  have he : dim K L (insert i (earlier w i)) ≤ dim K L (earlier w i)+1 := by
    exact_mod_cast (show (dim K L (insert i (earlier w i)):ℝ) ≤ dim K L (earlier w i)+1 by linarith)
  have hh : dim K L (insert i (earlier w i)) = dim K L (earlier w i) ∨
      dim K L (insert i (earlier w i)) = dim K L (earlier w i)+1 := by omega
  rcases hh with hh|hh <;> rw [hh] at hs
  · exact Or.inl (by linarith)
  · push_cast at hs
    exact Or.inr (by linarith)

theorem greedy_span {z : ι → ℝ} (b : Base (rowRank K L) z)
    (hg : Greedy (rowRank K L) z) : space K L (takeRows z) = space K L univ := by
  classical
  obtain ⟨w,_,hw⟩ := hg
  let T := space K L (takeRows z)
  have he : ∀ i, L i ∈ T := by
    by_contra! h
    obtain ⟨j,hj⟩ := h
    let bad := univ.filter (fun i => L i ∉ T)
    obtain ⟨i,hi,hm⟩ := exists_max_image bad w ⟨j,mem_filter.mpr ⟨mem_univ _,hj⟩⟩
    have h0 : L i ∉ T := (mem_filter.mp hi).2
    have hu : space K L (earlier w i) ≤ T := by
      apply Submodule.span_le.mpr
      rintro _ ⟨k,hk,rfl⟩
      by_contra hn
      exact (not_le_of_gt (mem_filter.mp hk).2) (hm k (mem_filter.mpr ⟨mem_univ _,hn⟩))
    have hne : ¬0 < z i := fun hi' => h0 (in_space K (mem_filter.mpr ⟨mem_univ _,hi'⟩))
    have hz : z i = 0 := le_antisymm (le_of_not_gt hne) (b.bounds (rows_submodular K L) i).1
    have hr := hw i
    rw [hz,eq_comm,sub_eq_zero] at hr
    unfold rowRank at hr
    have hs : space K L (earlier w i) = space K L (insert i (earlier w i)) :=
      Submodule.eq_of_le_of_finrank_eq (space_mono K (subset_insert _ _)) (Nat.cast_injective hr.symm)
    rw [hs] at hu
    exact h0 (hu (in_space K (mem_insert_self _ _)))
  apply le_antisymm (space_mono K (subset_univ _))
  apply Submodule.span_le.mpr
  rintro _ ⟨i,_,rfl⟩
  exact he i

end
end SensorRates
