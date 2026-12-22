module

public import Rounding.Blocks

/-!
# Tight sets, fixed coordinates and the greedy order

An index is mobile here when another index has exactly the same membership
in every tight set. A singleton block stays fixed on all smaller faces.
-/

@[expose] public section

namespace SensorRates

open Finset
open scoped Classical
noncomputable section

variable {ι κ : Type} [Fintype ι] [DecidableEq ι]


variable {f : Finset ι → ℝ} {x y : ι → ℝ}

/-- Any set closed under implications from membership in tight sets is tight. -/
theorem implied_tight (h : Rank f) (b : Base f x) (s : Finset ι)
    (hc : ∀ i ∈ s, ∀ j, code (tight f x) i ⊆ code (tight f x) j → j ∈ s) :
    s ∈ tight f x := by
  let T := tight f x
  have he : ∅ ∈ T := mem_tight.mpr (by simp [mass,h.normal])
  obtain ⟨u,hu,hmax⟩ := exists_max_image (T.filter (fun t => t ⊆ s)) Finset.card
    ⟨∅,mem_filter.mpr ⟨he,empty_subset _⟩⟩
  obtain ⟨htu,hus⟩ := mem_filter.mp hu
  suffices hh : s ⊆ u from (Subset.antisymm hh hus).symm ▸ htu
  intro i hi
  have ht : univ ∈ T := mem_tight.mpr b.full
  obtain ⟨v,hv,hmin⟩ := exists_min_image (code T i) Finset.card
    ⟨univ,mem_code.mpr ⟨ht,mem_univ i⟩⟩
  obtain ⟨htv,hiv⟩ := mem_code.mp hv
  have vs : v ⊆ s := by
    intro j hj
    apply hc i hi j
    intro a ha
    obtain ⟨ha',hia⟩ := mem_code.mp ha
    have hu' := (b.closed h htv ha').2
    have hl := hmin (v ∩ a) (mem_code.mpr ⟨hu',mem_inter.mpr ⟨hiv,hia⟩⟩)
    have heq : v ∩ a = v := eq_of_subset_of_card_le inter_subset_left hl
    exact mem_code.mpr ⟨ha',(mem_inter.mp (show j ∈ v ∩ a by rw [heq]; exact hj)).2⟩
  have hg := hmax (u ∪ v) (mem_filter.mpr ⟨(b.closed h htu htv).1, union_subset hus vs⟩)
  have heq : u = u ∪ v := eq_of_subset_of_card_le subset_union_left hg
  rw [heq]
  exact mem_union_right _ hiv

theorem frozen (h : Rank f) (b : Base f x) (e : tight f x ⊆ tight f y)
    {i : ι} (hi : i ∉ mobile (code (tight f x))) : y i = x i := by
  let c := code (tight f x)
  let S := univ.filter (fun j => (c i).card < (c j).card)
  have hs : S ∈ tight f x := by
    apply implied_tight h b
    intro j hj k hu
    exact mem_filter.mpr ⟨mem_univ _,lt_of_lt_of_le (mem_filter.mp hj).2 (card_le_card hu)⟩
  have ht : insert i S ∈ tight f x := by
    apply implied_tight h b
    intro j hj k hu
    rcases mem_insert.mp hj with rfl|hj
    · by_cases hk : c j = c k
      · have hk' : k ∈ group c (c j) := mem_group.mpr hk.symm
        rw [alone hi,mem_singleton] at hk'
        exact mem_insert.mpr (.inl hk')
      · exact mem_insert.mpr (.inr (mem_filter.mpr ⟨mem_univ _,
          card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hu,hk⟩)⟩))
    · exact mem_insert.mpr (.inr (mem_filter.mpr ⟨mem_univ _,
        lt_of_lt_of_le (mem_filter.mp hj).2 (card_le_card hu)⟩))
  have hn : i ∉ S := by simp [S]
  have h1 := mem_tight.mp hs
  have h2 := mem_tight.mp (e hs)
  have h3 := mem_tight.mp ht
  have h4 := mem_tight.mp (e ht)
  unfold mass at h1 h2 h3 h4
  rw [sum_insert hn] at h3 h4
  linarith

theorem mobile_interior (h : Rank f) (b : Base f x) {i : ι}
    (hi : i ∈ mobile (code (tight f x))) : 0 < x i ∧ x i < 1 := by
  obtain ⟨j,hj,hne⟩ := exists_mem_ne ((mem_mobile _ _).mp hi) i
  have he := mem_group.mp hj
  obtain ⟨lo,up⟩ := b.bounds h i
  constructor
  · by_contra! hle
    have hs : univ.erase i ∈ tight f x := by
      have hh : mass x (univ.erase i) + x i = f univ :=
        (sum_erase_add _ x (mem_univ i)).trans b.full
      apply mem_tight.mpr
      linarith [b.cap (univ.erase i),h.mono (univ.erase i) _ (erase_subset _ _)]
    have ht : univ.erase i ∈ code (tight f x) j :=
      mem_code.mpr ⟨hs,mem_erase.mpr ⟨hne,mem_univ _⟩⟩
    rw [he] at ht
    exact notMem_erase i univ (mem_code.mp ht).2
  · by_contra! hge
    have hs : {i} ∈ tight f x := by
      apply mem_tight.mpr
      rw [mass_singleton]
      have hcap := b.cap {i}
      rw [mass_singleton] at hcap
      linarith [h.unit i]
    have ht : {i} ∈ code (tight f x) i := mem_code.mpr ⟨hs,mem_singleton_self _⟩
    rw [← he] at ht
    exact hne (mem_singleton.mp (mem_code.mp ht).2)

theorem one_change (h : Rank f) (b : Base f x) (by' : Base f y)
    (e : tight f x ⊆ tight f y) (S : Finset ι)
    (hsmall : ((mobile (code (tight f x))).filter (fun i => i ∈ S)).card ≤ 1) :
    |mass y S - mass x S| < 1 := by
  let M := mobile (code (tight f x))
  by_cases hn : (M.filter (fun i => i ∈ S)).Nonempty
  · obtain ⟨i,hi⟩ := hn
    obtain ⟨hm,hs⟩ := mem_filter.mp hi
    have same : mass y (S.erase i) = mass x (S.erase i) := by
      apply Finset.sum_congr rfl
      intro j hj
      apply frozen h b e
      intro he
      exact (mem_erase.mp hj).1 (card_le_one.mp hsmall j
        (mem_filter.mpr ⟨he,(mem_erase.mp hj).2⟩) i hi)
    have hd : mass y S - mass x S = y i - x i := by
      unfold mass at same ⊢
      rw [← sum_erase_add S y hs, ← sum_erase_add S x hs,same]
      ring
    rw [hd,abs_lt]
    obtain ⟨h1,h2⟩ := mobile_interior h b hm
    obtain ⟨h3,h4⟩ := by'.bounds h i
    constructor <;> linarith
  · have same : mass y S = mass x S := by
      apply Finset.sum_congr rfl
      intro i hi
      exact frozen h b e (fun h' => hn ⟨i,mem_filter.mpr ⟨h',hi⟩⟩)
    simp [same]

end
end SensorRates
