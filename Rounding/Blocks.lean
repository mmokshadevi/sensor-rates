module

public import Rounding.Base

/-!
# Counting the coordinates that can still change

The membership pattern in the family of tight sets partitions the
coordinates into blocks. A zero sum on each block preserves every
tight sum. The linear map recording all block totals and active group
totals is therefore injective at a point supplied by the freeze lemma.
-/

@[expose] public section

namespace SensorRates

open Finset
open scoped Classical
noncomputable section

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [DecidableEq κ]

variable {β : Type} [DecidableEq β]

def code (T : Finset (Finset ι)) (i : ι) := T.filter (fun s => i ∈ s)

def labels (q : ι → β) := univ.image q

def mobile (q : ι → β) := univ.filter (fun i => 1 < (group q (q i)).card)

def Rigid (q : ι → β) (p : ι → κ) (A : Finset κ) : Prop :=
  ∀ v : ι → ℝ, (∀ b ∈ labels q, mass v (group q b) = 0) →
    (∀ a ∈ A, mass v (group p a) = 0) → v = 0

variable {q : ι → β} {p : ι → κ} {A : Finset κ} {f : Finset ι → ℝ} {x : ι → ℝ}

omit [Fintype ι] in
theorem mem_code {T : Finset (Finset ι)} {s : Finset ι} {i : ι} :
    s ∈ code T i ↔ s ∈ T ∧ i ∈ s := mem_filter

omit [DecidableEq ι] in
theorem in_labels (q : ι → β) (i : ι) : q i ∈ labels q :=
  mem_image_of_mem q (mem_univ i)

omit [DecidableEq ι] in
theorem mem_mobile (q : ι → β) (i : ι) :
    i ∈ mobile q ↔ 1 < (group q (q i)).card := by simp [mobile]

omit [DecidableEq ι] in
theorem alone {i : ι} (h : i ∉ mobile q) : group q (q i) = {i} := by
  have hc : (group q (q i)).card ≤ 1 := le_of_not_gt (fun e => h ((mem_mobile q i).mpr e))
  have hi : i ∈ group q (q i) := mem_group.mpr rfl
  ext j
  rw [mem_singleton]
  exact ⟨fun hj => card_le_one.mp hc j hj i hi, fun he => he.symm ▸ hi⟩

theorem Fixed.rigid (h : Fixed f x p A) : Rigid (code (tight f x)) p A := by
  intro v hv hg
  apply h v _ hg
  intro s hs
  let c := code (tight f x)
  have he (i : ι) (hi : i ∈ s) : c i ∈ s.image c := mem_image_of_mem _ hi
  unfold mass
  rw [← sum_fiberwise_of_maps_to he v]
  apply Finset.sum_eq_zero
  intro b hb
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hb
  have hf : s.filter (fun j => c j = c i) = group c (c i) := by
    ext j
    rw [mem_filter,mem_group]
    exact ⟨And.right, fun hh => ⟨(mem_code.mp (show s ∈ c j from
      hh.symm ▸ (show s ∈ c i from mem_code.mpr ⟨hs,hi⟩))).2,hh⟩⟩
  rw [hf]
  exact hv (c i) (in_labels c i)

omit [DecidableEq ι] in
def record (q : ι → β) (B : Finset β) : (ι → ℝ) →ₗ[ℝ] (↥B → ℝ) where
  toFun := fun v b => mass v (group q b.val)
  map_add' := by
    intro v w
    funext b
    simp [mass,Finset.sum_add_distrib]
  map_smul' := by
    intro c v
    funext b
    simp [mass,Finset.mul_sum]

omit [DecidableEq ι] in
theorem Rigid.count (h : Rigid q p A) :
    Fintype.card ι ≤ (labels q).card + A.card := by
  let L := (record q (labels q)).prod (record p A)
  have hl : Function.Injective L := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro v hv
    apply h v
    · intro b hb
      exact congrFun (congrArg Prod.fst hv) ⟨b,hb⟩
    · intro a ha
      exact congrFun (congrArg Prod.snd hv) ⟨a,ha⟩
  simpa only [Module.finrank_prod,Module.finrank_pi,Fintype.card_coe] using
    LinearMap.finrank_le_finrank_of_injective hl

theorem card_mobile (q : ι → β) :
    2 * (labels q).card + (mobile q).card ≤ 2 * Fintype.card ι := by
  have hb (b : β) (hh : b ∈ labels q) :
      2 + ((mobile q).filter (fun i => q i = b)).card ≤ 2 * (group q b).card := by
    obtain ⟨i,_,rfl⟩ := mem_image.mp hh
    by_cases h : i ∈ mobile q
    · have h1 := (mem_mobile q i).mp h
      have h2 : (mobile q).filter (fun j => q j = q i) ⊆ group q (q i) :=
        fun _ hx => mem_group.mpr (mem_filter.mp hx).2
      have := card_le_card h2
      omega
    · have e := alone h
      have hh' : (mobile q).filter (fun j => q j = q i) = ∅ := by
        apply eq_empty_of_forall_notMem
        intro j hj
        have hu : j ∈ group q (q i) := mem_group.mpr (mem_filter.mp hj).2
        rw [e,mem_singleton] at hu
        exact h (hu ▸ (mem_filter.mp hj).1)
      rw [hh',e]
      simp
  have hl : ∀ i ∈ mobile q, q i ∈ labels q := fun i _ => in_labels q i
  have hc : ∀ i ∈ (univ : Finset ι), q i ∈ labels q := fun i _ => in_labels q i
  have hu := Finset.sum_le_sum hb
  unfold group at hu
  rw [sum_add_distrib,← Finset.mul_sum,← card_eq_sum_card_fiberwise (f:=q) (s:=mobile q)
        (t:=labels q) (fun i hi => hl i hi),
      ← card_eq_sum_card_fiberwise (f:=q) (s:=univ) (t:=labels q) (fun i hi => hc i hi),
      card_univ,sum_const] at hu
  simpa [Nat.mul_comm] using hu

omit [DecidableEq ι] in
theorem sum_groups (p : ι → κ) (A : Finset κ) (v : ι → ℝ)
    (hz : ∀ i, p i ∉ A → v i = 0) :
    ∑ a ∈ A, mass v (group p a) = mass v univ := by
  let S := univ.filter (fun i => p i ∈ A)
  have he (i : ι) (hi : i ∈ S) : p i ∈ A := (mem_filter.mp hi).2
  have hh (a : κ) (ha : a ∈ A) : group p a = S.filter (fun i => p i = a) := by
    ext i
    rw [mem_group,mem_filter]
    refine ⟨fun h => ⟨?_,h⟩,And.right⟩
    exact mem_filter.mpr ⟨mem_univ _, h.symm ▸ ha⟩
  have ht : ∑ i ∈ S, v i = ∑ i, v i := by
    apply Finset.sum_subset (subset_univ _)
    intro i _ h
    exact hz i (fun hi => h (mem_filter.mpr ⟨mem_univ _,hi⟩))
  exact (Finset.sum_congr rfl (fun a ha => congrArg (mass v) (hh a ha))).trans
    ((sum_fiberwise_of_maps_to he v).trans ht)

omit [DecidableEq ι] in
theorem Rigid.drop (h : Rigid q p A) {a : κ} (ha : a ∈ A)
    (cover : ∀ i ∈ mobile q, p i ∈ A) : Rigid q p (A.erase a) := by
  intro v hv hg
  have zu : mass v univ = 0 := by
    rw [← sum_groups q (labels q) v (fun i hn => (hn (in_labels q i)).elim)]
    exact Finset.sum_eq_zero hv
  have zz (i : ι) (hi : p i ∉ A) : v i = 0 := by
    have hu := hv _ (in_labels q i)
    rw [alone (show i ∉ mobile q from fun he => hi (cover i he)),mass_singleton] at hu
    exact hu
  have hs := sum_groups p A v zz
  rw [← sum_erase_add _ _ ha, Finset.sum_eq_zero hg, zero_add,zu] at hs
  apply h v hv
  intro b hb
  by_cases e : b = a
  · exact e.symm ▸ hs
  · exact hg b (mem_erase.mpr ⟨e,hb⟩)

/-- Unless every coordinate is fixed, one remaining group meets the
nonsingleton blocks in at most one place. -/
theorem Rigid.small_group (h : Rigid q p A) (hn : (mobile q).Nonempty) :
    ∃ a ∈ A, ((mobile q).filter (fun i => p i = a)).card ≤ 1 := by
  by_contra! hbig
  have hc : 2 * A.card ≤ ((mobile q).filter (fun i => p i ∈ A)).card := by
    rw [← sum_card_fiberwise_eq_card_filter, Nat.mul_comm]
    have hs := Finset.sum_le_sum (s:=A) (f:=fun _ => 2)
      (g:=fun a => ((mobile q).filter (fun i => p i = a)).card)
      (fun a ha => hbig a ha)
    simpa using hs
  have hsub := filter_subset (fun i => p i ∈ A) (mobile q)
  have hh := card_le_card hsub
  have hm := card_mobile q
  have hdim := h.count
  have hp := card_pos.mpr hn
  have eq := eq_of_subset_of_card_le hsub (by omega)
  have cover (i : ι) (hi : i ∈ mobile q) : p i ∈ A :=
    (mem_filter.mp (show i ∈ (mobile q).filter (fun j => p j ∈ A) by rw [eq]; exact hi)).2
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < A.card by omega)
  have hd := (h.drop ha cover).count
  rw [card_erase_of_mem ha] at hd
  omega

end
end SensorRates
