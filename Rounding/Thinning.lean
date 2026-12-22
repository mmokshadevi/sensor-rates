module

public import Rounding.Budget
public import Mathlib.Data.Fintype.EquivFin

/-!
# An abstract thinning lemma for a protected family of frame vectors

This module isolates a counting and limiting argument. The selector,
the local trace bound and the passage from a single tiling to upper
density are explicit hypotheses. Nothing here assumes the final
existence of a low-density supplement.
-/

@[expose] public section
namespace SensorRates.Thinning

open Finset
open scoped Classical
noncomputable section

variable {ι κ : Type}

def kept (P : Finset ι) (T : Set ι) : Finset ι := P.filter (fun i => i ∈ T)

def low (P : Finset ι) (w : ι → ℝ) (α : ℝ) := P.filter (fun i => w i ≤ α)

/-- Every disjoint collection of blocks of size k with individual
weight at most α admits one removal per block, leaving an admissible
subfamily. G encodes the protected frame condition. -/
def Selector (κ : Type) (G : Set ι → Prop) (S : Set ι)
    (w : ι → ℝ) (k : ℕ) (α : ℝ) : Prop :=
  ∀ (n : κ → ℕ) (row : ∀ a, Fin (n a) × Fin k → ι),
    (∀ a, Function.Injective (row a)) →
    (∀ a b i j, row a i = row b j → a = b) →
    (∀ a i, row a i ∈ S ∧ w (row a i) ≤ α) →
    ∃ T : Set ι, G T ∧ T ⊆ S ∧ ∀ a (j : Fin (n a)), ∃ t, row a (j,t) ∉ T

/-- All estimates refer to the current supplement S. The next tile size
may depend on S and on how much slack is requested. -/
def Tiles (κ : Type) (S : Set ι) (w : ι → ℝ) (D : Set ι → ℝ) (C : ℝ) : Prop :=
  ∀ U B e : ℝ, D S < U → C < B → 0 < e →
    ∃ (v : ℝ) (P : κ → Finset ι), 0 < v ∧ 1 ≤ e*v ∧
      (∀ a i, i ∈ P a → i ∈ S) ∧ (∀ a b i, i ∈ P a → i ∈ P b → a = b) ∧
      (∀ a, ((P a).card:ℝ) ≤ U*v) ∧ (∀ a, mass w (P a) ≤ B*v) ∧
      (∀ T : Set ι, T ⊆ S → ∀ t : ℝ, (∀ a, ((kept (P a) T).card : ℝ) ≤ t*v) → D T ≤ t)

variable {G : Set ι → Prop} {S : Set ι} {w : ι → ℝ} {k : ℕ} {α : ℝ}

theorem bulk_remove (sel : Selector κ G S w k α) (P : κ → Finset ι)
    (sub : ∀ a i, i ∈ P a → i ∈ S)
    (sep : ∀ a b i, i ∈ P a → i ∈ P b → a = b) :
    ∃ T : Set ι, G T ∧ T ⊆ S ∧
      ∀ a, (kept (P a) T).card + (low (P a) w α).card / k ≤ (P a).card := by
  classical
  let L (a : κ) := low (P a) w α
  let n (a : κ) := (L a).card / k
  have emb (a : κ) : Nonempty ((Fin (n a) × Fin k) ↪ ↥(L a)) := by
    apply Function.Embedding.nonempty_of_card_le
    simp only [Fintype.card_prod,Fintype.card_fin,Fintype.card_coe]
    rw [Nat.mul_comm]
    exact Nat.mul_div_le _ _
  let f (a : κ) := Classical.choice (emb a)
  let row (a : κ) (i : Fin (n a) × Fin k) := (f a i).val
  have hr (a : κ) (i : Fin (n a) × Fin k) : row a i ∈ P a ∧ w (row a i) ≤ α :=
    mem_filter.mp (f a i).property
  have hi (a : κ) : Function.Injective (row a) :=
    fun _ _ h => (f a).injective (Subtype.ext h)
  obtain ⟨T,ht,hs,hsel⟩ := sel n row hi
    (fun a b i j h => sep a b _ (hr a i).1 (h.symm ▸ (hr b j).1))
    (fun a i => ⟨sub a _ (hr a i).1,(hr a i).2⟩)
  refine ⟨T,ht,hs,?_⟩
  intro a
  choose t hbad using hsel a
  let bad := (P a).filter (fun i => i ∉ T)
  let hit (j : Fin (n a)) : ↥bad :=
    ⟨row a (j,t j),mem_filter.mpr ⟨(hr a _).1,hbad j⟩⟩
  have hinj : Function.Injective hit := by
    intro i j h
    have hh : row a (i,t i) = row a (j,t j) := congrArg (fun u : ↥bad => u.val) h
    exact congrArg Prod.fst (hi a hh)
  have hb : n a ≤ bad.card := by
    simpa only [Fintype.card_fin,Fintype.card_coe] using Fintype.card_le_of_injective hit hinj
  have hc : (kept (P a) T).card + bad.card = (P a).card :=
    card_filter_add_card_filter_not (fun i => i ∈ T)
  exact (Nat.add_le_add_left hb _).trans hc.le

theorem upper_mass (P : Finset ι) (hn : ∀ i, 0 ≤ w i) (α : ℝ) :
    α * ((P.card:ℝ) - (low P w α).card) ≤ mass w P := by
  let H := P.filter (fun i => ¬ w i ≤ α)
  have he : (low P w α).card + H.card = P.card :=
    card_filter_add_card_filter_not (fun i => w i ≤ α)
  have hs : ((low P w α).card:ℝ) + H.card = P.card := by exact_mod_cast he
  have h1 : α * (H.card : ℝ) ≤ ∑ i ∈ H, w i := by
    have hu := Finset.sum_le_sum (s:=H) (f:=fun _ => α) (g:=w)
      (fun i hi => (lt_of_not_ge (mem_filter.mp hi).2).le)
    simpa [mul_comm] using hu
  have h2 : (∑ i ∈ H, w i) ≤ mass w P :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun i _ _ => hn i)
  rw [show (P.card:ℝ) - (low P w α).card = H.card by linarith]
  exact h1.trans h2

/-- A quantitative single-tile inequality. Here n is the original
count, l the number of low weights, and m the retained count. -/
theorem tile_step {n l m : ℕ} (hk : 0 < k) {μ e v Δ : ℝ} (he : 0 < e)
    (hv : 0 < v) (hv' : 1 ≤ e * v) (hμ : Δ ≤ μ)
    (hc : (n : ℝ) ≤ (μ+e)*v)
    (hw : (n:ℝ) - l ≤ (Δ - 4*k*e)*v)
    (hr : m + l/k ≤ n) :
    (m:ℝ) ≤ (μ-e)*v := by
  have ha : (l:ℝ) < (k:ℝ) * ((l/k : ℕ) + (1:ℝ)) := by
    exact_mod_cast Nat.lt_mul_div_succ l hk
  have hb : (m:ℝ) + (l/k : ℕ) ≤ n := by exact_mod_cast hr
  have hkp : (0:ℝ) < k := by exact_mod_cast hk
  have hk1 : (1:ℝ) ≤ k := by exact_mod_cast hk
  apply (mul_le_mul_iff_right₀ hkp).mp
  linarith only [ha,hw,mul_le_mul_of_nonneg_left hb hkp.le,
    mul_le_mul_of_nonneg_left hc (sub_nonneg.mpr hk1),
    mul_le_mul_of_nonneg_left hv' hkp.le,mul_le_mul_of_nonneg_right hμ hv.le,
    mul_pos he hv,mul_pos hkp (mul_pos he hv)]

/-- The infimum argument only needs that every surviving family has a
fresh selector and a fresh tiling at the same constants. Hypotheses are
spelled out in Selector and Tiles, with no bound on the tile scale. -/
theorem protected_thinning (κ : Type) (G : Set ι → Prop) (D : Set ι → ℝ)
    (initial : ∃ S, G S) {C Δ α : ℝ} {k : ℕ}
    (hk : 0 < k) (hα : 0 < α) (gap : C < α * Δ)
    (control : ∀ S, G S → ∃ w : ι → ℝ, (∀ i, 0 ≤ w i) ∧
      Selector κ G S w k α ∧ Tiles κ S w D C) :
    ∃ T, G T ∧ D T ≤ Δ := by
  classical
  by_contra! h
  let V := {s : ℝ | ∃ S, G S ∧ D S = s}
  have start : V.Nonempty := by
    obtain ⟨S,hs⟩ := initial
    exact ⟨D S,S,hs,rfl⟩
  have lb : ∀ d ∈ V, Δ ≤ d := by
    rintro _ ⟨S,hs,rfl⟩
    exact (h S hs).le
  have bounded : BddBelow V := ⟨Δ,fun _ hd => lb _ hd⟩
  let μ := sInf V
  have hμ : Δ ≤ μ := le_csInf start lb
  have hkp : (0:ℝ) < k := by exact_mod_cast hk
  let e := (Δ - C / α) / (8 * k)
  have he : 0 < e :=
    div_pos (sub_pos.mpr ((div_lt_iff₀ hα).mpr (by linarith))) (by positivity)
  have heq : 8*(k:ℝ)*e = Δ - C / α := by
    unfold e
    field_simp
  have hg : C < α * (Δ - 4*k*e) := by
    rw [mul_comm α]
    apply (div_lt_iff₀ hα).mp
    linarith [mul_pos hkp he]
  obtain ⟨d,hd,hclose⟩ := exists_lt_of_csInf_lt start (show sInf V < μ+e by
    change μ < μ+e; linarith)
  obtain ⟨S,hS,rfl⟩ := hd
  obtain ⟨w,hn,sel,avail⟩ := control S hS
  obtain ⟨v,P,hv,hv',hs,hsep,hc,hw,upper⟩ := avail _ _ _ hclose hg he
  obtain ⟨T,ht,hsub,hnum⟩ := bulk_remove sel P hs hsep
  have muT : μ ≤ D T := csInf_le bounded (show D T ∈ V from ⟨T,ht,rfl⟩)
  have hT : D T ≤ μ-e := by
    apply upper T hsub
    intro a
    have hh := (upper_mass (P a) hn α).trans (hw a)
    have hl : ((P a).card:ℝ) - (low (P a) w α).card ≤ (Δ - 4*k*e)*v := by
      rw [mul_assoc] at hh
      exact (mul_le_mul_iff_right₀ hα).mp hh
    exact tile_step hk he hv hv' hμ (hc a) hl (hnum a)
  linarith

end
end SensorRates.Thinning
