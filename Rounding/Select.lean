module

public import Rounding.Rows

/-!
# Exact group budgets in a finite measurement problem

The rank inequalities are necessary and sufficient for choosing a
spanning family within integral quotas. For a full-rank set of
measurement functionals we obtain a square bijective analysis operator.
-/

@[expose] public section

namespace SensorRates

open Finset
open scoped Classical
noncomputable section

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]


variable (K : Type) [Field K] {V : Type} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
open Module

def Budgets (p : ι → κ) (n : κ → ℕ) (D : Finset ι) : Prop :=
  ∀ a, (D.filter (fun i => p i = a)).card ≤ n a

def RowCuts (L : ι → V) (p : ι → κ) (n : κ → ℕ) : Prop :=
  ∀ A : Finset κ, dim K L univ ≤ dim K L (parts p A) + ∑ a ∈ univ \ A, n a

theorem select_spanning (L : ι → V) (p : ι → κ) (n : κ → ℕ)
    (cuts : RowCuts K L p n) :
    ∃ D, Budgets p n D ∧ D.card = dim K L univ ∧ space K L D = space K L univ := by
  let r (a : κ) := (n a : ℝ)
  have hc (A : Finset κ) :
      rowRank K L univ ≤ rowRank K L (parts p A) + mass r (univ \ A) := by
    unfold rowRank mass r
    exact_mod_cast cuts A
  obtain ⟨z,b,hg,he⟩ := order_with_caps (rows_submodular K L) p
    (r := r) (fun a => Nat.cast_nonneg _) hc
  have bi := increments_binary K b hg
  refine ⟨takeRows z,?_,?_,greedy_span K b hg⟩
  · intro a
    have hu := he a
    have eq : (takeRows z).filter (fun i => p i = a) =
        (group p a).filter (fun i => 0 < z i) := by
      ext i
      simp only [takeRows,group,mem_filter,mem_univ,true_and,and_comm]
    rw [collected bi] at hu
    change _ < (n a : ℝ)+1 at hu
    rw [eq]
    have hn : ((group p a).filter (fun i => 0 < z i)).card < n a+1 := by exact_mod_cast hu
    omega
  · have hh := b.full
    rw [collected bi] at hh
    exact Nat.cast_injective hh

theorem spanning_iff (L : ι → V) (p : ι → κ) (n : κ → ℕ) :
    RowCuts K L p n ↔ ∃ D, Budgets p n D ∧ space K L D = space K L univ := by
  constructor
  · intro h
    obtain ⟨D,hD,_,he⟩ := select_spanning K L p n h
    exact ⟨D,hD,he⟩
  rintro ⟨D,hD,he⟩ A
  let T := D.filter (fun i => p i ∈ univ \ A)
  have hs : D ⊆ parts p A ∪ T := by
    intro i hi
    by_cases h : p i ∈ A
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,h⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hi,mem_sdiff.mpr ⟨mem_univ _,h⟩⟩)
  have ht : T.card ≤ ∑ a ∈ univ \ A, n a := by
    unfold T
    rw [← sum_card_fiberwise_eq_card_filter]
    exact Finset.sum_le_sum (fun a _ => hD a)
  have heq : dim K L univ = dim K L D := by rw [dim,dim,he]
  have hr : dim K L D ≤ dim K L (parts p A ∪ T) := Submodule.finrank_mono (space_mono K hs)
  have hu := (rows_submodular K L).submod (parts p A) T
  unfold rowRank at hu
  have hn : dim K L (parts p A ∪ T) + dim K L (parts p A ∩ T) ≤
      dim K L (parts p A) + dim K L T := by exact_mod_cast hu
  have hcard := dim_card K L T
  omega

def analyze (L : ι → Dual K V) (D : Finset ι) : V →ₗ[K] (↥D → K) where
  toFun := fun x j => L j.val x
  map_add' := by intro x y; funext j; simp
  map_smul' := by intro a x; funext j; simp

/-- This yields both unique recovery and arbitrary interpolation on the
chosen rows, for every field K and every finite-dimensional input. -/
theorem finite_measurements (L : ι → Dual K V) (p : ι → κ) (n : κ → ℕ)
    (full : dim K L univ = finrank K V) (cuts : RowCuts K L p n) :
    ∃ D, Budgets p n D ∧ D.card = finrank K V ∧ Function.Bijective (analyze K L D) := by
  obtain ⟨D,hD,hcard,he⟩ := select_spanning K L p n cuts
  have hdim := hcard.trans full
  have htop : space K L D = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [he,Subspace.dual_finrank_eq]
    exact full
  have hi : Function.Injective (analyze K L D) := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro v hv
    apply (Module.forall_dual_apply_eq_zero_iff K v).mp
    intro w
    have hw : w ∈ space K L D := by rw [htop]; exact Submodule.mem_top
    have hw' : w ∈ Submodule.span K (L '' (D : Set ι)) := hw
    clear hw
    induction hw' using Submodule.span_induction with
    | mem w hh =>
      obtain ⟨i,hi,rfl⟩ := hh
      exact congrFun hv ⟨i,hi⟩
    | zero => rfl
    | add f g _ _ hf hg => simp [hf,hg]
    | smul a f _ hf => simp [hf]
  have hd : finrank K V = finrank K (↥D → K) := by
    rw [Module.finrank_pi,Fintype.card_coe,hdim]
  exact ⟨D,hD,hdim,hi,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mp hi⟩

end
end SensorRates
