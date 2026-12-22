module

public import Rounding.Select

/-!
# Many frequency bins, with a different measurement system in each bin

The inputs in different bins may even have different dimensions. Each
sensor mixes its readings by any invertible transform on the bin index.
These operations preserve the ranks for whole groups of channels.
-/

@[expose] public section

namespace SensorRates

open Finset
open scoped Classical
noncomputable section

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]


open Module

variable {K : Type} [Field K]

def nullRows {V : Type} [AddCommGroup V] [Module K V]
    (L : κ → Dual K V) (A : Finset κ) : Submodule K V :=
  (space K L A).dualCoannihilator

omit [Fintype κ] [DecidableEq κ] in
theorem nullRows_iff {V : Type} [AddCommGroup V] [Module K V]
    (L : κ → Dual K V) (A : Finset κ) (x : V) :
    x ∈ nullRows L A ↔ ∀ i ∈ A, L i x = 0 := by
  rw [nullRows,Submodule.mem_dualCoannihilator]
  constructor
  · intro hx i hi
    exact hx _ (in_space K hi)
  · intro hx w hw
    unfold space at hw
    induction hw using Submodule.span_induction with
    | mem w hh =>
      obtain ⟨i,hi,rfl⟩ := hh
      exact hx i hi
    | zero => rfl
    | add f g _ _ hf hg => simp [hf,hg]
    | smul a f _ hf => simp [hf]

variable {W : ι → Type} [∀ i, AddCommGroup (W i)] [∀ i, Module K (W i)]
  (H : ∀ i, κ → Dual K (W i)) (U : κ → ((ι → K) ≃ₗ[K] (ι → K)))

def sense (a : κ × ι) : Dual K (∀ i, W i) where
  toFun := fun x => U a.1 (fun i => H i a.1 (x i)) a.2
  map_add' := by
    intro x y
    have e : (fun i => H i a.1 ((x+y) i)) =
        (fun i => H i a.1 (x i)) + (fun i => H i a.1 (y i)) := by ext; simp
    rw [e,map_add]
    rfl
  map_smul' := by
    intro b x
    have e : (fun i => H i a.1 ((b • x) i)) =
        b • (fun i => H i a.1 (x i)) := by ext; simp
    rw [e,map_smul]
    rfl

omit [DecidableEq ι] in
theorem null_group (A : Finset κ) (x : ∀ i, W i) :
    x ∈ nullRows (sense H U) (parts Prod.fst A) ↔
      ∀ i, x i ∈ nullRows (H i) A := by
  rw [nullRows_iff]
  constructor
  · intro hx i
    apply (nullRows_iff _ _ _).mpr
    intro a ha
    have hh : U a (fun k => H k a (x k)) = 0 := by
      funext j
      exact hx (a,j) (mem_filter.mpr ⟨mem_univ _,ha⟩)
    exact congrFun ((U a).map_eq_zero_iff.mp hh) i
  · rintro hx ⟨a,j⟩ ha
    have hk : a ∈ A := (mem_filter.mp ha).2
    have hh : (fun k => H k a (x k)) = 0 := by
      funext i
      exact (nullRows_iff _ _ _).mp (hx i) a hk
    change U a (fun k => H k a (x k)) j = 0
    rw [hh,map_zero]
    rfl

def splitNull (A : Finset κ) :
    (↥(nullRows (sense H U) (parts Prod.fst A))) ≃ₗ[K] (∀ i, ↥(nullRows (H i) A)) where
  toFun x i := ⟨x.val i,(null_group H U A x.val).mp x.property i⟩
  invFun v := ⟨fun i => (v i).val,(null_group H U A _).mpr (fun i => (v i).property)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable [∀ i, FiniteDimensional K (W i)]

omit [DecidableEq ι] in
theorem block_ranks (A : Finset κ) :
    dim K (sense H U) (parts Prod.fst A) = ∑ i, dim K (H i) A := by
  have hh : dim K (sense H U) (parts Prod.fst A) +
      finrank K (nullRows (sense H U) (parts Prod.fst A)) = finrank K (∀ i, W i) :=
    Subspace.finrank_add_finrank_dualCoannihilator_eq _
  have hx (i : ι) : dim K (H i) A + finrank K (nullRows (H i) A) = finrank K (W i) :=
    Subspace.finrank_add_finrank_dualCoannihilator_eq _
  have he := (splitNull H U A).finrank_eq
  rw [he,Module.finrank_pi_fintype,Module.finrank_pi_fintype] at hh
  have hsum := Finset.sum_congr (s₁:=univ) rfl (fun i _ => hx i)
  rw [sum_add_distrib] at hsum
  exact Nat.add_right_cancel (hh.trans hsum.symm)

/-- Group cuts stated in terms of the component systems alone suffice
for exact joint recovery on selected mixed rows, within all the caps. -/
theorem finite_channels (n : κ → ℕ)
    (full : ∀ i, dim K (H i) univ = finrank K (W i))
    (cuts : ∀ A : Finset κ,
      (∑ i, finrank K (W i)) ≤ (∑ i, dim K (H i) A) + ∑ a ∈ univ \ A, n a) :
    ∃ D, Budgets (Prod.fst : κ × ι → κ) n D ∧ D.card = ∑ i, finrank K (W i) ∧
      Function.Bijective (analyze K (sense H U) D) := by
  have hf : dim K (sense H U) univ = finrank K (∀ i, W i) := by
    have he := block_ranks H U univ
    rw [Module.finrank_pi_fintype]
    simpa [parts,full] using he
  have h : RowCuts K (sense H U) Prod.fst n := by
    intro A
    rw [hf,Module.finrank_pi_fintype,block_ranks]
    exact cuts A
  simpa only [Module.finrank_pi_fintype] using finite_measurements K (sense H U) Prod.fst n hf h

end
end SensorRates
