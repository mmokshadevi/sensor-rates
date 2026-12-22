module

public import Rounding.ManyBins
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Sampling by actual Fourier phases in a finite system

The transform uses the positive sign and no scale factor. Multiplying
a selected reading by a nonzero constant cannot affect injectivity.
-/

@[expose] public section

namespace SensorRates

open Module Polynomial Finset
noncomputable section

variable {N : ℕ}

def root (N : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I / N)

def transform (N : ℕ) : (Fin N → ℂ) →ₗ[ℂ] (Fin N → ℂ) where
  toFun c r := ∑ k : Fin N, c k * root N ^ (r.val * k.val)
  map_add' := by
    intro x y
    funext j
    simp [add_mul,sum_add_distrib]
  map_smul' := by
    intro a x
    funext j
    simp [mul_assoc,Finset.mul_sum]

theorem transform_injective (hn : 0 < N) : Function.Injective (transform N) := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro b hb
  have hp : IsPrimitiveRoot (root N) N := Complex.isPrimitiveRoot_exp N (ne_of_gt hn)
  let p : ℂ[X] := ∑ k : Fin N, C (b k) * X^k.val
  have he : p = 0 := by
    apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero _
      (f := fun r : Fin N => root N ^ r.val) (fun i j h => Fin.ext (hp.pow_inj i.isLt j.isLt h))
    · intro r
      unfold p
      rw [eval_finsetSum]
      simp only [eval_mul,eval_C,eval_pow,eval_X,← pow_mul]
      exact congrFun hb r
    · have hdeg : p.natDegree ≤ N-1 := by
        unfold p
        apply natDegree_sum_le_of_forall_le
        intro k _
        exact (natDegree_C_mul_X_pow_le _ _).trans (show k.val ≤ N-1 by omega)
      rw [Fintype.card_fin]
      omega
  funext k
  have hf : p.coeff k.val = 0 := by rw [he,coeff_zero]
  unfold p at hf
  rw [finsetSum_coeff,Finset.sum_eq_single_of_mem k (mem_univ _)] at hf
  · simpa [coeff_C_mul_X_pow] using hf
  · intro j _ hj
    rw [coeff_C_mul_X_pow,ite_eq_right (show k.val ≠ j.val from fun h => hj (Fin.ext h.symm))]

def phaseTransform (hn : 0 < N) : (Fin N → ℂ) ≃ₗ[ℂ] (Fin N → ℂ) :=
  LinearEquiv.ofBijective (transform N)
    ⟨transform_injective hn,
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp (transform_injective hn)⟩

variable {κ : Type} [Fintype κ] [DecidableEq κ]
    {W : Fin N → Type} [∀ i, AddCommGroup (W i)] [∀ i, Module ℂ (W i)]
    [∀ i, FiniteDimensional ℂ (W i)]

def phaseRow (hn : 0 < N) (H : ∀ i, κ → Dual ℂ (W i)) (j : κ × Fin N) :=
  sense H (fun _ => phaseTransform hn) j

omit [Fintype κ] [DecidableEq κ] [∀ i, FiniteDimensional ℂ (W i)] in
theorem phaseRow_formula (hn : 0 < N) (H : ∀ i, κ → Dual ℂ (W i))
    (a : κ) (r : Fin N) (x : ∀ i, W i) :
    phaseRow hn H (a,r) x =
      ∑ i : Fin N, H i a (x i) * root N ^ (r.val * i.val) := rfl

/-- A square, invertible set of readings on Fourier phases exists within
the per-sensor budgets when all frequency bins have full column rank
and all the integrated (here summed) rank cuts hold. -/
theorem fourier_slots (hn : 0 < N) (H : ∀ i, κ → Dual ℂ (W i)) (n : κ → ℕ)
    (full : ∀ i, dim ℂ (H i) univ = finrank ℂ (W i))
    (cuts : ∀ A : Finset κ,
      (∑ i, finrank ℂ (W i)) ≤ (∑ i, dim ℂ (H i) A) + ∑ a ∈ univ \ A, n a) :
    ∃ D, Budgets (Prod.fst : κ × Fin N → κ) n D ∧ D.card = ∑ i, finrank ℂ (W i) ∧
      Function.Bijective (analyze ℂ (phaseRow hn H) D) :=
  finite_channels H (fun _ => phaseTransform hn) n full cuts

end
end SensorRates
