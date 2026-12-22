module

public import Rounding.Cuts

/-!
# Finite part of the multichannel rate theorem

Use this with the expanded rank f on a set of phases, p its map to the
physical output channels, and F the original rank. The hypothesis block
states the exact scaling of rank on unions of complete channels.
-/

@[expose] public section

namespace SensorRates

open Finset
open scoped Classical
noncomputable section

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]


theorem projected_rates {N : ℕ} (hn : 0 < N) (p : ι → κ)
    (f : Finset ι → ℝ) (F : Finset κ → ℝ) (h : Rank f)
    (block : ∀ A, f (parts p A) = (N:ℝ) * F A)
    (r : κ → ℝ) (hr : ∀ a, 0 ≤ r a)
    (cuts : ∀ A, F univ ≤ F A + mass r (univ \ A)) :
    ∃ z, Base f z ∧ Greedy f z ∧
      ∀ a, mass z (group p a) / N < r a + 1 / (N:ℝ) := by
  let c (a : κ) := (N:ℝ) * r a
  have hp : (0:ℝ) < N := by exact_mod_cast hn
  have he : f univ = (N:ℝ)*F univ := by simpa [parts] using block univ
  have hh (A : Finset κ) : f univ ≤ f (parts p A) + mass c (univ \ A) := by
    have hu : mass c (univ \ A) = (N:ℝ) * mass r (univ \ A) := by
      unfold mass c
      rw [Finset.mul_sum]
    rw [hu,he,block,←mul_add]
    exact mul_le_mul_of_nonneg_left (cuts A) hp.le
  obtain ⟨z,hz,hg,hc⟩ := order_with_caps h p
    (r := c) (fun a => mul_nonneg hp.le (hr a)) hh
  refine ⟨z,hz,hg,?_⟩
  intro a
  apply (div_lt_iff₀ hp).mpr
  rw [add_mul,div_mul_cancel₀ _ (ne_of_gt hp),mul_comm (r a)]
  exact hc a

end
end SensorRates
