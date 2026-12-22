module

public import Rounding.Block
public import Mathlib.Tactic.LinearCombination

/-! # Exact witnesses and the effect of replacing a mixture by a direct reading -/

@[expose] public section
noncomputable section
namespace SensorRates.Paired

theorem lower_witness :
    ∃ x y v w : ℝ, 0 < mass x y v w ∧
        data (-1/2) (-3/2) x y v w = lower * mass x y v w := by
  let t : ℝ := -1/2
  let r : ℝ := -3/2
  have ht : band t := Or.inl (by norm_num [t])
  have hr : r^2 = 2-t-t^2 := by norm_num [t,r]
  let v := ee t r lower
  let w := -bb t r lower
  let x := -(t*v+r*w)/(2-lower)
  let y := ((1+t)*w-r*v)/(1-lower)
  have he : 0 < v := lower_pivot ht r
  have hx : (2-lower)*x+t*v+r*w = 0 := by
    unfold x
    rw [mul_div_cancel₀ _ (show 2-lower ≠ 0 by linarith [lower_range.2])]
    ring
  have hy : (1-lower)*y+r*v-(1+t)*w = 0 := by
    unfold y
    rw [mul_div_cancel₀ _ (show 1-lower ≠ 0 by linarith [lower_range.2])]
    ring
  have hw : ee t r lower*w + bb t r lower*v = 0 := by unfold w v; ring
  have hc : chi t lower = 0 := at_lower
  refine ⟨x,y,v,w,by unfold mass; positivity,?_⟩
  have eq := lower_identity hr x y v w lower
  rw [hx,hy,hw,hc] at eq
  have h0 : v * (D lower * (data t r x y v w - lower * mass x y v w)) = 0 :=
    eq.trans (by ring)
  exact sub_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left he.ne')).resolve_left Dlower.ne')

theorem upper_witness :
    ∃ x y v w : ℝ, 0 < mass x y v w ∧
        data 1 0 x y v w = upper * mass x y v w := by
  let y := 2/(1-upper)
  have hd : 1-upper ≠ 0 := by linarith [upper_spec.1]
  refine ⟨0,y,0,1,by unfold mass; positivity,?_⟩
  have hy : (1-upper)*y = 2 := mul_div_cancel₀ _ hd
  apply mul_left_cancel₀ hd
  unfold data mass
  have h := upper_spec.2.2
  linear_combination ((1-upper)*y-2)*hy + h

/-- On the ticks with the mixture missing, use both direct readings.
For the difficult comparison system the first direct reading is missing
instead. Insert a first coordinate cancelling the mixture for the lower
estimate and a zero first coordinate for the upper estimate. All quantities
are squared norms. The two comparison inputs can be different. -/
theorem replace_mixture {input recorded old hidden : ℝ}
    (ho : 0 ≤ old) (hh : 0 ≤ hidden)
    (low : lower * (input - old + hidden) ≤ recorded - old)
    (high : recorded - old + hidden ≤ upper * (input - old)) :
    lower * input ≤ recorded ∧ recorded ≤ upper * input := by
  have h : lower ≤ 1 := by linarith [lower_range.2]
  constructor
  · linarith [mul_nonneg lower_range.1.le hh, mul_le_mul_of_nonneg_right h ho]
  · linarith [mul_le_mul_of_nonneg_right upper_spec.1.le ho]

/-- The bounds pass to the sum of two block energies, for example
when combining real and imaginary parts. -/
theorem combine {u₁ u₂ m₁ m₂ : ℝ}
    (a : lower*u₁ ≤ m₁ ∧ m₁ ≤ upper*u₁)
    (b : lower*u₂ ≤ m₂ ∧ m₂ ≤ upper*u₂) :
    lower*(u₁+u₂) ≤ m₁+m₂ ∧ m₁+m₂ ≤ upper*(u₁+u₂) := by
  rw [mul_add,mul_add]
  exact ⟨add_le_add a.1 b.1, add_le_add a.2 b.2⟩

end SensorRates.Paired
