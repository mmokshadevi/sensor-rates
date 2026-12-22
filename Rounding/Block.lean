module

public import Rounding.Envelope

/-!
# A sum of squares for the actual four readings

An input has coordinates (x,y,v,w). The first two are the signal u, the
other two are the signal v in a different notation. The projection pair
has striped action [[t,r],[r,-1-t]] with r²=2−t−t².
-/

@[expose] public section
noncomputable section
namespace SensorRates.Paired

def mass (x y v w : ℝ) := x^2 + y^2 + v^2 + w^2

def data (t r x y v w : ℝ) :=
  x^2 + w^2 + (x+t*v+r*w)^2 + (y+r*v-(1+t)*w)^2

def D (l : ℝ) := (2-l)*(1-l)

def aa (t r l : ℝ) := (1-l)^2*t^2 - l*(2-l)*r^2 - l*D l
def bb (t r l : ℝ) := r*((1-l)^2*t + l*(2-l)*(1+t))
def ee (t r l : ℝ) := (1-l)^2*r^2 - l*(2-l)*(1+t)^2 + (1-l)*D l

theorem determinant {t r : ℝ} (hr : r^2 = 2-t-t^2) (l : ℝ) :
    aa t r l * ee t r l - (bb t r l)^2 = D l * chi t l := by
  unfold aa bb ee D chi
  rw [mul_pow r, hr]
  ring

theorem two_squares (t r x y v w l : ℝ) :
    D l * (data t r x y v w - l * mass x y v w) =
      (1-l)*((2-l)*x+t*v+r*w)^2 + (2-l)*((1-l)*y+r*v-(1+t)*w)^2 +
      aa t r l*v^2 + 2*bb t r l*v*w + ee t r l*w^2 := by
  unfold D data mass aa bb ee D
  ring

theorem lower_identity {t r : ℝ} (hr : r^2 = 2-t-t^2) (x y v w l : ℝ) :
    ee t r l * (D l * (data t r x y v w - l * mass x y v w)) =
      ee t r l*((1-l)*((2-l)*x+t*v+r*w)^2 + (2-l)*((1-l)*y+r*v-(1+t)*w)^2) +
      (ee t r l*w+bb t r l*v)^2 + D l*chi t l*v^2 := by
  rw [two_squares, ← determinant hr]
  ring

theorem upper_identity {t r : ℝ} (hr : r^2 = 2-t-t^2) (x y v w l : ℝ) :
    aa t r l * (D l * (data t r x y v w - l * mass x y v w)) =
      aa t r l*((1-l)*((2-l)*x+t*v+r*w)^2 + (2-l)*((1-l)*y+r*v-(1+t)*w)^2) +
      (aa t r l*v+bb t r l*w)^2 + D l*chi t l*w^2 := by
  rw [two_squares, ← determinant hr]
  ring

theorem range_t {t : ℝ} (ht : band t) : -1 ≤ t ∧ t ≤ 1 := by
  rcases ht with ⟨hl,hu⟩|⟨hl,hu⟩ <;> constructor <;> linarith

theorem lower_pivot {t : ℝ} (ht : band t) (r : ℝ) :
    0 < ee t r lower := by
  obtain ⟨ht1, ht2⟩ := range_t ht
  obtain ⟨hl,hu⟩ := lower_range
  have bound : lower * (2-lower) * (1+t)^2 ≤ (1/50:ℝ)*2*4 := by
    exact mul_le_mul (mul_le_mul hu.le (by linarith) (by linarith) (by norm_num))
      (by nlinarith) (sq_nonneg _) (by norm_num)
  have pos : (9/10:ℝ)*((19/10)*(9/10)) ≤ (1-lower)*D lower := by
    unfold D
    apply mul_le_mul (by linarith) _ (by norm_num) (by linarith)
    exact mul_le_mul (by linarith) (by linarith) (by norm_num) (by linarith)
  unfold ee
  linarith only [pos, bound, mul_nonneg (sq_nonneg (1-lower)) (sq_nonneg r)]

theorem upper_pivot {t r : ℝ} (ht : band t) (hr : r^2 = 2-t-t^2) :
    aa t r upper < 0 := by
  obtain ⟨ht1, ht2⟩ := range_t ht
  obtain ⟨hl,hu,he⟩ := upper_spec
  have hr' : r^2 ≤ 9/4 := by nlinarith [sq_nonneg (2*t+1)]
  have bound : upper*(upper-2)*r^2 ≤ 6*4*(9/4:ℝ) := by
    exact mul_le_mul (mul_le_mul hu.le (by linarith) (by linarith) (by norm_num))
      hr' (sq_nonneg _) (by norm_num)
  have hd : D upper = 3*upper + 1 := by unfold D; linarith
  have h : (1-upper)^2*t^2 ≤ 25*1 := by
    exact mul_le_mul (by nlinarith) (by nlinarith) (sq_nonneg _) (by norm_num)
  unfold aa
  rw [hd]
  linarith only [bound,h,he,hl]

theorem Dlower : 0 < D lower :=
  mul_pos (by linarith [lower_range.2]) (by linarith [lower_range.2])

theorem Dupper : 0 < D upper :=
  mul_pos_of_neg_of_neg (by linarith [upper_spec.1]) (by linarith [upper_spec.1])

theorem block_bounds {t r : ℝ} (ht : band t) (hr : r^2 = 2-t-t^2)
    (x y v w : ℝ) :
    lower * mass x y v w ≤ data t r x y v w ∧
    data t r x y v w ≤ upper * mass x y v w := by
  constructor
  · have h1 : 0 < 1-lower := by linarith [lower_range.2]
    have h2 : 0 < 2-lower := by linarith
    have ep := lower_pivot ht r
    have chi0 := lower_min ht
    apply sub_nonneg.mp
    apply nonneg_of_mul_nonneg_right _ Dlower
    apply nonneg_of_mul_nonneg_right _ ep
    rw [lower_identity hr]
    have := Dlower
    positivity
  · have h1 : 1-upper < 0 := by linarith [upper_spec.1]
    have h2 : 2-upper < 0 := by linarith [upper_spec.1]
    have ap := upper_pivot ht hr
    have chi0 := upper_min ht
    have h : 0 ≤ aa t r upper * (D upper * (data t r x y v w - upper * mass x y v w)) := by
      rw [upper_identity hr]
      refine add_nonneg (add_nonneg ?_ (sq_nonneg _)) (mul_nonneg (mul_nonneg Dupper.le chi0) (sq_nonneg _))
      exact mul_nonneg_of_nonpos_of_nonpos ap.le (add_nonpos
        (mul_nonpos_of_nonpos_of_nonneg h1.le (sq_nonneg _))
        (mul_nonpos_of_nonpos_of_nonneg h2.le (sq_nonneg _)))
    by_contra! hbad
    exact not_lt.mpr h (mul_neg_of_neg_of_pos ap (mul_pos Dupper (sub_pos.mpr hbad)))

end SensorRates.Paired
