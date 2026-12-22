module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp

/-!
# Sharp energy levels for the paired clock

The variable t is 1 − 3p, where p is a compressed projection eigenvalue.
The quartic below is in squared singular values. No floating-point numbers
are used for either endpoint or for the enclosure on the inverse norm.
-/

@[expose] public section
noncomputable section
namespace SensorRates.Paired

def band (t : ℝ) : Prop := (-1 ≤ t ∧ t ≤ -1/2) ∨ (1/2 ≤ t ∧ t ≤ 1)

def chi (t l : ℝ) : ℝ :=
  l^4 - 9*l^3 + (21-t)*l^2 + (3*t-12)*l + t^2

def quartic (l : ℝ) := 4*l^4 - 36*l^3 + 86*l^2 - 54*l + 1

def lo : ℝ := 19094549236771 / 10^15
def hi : ℝ := 19094549236772 / 10^15

theorem quartic_decreasing : StrictAntiOn quartic (Set.Icc (0:ℝ) (1/50)) := by
  intro x hx y hy hxy
  obtain ⟨hx0, hx1⟩ := hx
  obtain ⟨hy0, hy1⟩ := hy
  have hx2 : x^2 ≤ 1 := by nlinarith
  have hy2 : y^2 ≤ 1 := by nlinarith
  have hx3 : x^3 ≤ 1 := by nlinarith [mul_le_mul_of_nonneg_right hx2 hx0]
  have hy3 : y^3 ≤ 1 := by nlinarith [mul_le_mul_of_nonneg_right hy2 hy0]
  have hp : 0 < 54 - 86*(x+y) + 36*(x^2+x*y+y^2) -
      4*(x^3+x^2*y+x*y^2+y^3) := by
    nlinarith [mul_nonneg hx0 hy0, mul_le_mul_of_nonneg_right hx2 hy0,
      mul_le_mul_of_nonneg_left hy2 hx0]
  unfold quartic
  linarith only [mul_pos (sub_pos.mpr hxy) hp]

theorem root_exists :
    ∃ l ∈ Set.Icc lo hi, quartic l = 0 := by
  have hc : Continuous quartic := by unfold quartic; fun_prop
  exact intermediate_value_Icc' (a:=lo) (b:=hi) (by norm_num [lo, hi])
    hc.continuousOn (show (0:ℝ) ∈ Set.Icc (quartic hi) (quartic lo) from
      ⟨by norm_num [quartic, hi], by norm_num [quartic, lo]⟩)

def lower := Classical.choose root_exists
def upper := 3 + 2 * Real.sqrt 2

theorem root_spec : lower ∈ Set.Icc lo hi ∧ quartic lower = 0 :=
  Classical.choose_spec root_exists

theorem lower_range : 0 < lower ∧ lower < 1/50 := by
  exact ⟨lt_of_lt_of_le (by norm_num [lo]) root_spec.1.1,
    lt_of_le_of_lt root_spec.1.2 (by norm_num [hi])⟩

theorem only_small_root {l : ℝ} (hl : l ∈ Set.Icc (0:ℝ) (1/50))
    (h : quartic l = 0) : l = lower :=
  quartic_decreasing.injOn hl ⟨lower_range.1.le, lower_range.2.le⟩ (h.trans root_spec.2.symm)

theorem inverse_norm :
    723677874 / 10^8 < 1 / Real.sqrt lower ∧ 1 / Real.sqrt lower < 723677875 / 10^8 := by
  have hp := Real.sqrt_pos.2 lower_range.1
  have he := Real.sq_sqrt lower_range.1.le
  obtain ⟨hb, ha⟩ := root_spec.1
  unfold lo at hb
  unfold hi at ha
  constructor
  · rw [lt_div_iff₀ hp]
    nlinarith
  · rw [div_lt_iff₀ hp]
    nlinarith

theorem upper_spec : 5 < upper ∧ upper < 6 ∧ upper^2 - 6*upper + 1 = 0 := by
  have hp := Real.sqrt_nonneg 2
  have he := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  unfold upper
  refine ⟨?_, ?_, ?_⟩ <;> nlinarith

theorem lower_min {t : ℝ} (ht : band t) : 0 ≤ chi t lower := by
  have hl := lower_range.1
  have hu := lower_range.2
  have id : chi t lower = quartic lower/4 +
      (t+1/2)*(t-1/2+3*lower-lower^2) := by unfold chi quartic; ring
  rw [id, root_spec.2, zero_div, zero_add]
  rcases ht with h|h
  · exact mul_nonneg_of_nonpos_of_nonpos (by linarith [h.2]) (by nlinarith [h.2])
  · exact mul_nonneg (by linarith [h.1]) (by nlinarith [h.1])

theorem upper_min {t : ℝ} (ht : band t) : 0 ≤ chi t upper := by
  obtain ⟨hl,hu,he⟩ := upper_spec
  have id : chi t upper = (upper^2 - 6*upper + 1)*(upper^2-3*upper+1) +
      (t-1)*(t+1+3*upper-upper^2) := by unfold chi; ring
  have h : t ≤ 1 := by rcases ht with h|h <;> linarith [h.2]
  rw [id, he, zero_mul, zero_add]
  exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)

theorem at_lower : chi (-1/2) lower = 0 := by
  unfold chi
  have h := root_spec.2
  unfold quartic at h
  linarith

theorem at_upper : chi 1 upper = 0 := by
  have id : chi 1 upper = (upper^2 - 6*upper + 1)*(upper^2-3*upper+1) := by
    unfold chi
    ring
  rw [id, upper_spec.2.2, zero_mul]

end SensorRates.Paired
