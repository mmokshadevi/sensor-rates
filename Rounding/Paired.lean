module

public import Rounding.Witness
public import Mathlib.Basic.Complex.Basic

/-!
# From projection coordinates to two complex input signals

The interval of possible compressed projection parameters is supplied as
a hypothesis. Its Fourier-analytic origin and saturation are proved in the
supplement. These statements verify the algebraic step after that reduction.
-/

@[expose] public section
noncomputable section
namespace SensorRates.Paired

def allowed (p : ℝ) : Prop := (0 ≤ p ∧ p ≤ 1/6) ∨ (1/2 ≤ p ∧ p ≤ 2/3)

theorem from_shift {s : ℝ} (h : 1/2 ≤ s ∧ s ≤ 1) :
    allowed ((1-s)/3) ∧ allowed ((1+s)/3) := by
  constructor
  · left; constructor <;> linarith [h.1,h.2]
  · right; constructor <;> linarith [h.1,h.2]

theorem zero_margin (c : ℝ) :
    (∃ p, allowed p ∧ 1-c*p = 0) ↔ (3/2 ≤ c ∧ c ≤ 2) ∨ 6 ≤ c := by
  constructor
  · rintro ⟨p,hp,he⟩
    have hl : 0 ≤ p := by rcases hp with h|h <;> linarith [h.1]
    have hc : 0 < c := by
      by_contra! h
      linarith [mul_nonpos_of_nonpos_of_nonneg h hl]
    rcases hp with h|h
    · exact Or.inr (by nlinarith [mul_le_mul_of_nonneg_left h.2 hc.le])
    · left
      constructor <;> nlinarith [mul_le_mul_of_nonneg_left h.1 hc.le,
        mul_le_mul_of_nonneg_left h.2 hc.le]
  · intro hc
    have h : 0 < c := by rcases hc with h|h <;> linarith
    refine ⟨1/c,?_,by rw [mul_one_div_cancel h.ne', sub_self]⟩
    rcases hc with ⟨hl,hu⟩|hl
    · right
      exact ⟨(le_div_iff₀ h).mpr (by linarith),(div_le_iff₀ h).mpr (by linarith)⟩
    · left
      exact ⟨by positivity, (div_le_iff₀ h).mpr (by linarith)⟩

theorem to_block {p : ℝ} (hp : allowed p) :
    band (1-3*p) ∧ (-3*Real.sqrt (p*(1-p)))^2 = 2-(1-3*p)-(1-3*p)^2 := by
  have h : 0 ≤ p*(1-p) := by rcases hp with ⟨h,g⟩|⟨h,g⟩ <;> nlinarith
  constructor
  · rcases hp with ⟨h,g⟩|⟨h,g⟩
    · right; constructor <;> linarith
    · left; constructor <;> linarith
  · rw [mul_pow, Real.sq_sqrt h]
    ring

def energy (u : ℂ) := u.re^2 + u.im^2

def input (x y v w : ℂ) := energy x + energy y + energy v + energy w

def samples (t r : ℝ) (x y v w : ℂ) :=
  energy x + energy w + energy (x + (t:ℂ)*v + (r:ℂ)*w) +
    energy (y + (r:ℂ)*v - (1+(t:ℂ))*w)

theorem paired_block {p : ℝ} (hp : allowed p) (x y v w : ℂ) :
    let m := samples (1-3*p) (-3*Real.sqrt (p*(1-p))) x y v w
    lower * input x y v w ≤ m ∧ m ≤ upper * input x y v w := by
  obtain ⟨ht,hr⟩ := to_block hp
  have h := combine (block_bounds ht hr x.re y.re v.re w.re)
    (block_bounds ht hr x.im y.im v.im w.im)
  have he : input x y v w =
      mass x.re y.re v.re w.re + mass x.im y.im v.im w.im := by
    unfold input mass energy
    ring
  have hs (t r : ℝ) : samples t r x y v w =
      data t r x.re y.re v.re w.re + data t r x.im y.im v.im w.im := by
    simp [samples,energy,data]
    ring
  dsimp only
  rw [he,hs]
  exact h

end SensorRates.Paired
