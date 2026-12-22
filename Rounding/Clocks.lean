module

public import Rounding.Fourier
public import Mathlib.Tactic.FinCases

/-!
# The clock puzzle, including the actual Fourier multipliers

The third channel sees u+v in the flat model, and u plus a filtered v
in the striped model. The latter multiplier is (1,-2,1) on the three
frequency bins. All three omissions range independently through Fin 3.
-/

@[expose] public section
namespace SensorRates.Clocks
noncomputable section

open Finset
abbrev T := Fin 3
abbrev Signal := T → ℂ

def z := root 3
theorem prim : IsPrimitiveRoot z 3 := Complex.isPrimitiveRoot_exp 3 (by decide)
theorem cube : z^3 = 1 := prim.pow_eq_one
theorem quad : z^2 + z + 1 = 0 := by
  have hn : z - 1 ≠ 0 := prim.sub_one_ne_zero (by decide)
  have he : (z^2 + z + 1) * (z - 1) = 0 := by linear_combination cube
  exact (mul_eq_zero.mp he).resolve_right hn

def shift (v : Signal) (i : T) := v (i+1)
def slots (v : Signal) : Signal := transform 3 (shift v)

theorem shift_bijective : Function.Bijective shift := by
  constructor
  · intro x y he
    funext j
    have hu := congrFun he (j-1)
    simpa [shift] using hu
  · intro y
    refine ⟨fun j => y (j-1),?_⟩
    funext j
    simp [shift]

theorem slots_bijective : Function.Bijective slots :=
  (phaseTransform (N:=3) (by decide)).bijective.comp shift_bijective

private theorem expand (v : Signal) :
    transform 3 v 0 = v 0 + v 1 + v 2 ∧
    transform 3 v 1 = v 0 + v 1 * z + v 2 * z^2 ∧
    transform 3 v 2 = v 0 + v 1 * z^2 + v 2 * z := by
  have h4 : root 3 ^ 4 = root 3 := by
    change z^4 = z
    calc z^4 = z^3 * z := by ring
         _ = z := by rw [cube,one_mul]
  norm_num [transform,z,Fin.sum_univ_succ,h4]
  exact ⟨by ring,by ring,by ring⟩

/-- Only a nonzero row factor changes when we cyclically shift the bins. -/
theorem rephase (v : Signal) (i : T) : z^i.val * slots v i = transform 3 v i := by
  obtain ⟨a,b,c⟩ := expand v
  obtain ⟨a',b',c'⟩ := expand (shift v)
  have h0 : shift v 0 = v 1 := rfl
  have h1 : shift v 1 = v 2 := rfl
  have h2 : shift v 2 = v 0 := rfl
  simp only [h0,h1,h2] at a' b' c'
  unfold slots
  fin_cases i
  · change z^0 * transform 3 (shift v) 0 = transform 3 v 0
    rw [a',a]
    ring
  · change z^1 * transform 3 (shift v) 1 = transform 3 v 1
    rw [b',b]
    linear_combination v 0 * cube
  · change z^2 * transform 3 (shift v) 2 = transform 3 v 2
    rw [c',c]
    linear_combination (v 0 + v 2 * z) * cube

theorem vanish_iff (v : Signal) (i : T) :
    transform 3 v i = 0 ↔ slots v i = 0 := by
  rw [← rephase,mul_eq_zero]
  exact or_iff_right (pow_ne_zero _ (prim.ne_zero (by decide)))

theorem slot_sum (v : Signal) : (∑ i, slots v i) = 3*v 1 := by
  obtain ⟨a,b,c⟩ := expand (shift v)
  have eq (w : Signal) : ∑ i, w i = w 0 + w 1 + w 2 := by
    simp [Fin.sum_univ_succ]
    ring
  rw [eq]
  unfold slots
  rw [a,b,c]
  have h : shift v 0 = v 1 := rfl
  rw [h]
  linear_combination (shift v 1 + shift v 2) * quad

def filtered (stripe : Bool) (v : Signal) (i : T) : ℂ :=
  if stripe && i == 1 then (-2) * v i else v i

theorem mixed (stripe : Bool) (u v : Signal) (j : T) :
    slots (u + filtered stripe v) j =
      slots u j + slots v j - (if stripe then ∑ i, slots v i else 0) := by
  cases stripe
  · have h : filtered false v = v := by ext; simp [filtered]
    have he : shift (u+v) = shift u + shift v := rfl
    simp [slots,h,he,map_add]
  · have hx : shift (u + filtered true v) = shift u + shift v -
        (fun i : T => if i = 0 then 3 * v 1 else 0) := by
      funext i
      fin_cases i <;> norm_num [shift,filtered]
      ring
    rw [slot_sum]
    simp only [slots,hx,map_sub,map_add,Pi.sub_apply,Pi.add_apply,ite_true]
    have h : transform 3 (fun i : T => if i = 0 then 3 * v 1 else 0) j = 3*v 1 := by
      simp [transform,ite_mul]
    rw [h]

def pulse (a : T) (x : ℂ) (i : T) : ℂ := if i = a then x else 0

def Works (stripe : Bool) (a b c : T) : Prop :=
  ∀ u v : Signal,
    (∀ i, i ≠ a → transform 3 u i = 0) →
    (∀ i, i ≠ b → transform 3 v i = 0) →
    (∀ i, i ≠ c → transform 3 (u + filtered stripe v) i = 0) →
    u = 0 ∧ v = 0

def coeff (stripe : Bool) (b i : T) : ℂ :=
  (if i = b then 1 else 0) - (if stripe then 1 else 0)

def PairTest (stripe : Bool) (a b c : T) : Prop :=
  ∀ x y : ℂ, (∀ i, i ≠ c → pulse a x i + coeff stripe b i * y = 0) → x = 0 ∧ y = 0

private theorem slot_zero : slots 0 = 0 := by
  have he : shift 0 = 0 := rfl
  unfold slots
  rw [he,map_zero]

private theorem residual {stripe : Bool} {u v : Signal} {a b : T} {x y : ℂ}
    (hu : slots u = pulse a x) (hv : slots v = pulse b y) (i : T) :
    slots (u + filtered stripe v) i = pulse a x i + coeff stripe b i * y := by
  rw [mixed,hu,hv]
  have hh : ∑ j, pulse b y j = y := by simp [pulse]
  rw [hh]
  cases stripe <;> by_cases he : i = b <;> simp [pulse,coeff,he]
  ring

private theorem sparse {u : Signal} {a : T} (hu : ∀ i, i ≠ a → transform 3 u i = 0) :
    slots u = pulse a (slots u a) := by
  funext i
  by_cases hi : i = a
  · simp [pulse,hi]
  · rw [pulse,ite_eq_right hi]
    exact (vanish_iff u i).mp (hu i hi)

theorem reduce (stripe : Bool) (a b c : T) : Works stripe a b c ↔ PairTest stripe a b c := by
  constructor
  · intro test x y he
    obtain ⟨u,hu⟩ := slots_bijective.surjective (pulse a x)
    obtain ⟨v,hv⟩ := slots_bijective.surjective (pulse b y)
    have h1 (i) (hi : i ≠ a) : transform 3 u i = 0 := by rw [vanish_iff,hu,pulse,ite_eq_right hi]
    have h2 (i) (hi : i ≠ b) : transform 3 v i = 0 := by rw [vanish_iff,hv,pulse,ite_eq_right hi]
    have h3 (i) (hi : i ≠ c) : transform 3 (u + filtered stripe v) i = 0 := by
      rw [vanish_iff,residual hu hv]
      exact he i hi
    obtain ⟨rfl,rfl⟩ := test u v h1 h2 h3
    rw [slot_zero] at hu hv
    exact ⟨by simpa [pulse] using (congrFun hu a).symm,
      by simpa [pulse] using (congrFun hv b).symm⟩
  · intro test u v ha hb hc
    have hu := sparse ha
    have hv := sparse hb
    have h1 := test (slots u a) (slots v b) (by
      intro i hi
      rw [← residual hu hv,← vanish_iff]
      exact hc i hi)
    constructor
    · apply slots_bijective.injective
      rw [slot_zero,hu,h1.1]
      ext; simp [pulse]
    · apply slots_bijective.injective
      rw [slot_zero,hv,h1.2]
      ext; simp [pulse]

private theorem pair_criterion (stripe : Bool) (a b c : T) :
    PairTest stripe a b c ↔
      a ≠ c ∧ ∃ i : T, i ≠ c ∧ i ≠ a ∧ coeff stripe b i ≠ 0 := by
  constructor
  · intro test
    constructor
    · intro he
      subst c
      have hh := test 1 0 (by intro i hi; simp [pulse,hi])
      exact one_ne_zero hh.1
    · by_contra! h
      have hh := test (-coeff stripe b a) 1 (by
        intro i hi
        by_cases he : i = a
        · subst i
          simp [pulse]
        · simp [pulse,he,h i hi he])
      exact one_ne_zero hh.2
  · rintro ⟨hne,i,hc,ha,hh⟩ x y eq
    have hu := eq i hc
    rw [pulse,ite_eq_right ha,zero_add] at hu
    have hy := (mul_eq_zero.mp hu).resolve_left hh
    exact ⟨by simpa [pulse,hy] using eq a hne,hy⟩

def good (stripe : Bool) (a b c : T) : Prop :=
  a ≠ c ∧ (if stripe then (b = a ∨ b = c) else (b ≠ a ∧ b ≠ c))

instance (stripe : Bool) (a b c : T) : Decidable (good stripe a b c) := by
  unfold good
  infer_instance

/-- All 27 timing choices, expressed directly for the two Fourier models. -/
theorem criterion (stripe : Bool) (a b c : T) :
    Works stripe a b c ↔ good stripe a b c := by
  have he (i : T) : coeff stripe b i ≠ 0 ↔ (if stripe then i ≠ b else i = b) := by
    cases stripe <;> by_cases h : i = b <;> simp [coeff,h]
  rw [reduce,pair_criterion]
  simp_rw [he]
  have finite : ∀ (s : Bool) (i j k : T),
      (i ≠ k ∧ ∃ r : T, r ≠ k ∧ r ≠ i ∧ (if s then r ≠ j else r = j)) ↔ good s i j k := by decide
  exact finite stripe a b c

abbrev Pattern := T × T × T
def valid (s : Bool) : Finset Pattern :=
  univ.filter (fun t => good s t.1 t.2.1 t.2.2)

theorem mem_valid (s : Bool) (t : Pattern) :
    t ∈ valid s ↔ Works s t.1 t.2.1 t.2.2 := by simp [valid,criterion]

theorem counts : (valid false).card = 6 ∧ (valid true).card = 12 ∧
    valid false ∩ valid true = ∅ := by decide

theorem no_common (a b c : T) : ¬(Works false a b c ∧ Works true a b c) := by
  rw [criterion,criterion]
  simp only [good, Bool.false_eq_true,ite_true,ite_false]
  tauto

end
end SensorRates.Clocks
