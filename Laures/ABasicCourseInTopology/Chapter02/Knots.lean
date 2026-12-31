import Laures.ABasicCourseInTopology.Chapter02.Subspaces
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Tactic.FinCases

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter02
open Topology Function
open scoped ComplexConjugate

namespace KnotDiagram

-- In polar coordinates the direction winds n times and the radius is
-- 2 + cos(mθ). The height tells which strand passes over the other.
def shadow (n m : ℕ) (z : Circle) : ℂ :=
  (2 + ((z : ℂ)^m).re) • ((z : ℂ)^n)

def crossing (n m : ℕ) (z w : Circle) : Prop :=
  z ≠ w ∧ shadow n m z = shadow n m w

def lift (n m : ℕ) (h : Circle → ℝ) (z : Circle) : Rn 3 :=
  WithLp.toLp 2 ![(shadow n m z).re, (shadow n m z).im, h z]

private lemma polar (n m : ℕ) (z w : Circle) :
    shadow n m z = shadow n m w ↔
      (z : ℂ)^n = (w : ℂ)^n ∧ ((z : ℂ)^m).re = ((w : ℂ)^m).re := by
  have pos (a : Circle) : 0 < 2 + ((a : ℂ)^m).re := by
    have bound := Complex.abs_re_le_norm ((a : ℂ)^m)
    rw [norm_pow,Circle.norm_coe,one_pow] at bound
    linarith [(abs_le.mp bound).1]
  have length (a : Circle) : ‖shadow n m a‖ = 2 + ((a : ℂ)^m).re := by
    rw [shadow,norm_smul_of_nonneg (pos a).le,norm_pow,Circle.norm_coe,one_pow,mul_one]
  constructor
  · intro eq
    have radius := congrArg norm eq
    rw [length,length] at radius
    refine ⟨?_,add_left_cancel radius⟩
    unfold shadow at eq
    rw [radius] at eq
    simpa only [inv_smul_smul₀ (pos w).ne'] using
      congrArg (fun x : ℂ => (2 + ((w : ℂ)^m).re)⁻¹ • x) eq
  · rintro ⟨direction,radius⟩
    rw [shadow,shadow,direction,radius]

private lemma recover {z w : Circle} (square : (z : ℂ)^2 = (w : ℂ)^2)
    (cube : (z : ℂ)^3 = (w : ℂ)^3) : z = w := by
  rw [pow_succ,pow_succ (w : ℂ) 2,square] at cube
  exact Circle.ext (mul_left_cancel₀ (pow_ne_zero 2 (Circle.coe_ne_zero w)) cube)

private lemma unit (z : Circle) (m : ℕ) : (z : ℂ)^m * conj ((z : ℂ)^m) = 1 := by
  rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,norm_pow,Circle.norm_coe,one_pow,one_pow,
    Complex.ofReal_one]

-- Two distinct unit phases with the same real part are conjugates.
private lemma opposite {z w : Circle} {m : ℕ}
    (same : ((z : ℂ)^m).re = ((w : ℂ)^m).re) (diff : (z : ℂ)^m ≠ (w : ℂ)^m) :
    (z : ℂ)^m * (w : ℂ)^m = 1 ∧
      ((z : ℂ)^m).im = -((w : ℂ)^m).im ∧ ((z : ℂ)^m).im ≠ 0 := by
  have norm (a : Circle) : ((a : ℂ)^m).re ^ 2 + ((a : ℂ)^m).im ^ 2 = 1 := by
    simpa [Complex.normSq_apply,sq] using
      (show Complex.normSq ((a : ℂ)^m) = 1 by
        rw [Complex.normSq_eq_norm_sq,norm_pow,Circle.norm_coe,one_pow,one_pow])
  have left := norm z
  rw [same] at left
  have sqs := add_left_cancel (left.trans (norm w).symm)
  have ne : ((z : ℂ)^m).im ≠ ((w : ℂ)^m).im := fun e => diff (Complex.ext same e)
  have neg := (sq_eq_sq_iff_eq_or_eq_neg.mp sqs).resolve_left ne
  have reflected : (w : ℂ)^m = conj ((z : ℂ)^m) :=
    Complex.ext (by rw [Complex.conj_re,same]) (by rw [Complex.conj_im,neg,neg_neg])
  exact ⟨by rw [reflected,unit],neg,fun zero => ne (by linarith)⟩

private lemma sameRadius {z w : Circle} {m : ℕ} (h : (z : ℂ)^m * (w : ℂ)^m = 1) :
    ((z : ℂ)^m).re = ((w : ℂ)^m).re := by
  have eq := mul_left_cancel₀ (pow_ne_zero m (Circle.coe_ne_zero z)) (h.trans (unit z m).symm)
  rw [eq,Complex.conj_re]

private lemma embed (n m : ℕ) (h : Circle → ℝ) (cont : Continuous h)
    (separate : ∀ z w, crossing n m z w → h z = -h w ∧ h z ≠ 0) :
    IsEmbedding (lift n m h) := by
  have plane : Continuous (shadow n m) := by unfold shadow; fun_prop
  have space : Continuous (lift n m h) := by
    unfold lift
    apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
    apply continuous_pi
    intro i
    fin_cases i
    · exact Complex.continuous_re.comp plane
    · exact Complex.continuous_im.comp plane
    · exact cont
  refine (space.isClosedEmbedding ?_).isEmbedding
  intro z w eq
  by_contra ne
  have projected : shadow n m z = shadow n m w :=
    Complex.ext (congrArg (fun x : Rn 3 => x 0) eq) (congrArg (fun x : Rn 3 => x 1) eq)
  have height : h z = h w := congrArg (fun x : Rn 3 => x 2) eq
  obtain ⟨neg,nz⟩ := separate z w ⟨ne,projected⟩
  exact nz (by linarith)

def trefoilHeight (z : Circle) := ((z : ℂ)^3).im
def eightHeight (z : Circle) := 2 * ((z : ℂ)^2).re * ((z : ℂ)^2).im

theorem trefoilCrossings (z w : Circle) :
    crossing 2 3 z w ↔ (z : ℂ)^6 = -1 ∧ w = -z := by
  constructor
  · rintro ⟨ne,eq⟩
    obtain ⟨square,radius⟩ := (polar 2 3 z w).mp eq
    have prod := (opposite radius fun e => ne (recover square e)).1
    have neg := (sq_eq_sq_iff_eq_or_eq_neg.mp square.symm).resolve_left
      (fun h => ne (Circle.ext h.symm))
    refine ⟨?_,Circle.ext neg⟩
    rw [neg,show (-(z : ℂ))^3 = -((z : ℂ)^3) by ring,mul_neg,← pow_add] at prod
    change -((z : ℂ)^6) = 1 at prod
    exact (neg_neg _).symm.trans (congrArg Neg.neg prod)
  · rintro ⟨root,rfl⟩
    refine ⟨(Circle.neg_ne_self z).symm,(polar 2 3 _ _).mpr ⟨by rw [Circle.coe_neg,neg_sq],?_⟩⟩
    apply sameRadius
    rw [Circle.coe_neg,show (-(z : ℂ))^3 = -((z : ℂ)^3) by ring,mul_neg,← pow_add]
    change -((z : ℂ)^6) = 1
    rw [root,neg_neg]

theorem eightCrossings (z w : Circle) :
    crossing 3 2 z w ↔ (z : ℂ)^12 = 1 ∧ (z : ℂ)^4 ≠ 1 ∧ w = z^5 := by
  constructor
  · rintro ⟨ne,eq⟩
    obtain ⟨cube,radius⟩ := (polar 3 2 z w).mp eq
    have prod := (opposite radius fun e => ne (recover e cube)).1
    have mate : (w : ℂ) = (z : ℂ)^5 := by
      calc
        _ = ((z : ℂ)^2 * (w : ℂ)^2) * w := by rw [prod,one_mul]
        _ = (z : ℂ)^2 * (w : ℂ)^3 := by ring
        _ = _ := by rw [← cube,← pow_add]
    refine ⟨?_,?_,Circle.ext mate⟩
    · rw [mate,← pow_mul,← pow_add] at prod
      exact prod
    · intro fourth
      apply ne
      apply Circle.ext
      rw [mate,show (z : ℂ)^5 = (z : ℂ)^4 * z from pow_succ _ 4,fourth,one_mul]
  · rintro ⟨root,notFourth,rfl⟩
    refine ⟨?_,(polar 3 2 _ _).mpr ⟨?_,sameRadius ?_⟩⟩
    · intro eq
      apply notFourth
      apply mul_right_cancel₀ (Circle.coe_ne_zero z)
      rw [one_mul,← pow_succ]
      exact congrArg (fun a : Circle => (a : ℂ)) eq.symm
    · rw [Circle.coe_pow,← pow_mul,show 5 * 3 = 12 + 3 by decide,pow_add,root,one_mul]
    · rw [Circle.coe_pow,← pow_mul,← pow_add]
      exact root

theorem trefoilOver (z w : Circle) (h : crossing 2 3 z w) :
    trefoilHeight z = -trefoilHeight w ∧ trefoilHeight z ≠ 0 := by
  obtain ⟨square,radius⟩ := (polar 2 3 z w).mp h.2
  exact (opposite radius fun e => h.1 (recover square e)).2

theorem eightOver (z w : Circle) (h : crossing 3 2 z w) :
    eightHeight z = -eightHeight w ∧ eightHeight z ≠ 0 := by
  obtain ⟨cube,radius⟩ := (polar 3 2 z w).mp h.2
  obtain ⟨_,neg,nz⟩ := opposite radius fun e => h.1 (recover e cube)
  have re : ((z : ℂ)^2).re ≠ 0 := by
    intro zero
    have flip : (z : ℂ)^2 = -((w : ℂ)^2) :=
      Complex.ext (by rw [Complex.neg_re]; linarith) neg
    have bad : (w : ℂ)^6 = -((w : ℂ)^6) := by
      calc
        _ = ((w : ℂ)^3)^2 := by ring
        _ = ((z : ℂ)^2)^3 := by rw [← cube]; ring
        _ = _ := by rw [flip]; ring
    exact pow_ne_zero 6 (Circle.coe_ne_zero w) (neg_eq_self.mp bad.symm)
  unfold eightHeight
  exact ⟨by rw [radius,neg,mul_neg],mul_ne_zero (mul_ne_zero two_ne_zero re) nz⟩

-- Number the visits counterclockwise in twelfths of a turn. A pair
-- (i,j) lists the overpass first, not necessarily the earlier visit.
open Real in
def tick (i : ℤ) := Circle.exp (i * (π / 6))

def visit (i : Fin 12) : Circle := tick i.val

private lemma tickEq (i j : ℤ) : tick i = tick j ↔ i % 12 = j % 12 := by
  unfold tick
  rw [Circle.exp_eq_exp]
  constructor
  · rintro ⟨n,h⟩
    have eq : (i : ℝ) = j + n * (12 : ℝ) := by
      apply mul_right_cancel₀ Real.pi_ne_zero
      linarith
    have integral : i = j + n * 12 := by exact_mod_cast eq
    omega
  · intro h
    refine ⟨i / 12 - j / 12,?_⟩
    have integral : i = j + (i / 12 - j / 12) * 12 := by omega
    have eq : (i : ℝ) = j + ((i / 12 - j / 12 : ℤ) : ℝ) * 12 := by exact_mod_cast integral
    rw [eq]
    ring

private lemma tickPower (i : ℤ) (n : ℕ) : tick i ^ n = tick (i * n) := by
  unfold tick
  rw [← Circle.exp_natCast_mul,Int.cast_mul,Int.cast_natCast]
  congr 1
  ring

private lemma tickSix : (tick 6 : ℂ) = -1 := by
  rw [tick,Circle.coe_exp,show ((6 : ℤ) : ℝ) * (Real.pi / 6) = Real.pi by push_cast; ring,
    Complex.exp_pi_mul_I]

private lemma tickNeg (i : ℤ) : -tick i = tick (i + 6) := by
  have add : tick (i + 6) = tick i * tick 6 := by
    unfold tick
    rw [Int.cast_add,add_mul,Circle.exp_add]
  apply Circle.ext
  rw [add,Circle.coe_mul,Circle.coe_neg,tickSix,mul_neg_one]

private lemma tickPositive (i : ℤ) :
    0 < (tick i : ℂ).im ↔ 0 < i % 12 ∧ i % 12 < 6 := by
  rw [(tickEq i (i % 12)).mpr (by omega),tick,Circle.coe_exp,Complex.exp_ofReal_mul_I_im]
  have low : 0 ≤ i % 12 := by omega
  have high : i % 12 < 12 := by omega
  constructor
  · intro h
    have nz : i % 12 ≠ 0 := by
      intro zero
      simp [zero] at h
    refine ⟨by omega,?_⟩
    by_contra! large
    have lo : (6 : ℝ) ≤ ↑(i % 12) := by exact_mod_cast large
    have hi : (↑(i % 12) : ℝ) < 12 := by exact_mod_cast high
    rw [← Real.sin_sub_two_pi] at h
    apply not_le.mpr h
    apply Real.sin_nonpos_of_nonpos_of_neg_pi_le <;>
      linarith [mul_le_mul_of_nonneg_right lo Real.pi_pos.le,mul_lt_mul_of_pos_right hi Real.pi_pos]
  · rintro ⟨pos,small⟩
    have lo : (0 : ℝ) < ↑(i % 12) := by exact_mod_cast pos
    have hi : (↑(i % 12) : ℝ) < 6 := by exact_mod_cast small
    exact Real.sin_pos_of_pos_of_lt_pi (by positivity)
      (by linarith [mul_lt_mul_of_pos_right hi Real.pi_pos])

private lemma visitOfRoot (z : Circle) (root : (z : ℂ)^12 = 1) :
    ∃ i : Fin 12, z = visit i := by
  have exp : Circle.exp ((12 : ℝ) * (z : ℂ).arg) = 1 := by
    have pow : z^12 = 1 := Circle.ext root
    simpa only [Nat.cast_ofNat,Circle.exp_arg,pow] using
      (Circle.exp_natCast_mul (z : ℂ).arg 12)
  obtain ⟨n,eq⟩ := Circle.exp_eq_one.mp exp
  refine ⟨⟨(n % 12).toNat,by omega⟩,?_⟩
  calc
    z = tick n := by
      have angle : (z : ℂ).arg = n * (Real.pi / 6) := by linarith
      rw [tick,← angle,Circle.exp_arg]
    _ = _ := (tickEq n ((n % 12).toNat : ℤ)).mpr (by omega)

theorem crossingVisits {z w : Circle} (h : crossing 2 3 z w ∨ crossing 3 2 z w) :
    ∃ i j : Fin 12, z = visit i ∧ w = visit j := by
  have root (x y : Circle) (cross : crossing 2 3 x y ∨ crossing 3 2 x y) :
      (x : ℂ)^12 = 1 := by
    rcases cross with three | four
    · rw [show 12 = 6 * 2 by decide,pow_mul,((trefoilCrossings x y).mp three).1,neg_one_sq]
    · exact ((eightCrossings x y).mp four).1
  obtain ⟨i,hi⟩ := visitOfRoot z (root z w h)
  obtain ⟨j,hj⟩ := visitOfRoot w (root w z
    (h.imp (fun p => ⟨p.1.symm,p.2.symm⟩) (fun p => ⟨p.1.symm,p.2.symm⟩)))
  exact ⟨i,j,hi,hj⟩

private lemma tickOne (i : ℤ) : (tick i : ℂ) = 1 ↔ i % 12 = 0 := by
  have zero : tick 0 = 1 := by simp [tick]
  rw [Circle.coe_eq_one,← zero,tickEq] <;> norm_num

private lemma tickMinusOne (i : ℤ) : (tick i : ℂ) = -1 ↔ i % 12 = 6 := by
  rw [← tickSix,Circle.coe_inj,tickEq] <;> norm_num

private lemma fourthHeight (z : Circle) : eightHeight z = ((z : ℂ)^4).im := by
  rw [eightHeight,show (z : ℂ)^4 = (z^2 : ℂ) * (z^2 : ℂ) by ring,Complex.mul_im]
  ring

theorem trefoilDiagram : ∀ i j : Fin 12,
    crossing 2 3 (visit i) (visit j) ∧ 0 < trefoilHeight (visit i) ↔
    (i = 1 ∧ j = 7) ∨ (i = 5 ∧ j = 11) ∨ (i = 9 ∧ j = 3) := by
  simp only [trefoilCrossings,trefoilHeight,visit,← Circle.coe_pow,tickPower,tickMinusOne,
    tickNeg,tickEq,tickPositive]
  decide

theorem eightDiagram : ∀ i j : Fin 12,
    crossing 3 2 (visit i) (visit j) ∧ 0 < eightHeight (visit i) ↔
    (i = 1 ∧ j = 5) ∨ (i = 4 ∧ j = 8) ∨ (i = 7 ∧ j = 11) ∨ (i = 10 ∧ j = 2) := by
  simp only [eightCrossings,fourthHeight,visit,← Circle.coe_pow,tickPower,tickOne,
    ne_eq,tickEq,tickPositive]
  decide

end KnotDiagram

open KnotDiagram

def figure_2_2 : Knot :=
  ⟨KnotDiagram.lift 2 3 trefoilHeight ∘ circleSphere.symm,
    (embed 2 3 trefoilHeight (by unfold trefoilHeight; fun_prop) trefoilOver).comp
      circleSphere.symm.isEmbedding⟩
abbrev TrefoilKnot := figure_2_2

def figure_2_3 : Knot :=
  ⟨KnotDiagram.lift 3 2 eightHeight ∘ circleSphere.symm,
    (embed 3 2 eightHeight (by unfold eightHeight; fun_prop) eightOver).comp
      circleSphere.symm.isEmbedding⟩
abbrev FigureEightKnot := figure_2_3

end Laures.ABasicCourseInTopology.Chapter02
