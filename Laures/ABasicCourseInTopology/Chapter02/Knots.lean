import Laures.ABasicCourseInTopology.Chapter02.Subspaces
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
