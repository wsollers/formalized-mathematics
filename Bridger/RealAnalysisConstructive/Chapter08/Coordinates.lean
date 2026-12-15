import Bridger.RealAnalysisConstructive.Chapter01.Interpretation
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

namespace Bridger.RealAnalysisConstructive.Chapter08
noncomputable section
open Chapter01 Complex
open scoped ComplexConjugate

abbrev definition_8_1_1 := Number × Number
def evalZ (z : definition_8_1_1) : ℂ := ⟨val z.1,val z.2⟩

theorem definition_8_1_1_eq (z w : definition_8_1_1) :
    (z.1 ≈ w.1 ∧ z.2 ≈ w.2) ↔ evalZ z = evalZ w := by
  rw [realEq,realEq,Complex.ext_iff]; rfl

theorem p293_l04 (a : Number) : evalZ (a,0) = (val a : ℂ) := by apply Complex.ext <;> simp [evalZ]
theorem p293_l06 : evalZ (0,1) = I := by apply Complex.ext <;> simp [evalZ]
theorem p293_l07 (z w : definition_8_1_1) :
    evalZ (z.1+w.1,z.2+w.2) = evalZ z+evalZ w := by apply Complex.ext <;> simp [evalZ]
theorem p293_l09 (z w : definition_8_1_1) :
    evalZ (z.1*w.1-z.2*w.2,z.2*w.1+z.1*w.2) = evalZ z*evalZ w := by
  apply Complex.ext <;> simp [evalZ,add_comm]
theorem p293_l11 (a : Number) (z : definition_8_1_1) :
    evalZ (a*z.1,a*z.2) = (val a : ℂ)*evalZ z := by apply Complex.ext <;> simp [evalZ]
abbrev p293_l13 := Complex.re_add_im
abbrev p293_l16 := Complex.I_sq
def squareSum (z : definition_8_1_1) := z.1*z.1+z.2*z.2
theorem p293_l17 (z : definition_8_1_1) :
    0 < squareSum z ↔ evalZ z ≠ 0 := by
  rw [realLt,valZero,← Complex.normSq_pos]; simp [squareSum,evalZ,Complex.normSq_apply]
theorem p293_l18 (z : definition_8_1_1) (h : 0 < squareSum z) :
    let p : apart (squareSum z) := Or.inr h
    let w := (divR z.1 (squareSum z) p,divR (-z.2) (squareSum z) p)
    evalZ w = (evalZ z)⁻¹ ∧ evalZ z * evalZ w = 1 := by
  intro p w
  have t : evalZ w = (evalZ z)⁻¹ := by
    apply Complex.ext <;>
      simp [w,evalZ,valDiv,squareSum,Complex.inv_re,Complex.inv_im,normSq_apply]
  exact ⟨t,t.symm ▸ mul_inv_cancel₀ ((p293_l17 z).mp h)⟩
theorem p293_l40 (z : ℂ) : ‖z‖ = √(z.re^2+z.im^2) := by
  rw [norm_def,normSq_apply,sq,sq]
theorem p293_l44 (z : definition_8_1_1) : evalZ (z.1,-z.2) = conj (evalZ z) := by
  apply Complex.ext <;> simp [evalZ]

theorem proposition_8_1_2_1 (x y z : ℂ) :
    x+y = y+x ∧ x*y = y*x ∧ x+y+z = x+(y+z) ∧ x*y*z = x*(y*z) ∧ x*(y+z) = x*y+x*z :=
  ⟨add_comm ..,mul_comm ..,add_assoc ..,mul_assoc ..,mul_add ..⟩
theorem proposition_8_1_2_2 (z w : ℂ) :
    conj (z+w) = conj z+conj w ∧ conj (z*w) = conj z*conj w ∧ z*conj z = (‖z‖:ℂ)^2 :=
  ⟨map_add ..,map_mul ..,by rw [mul_conj,normSq_eq_norm_sq,ofReal_pow]⟩
theorem proposition_8_1_2_inv_counterexample : (2:ℂ) ≠ 0 ∧ (2:ℂ)⁻¹ ≠ conj (2:ℂ)/‖(2:ℂ)‖ := by
  norm_num [map_ofNat]
theorem proposition_8_1_2_inv_corrected (z : ℂ) : 1/z = z⁻¹ ∧ z⁻¹ = conj z/(‖z‖:ℂ)^2 := by
  refine ⟨one_div _, ?_⟩
  rw [Complex.inv_def z, div_eq_mul_inv, normSq_eq_norm_sq, ofReal_inv, ofReal_pow]
theorem proposition_8_1_2_3 (x y : ℂ) : ‖x*y‖ = ‖x‖*‖y‖ ∧ ‖x+y‖ ≤ ‖x‖+‖y‖ :=
  ⟨norm_mul ..,norm_add_le ..⟩

theorem lemma_8_1_3_1 {z : ℂ} {e : ℝ} (h : ‖z‖ < e) : |z.re| < e ∧ |z.im| < e :=
  ⟨(abs_re_le_norm z).trans_lt h,(abs_im_le_norm z).trans_lt h⟩
theorem lemma_8_1_3_2 {z : ℂ} {e a b : ℝ} (_ : 0 < a) (_ : 0 < b)
    (s : a+b = 1) (h : |z.re| < a*e) (k : |z.im| < b*e) : ‖z‖ < e := by
  apply (norm_le_abs_re_add_abs_im _).trans_lt
  simpa [← add_mul,s] using add_lt_add h k

theorem p294_l06 (z : definition_8_1_1) (e : ℚ) (p : 0 < e) :
    ∃ U ∈ z.1.boxes, ∃ V ∈ z.2.boxes, width U < e/2 ∧ width V < e/2 ∧
      ∀ w : ℂ, brackets U w.re → brackets V w.im → ‖w-evalZ z‖ < e := by
  obtain ⟨U,u,r⟩ := z.1.valid.1 (e/2) (half_pos p)
  obtain ⟨V,v,s⟩ := z.2.valid.1 (e/2) (half_pos p)
  refine ⟨U,u,V,v,r,s,fun w a b => ?_⟩
  apply lemma_8_1_3_2 (a := 1/2) (b := 1/2) (by norm_num) (by norm_num) (by norm_num)
  · have h : (U.snd:ℝ)-U.fst < (e:ℝ)/2 := by unfold width at r; exact_mod_cast r
    change |w.re-val z.1| < _
    exact abs_lt.mpr (by constructor <;> linarith [a.1,a.2,(inside u).1,(inside u).2])
  have h : (V.snd:ℝ)-V.fst < (e:ℝ)/2 := by unfold width at s; exact_mod_cast s
  change |w.im-val z.2| < _
  exact abs_lt.mpr (by constructor <;> linarith [b.1,b.2,(inside v).1,(inside v).2])

abbrev exercise_8_1_1 := proposition_8_1_2_1

abbrev ComplexPresentation := @definition_8_1_1
abbrev ComplexEquality := @definition_8_1_1_eq
abbrev RealAxis := @p293_l04
abbrev ImaginaryAxisUnit := @p293_l06
abbrev ComplexPanelSum := @p293_l07
abbrev ComplexPanelProduct := @p293_l09
abbrev ScaleBothCoordinates := @p293_l11
abbrev CartesianExpansion := @p293_l13
abbrev ImaginarySquare := @p293_l16
abbrev ComplexApartness := @p293_l17
abbrev IntervalComplexInverse := @p293_l18
abbrev EuclideanModulus := @p293_l40
abbrev ComplexPanelConjugate := @p293_l44
abbrev ComplexRingLaws := @proposition_8_1_2_1
abbrev ConjugateLaws := @proposition_8_1_2_2
abbrev InverseAtTwo := @proposition_8_1_2_inv_counterexample
abbrev SquaredDenominator := @proposition_8_1_2_inv_corrected
abbrev ComplexMetricLaws := @proposition_8_1_2_3
abbrev SmallCoordinates := @lemma_8_1_3_1
abbrev SplitComplexTolerance := @lemma_8_1_3_2
abbrev RationalRectangle := @p294_l06
abbrev ComplexAlgebraPractice := @exercise_8_1_1

end
end Bridger.RealAnalysisConstructive.Chapter08
