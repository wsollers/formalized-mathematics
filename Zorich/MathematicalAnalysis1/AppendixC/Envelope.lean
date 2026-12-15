import Zorich.MathematicalAnalysis1.AppendixC.Rates
import Zorich.MathematicalAnalysis1.Chapter05.Differential
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Analysis.Calculus.Deriv.Pow

namespace Zorich.MathematicalAnalysis1.AppendixC
noncomputable section
open Set Real Filter Topology
open scoped ContDiff

-- The lower envelope is the negative of the dual at the opposite slope.
def envelope (x : ℝ) := -(YoungDual univ (fun t => t^4)).2 (-x)

private theorem fourthRate (p : ℝ) : HasDerivAt (fun t : ℝ => t^4) (4*p^3) p := by
  convert! hasDerivAt_pow 4 p using 1 <;> norm_num

-- In (d) it matters that the nonzero-curvature proviso of (c) is retained.
theorem p592_l20_obstruction :
    let F := fun t : ℝ => t^4
    let G := (YoungDual univ F).2
    ContDiff ℝ ∞ F ∧ StrictConvexOn ℝ univ F ∧ deriv F 0 = 0 ∧
    HasDerivAt (deriv F) 0 0 ∧ HasDerivAt G 0 0 ∧ ¬DifferentiableAt ℝ (deriv G) 0 := by
  intro F G
  have cv : StrictConvexOn ℝ univ F :=
    (by decide : Even (4:ℕ)).strictConvexOn_pow (by decide)
  have eq : deriv F = fun t => 4*t^3 := funext fun t => (fourthRate t).deriv
  have d : HasDerivAt (deriv F) 0 0 := by
    rw [eq]
    simpa using (hasDerivAt_pow 3 (0:ℝ)).const_mul 4
  have zero : deriv F 0 = 0 := by simp [eq]
  have inv (t : ℝ) : HasDerivAt G t (deriv F t) :=
    p592_l19 cv (fun y _ => (fourthRate y).differentiableAt) (by simp)
  refine ⟨by unfold F; fun_prop,cv,zero,d,by simpa only [zero] using inv 0,?_⟩
  intro h
  have j : DifferentiableAt ℝ (deriv G) (deriv F 0) := by rw [zero]; exact h
  have ident : id =ᶠ[𝓝 (0:ℝ)] deriv G ∘ deriv F :=
    Eventually.of_forall fun t => (inv t).deriv.symm
  have w := (j.hasDerivAt.comp 0 d).congr_of_eventuallyEq ident
  simpa using w.unique (hasDerivAt_id (0:ℝ))
abbrev FlatQuarticLosesDualCurvature := @p592_l20_obstruction

theorem problem_c_3_3_e_contact (p : ℝ) :
    let x := -4*p^3
    envelope x = -3*p^4 ∧ HasDerivAt envelope p x ∧
    (∀ y, Chapter05.TangentGraph envelope x p y = p*y+p^4) ∧
    (∀ q, envelope x ≤ q*x+q^4) ∧ HasDerivAt (fun q => q*x+q^4) 0 p := by
  intro x
  let F := fun t : ℝ => t^4
  have cv : StrictConvexOn ℝ univ F :=
    (by decide : Even (4:ℕ)).strictConvexOn_pow (by decide)
  have eq : -x = 4*p^3 := by unfold x; ring
  obtain ⟨m,v⟩ := (p591_l20 cv.convexOn (mem_univ p) (fourthRate p)).2.2
  have h : envelope x = -3*p^4 := by
    change -(YoungDual univ F).2 (-x) = _
    rw [eq,v]
    unfold F
    ring
  refine ⟨h,?_,?_,?_,?_⟩
  · have d : HasDerivAt (YoungDual univ F).2 p (-x) := by
      rw [eq,← (fourthRate p).deriv]
      exact p592_l19 cv (fun y _ => (fourthRate y).differentiableAt) (by simp)
    change HasDerivAt (fun t => envelope t) p x
    simpa [envelope,F,Function.comp_def,Pi.neg_def] using (d.comp x (hasDerivAt_id' x).neg).neg
  · intro y
    rw [Chapter05.TangentGraph, Chapter05.definition_5_1_4, h]
    unfold x
    ring
  · intro q
    have k : q*(4*p^3) ≤ q^4+(YoungDual univ F).2 (4*p^3) :=
      problem_c_1_1_d (mem_univ q) m
    change -(YoungDual univ F).2 (-x) ≤ _
    rw [eq]
    unfold x
    linarith
  · convert! ((hasDerivAt_id' p).mul_const x).add (fourthRate p) using 1
    unfold x
    ring
abbrev QuarticLineTangency := @problem_c_3_3_e_contact

private theorem cover (x : ℝ) : ∃ p : ℝ, x = -4*p^3 := by
  rcases le_total 0 (-x/4) with h|h
  · refine ⟨(-x/4)^((↑(3:ℕ):ℝ)⁻¹),?_⟩
    rw [rpow_inv_natCast_pow h (by decide : (3:ℕ) ≠ 0)]
    ring
  · have u : 0 ≤ x/4 := by linarith
    refine ⟨-((x/4)^((↑(3:ℕ):ℝ)⁻¹)),?_⟩
    rw [neg_pow, rpow_inv_natCast_pow u (by decide : (3:ℕ) ≠ 0)]
    ring

theorem problem_c_3_3_e (x y : ℝ) :
    (envelope x = y ↔ 256*y^3 = -27*x^4) ∧
    envelope x = -3*(|x|/4)^((4:ℝ)/3) := by
  obtain ⟨p,rfl⟩ := cover x
  rw [(problem_c_3_3_e_contact p).1]
  constructor
  · constructor
    · rintro rfl
      ring
    · intro e
      apply (by decide : Odd (3:ℕ)).pow_injective
      linarith
  · have h : |-4*p^3|/4 = |p|^3 := by rw [abs_mul,abs_pow]; norm_num <;> ring
    rw [h,← rpow_natCast_mul (abs_nonneg p) 3 ((4:ℝ)/3),
      show (↑(3:ℕ):ℝ)*(4/3) = ↑(4:ℕ) by norm_num, rpow_natCast,
      ← abs_pow, abs_of_nonneg (show 0 ≤ p^4 by positivity)]
abbrev QuarticEnvelopeEquation := @problem_c_3_3_e

end
end Zorich.MathematicalAnalysis1.AppendixC
