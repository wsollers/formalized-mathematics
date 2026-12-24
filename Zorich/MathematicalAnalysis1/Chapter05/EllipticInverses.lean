import Zorich.MathematicalAnalysis1.Chapter05.AlgebraicPrimitives
import Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv

namespace Zorich.MathematicalAnalysis1.Chapter05
noncomputable section
open Set Filter Topology PeriodPair

-- The integral is a primitive, as in §5.7.1, with its additive
-- constant fixed by the inverse relation. The branch of the square
-- root must be analytic near the value where we invert.
def InverseRadicalIntegral (y P : ℂ → ℂ) (z : ℂ) : Prop :=
  ∃ integral radical : ℂ → ℂ,
    AnalyticAt ℂ integral (y z) ∧ AnalyticAt ℂ radical (y z) ∧
    (∀ᶠ t in 𝓝 z, integral (y t) = t) ∧
    (∀ᶠ w in 𝓝 (y z), y (integral w) = w ∧ radical w ≠ 0 ∧
      (radical w)^2 = P w ∧ HasDerivAt integral (1 / radical w) w)

-- Pull the derivative back by the inverse. This makes a coherent
-- choice of the radical without introducing any global branch cut.
private theorem inverseOfRadicalEquation {y P : ℂ → ℂ} {z : ℂ}
    (analytic : AnalyticAt ℂ y z) (regular : deriv y z ≠ 0)
    (equation : ∀ᶠ t in 𝓝 z, (deriv y t)^2 = P (y t)) :
    InverseRadicalIntegral y P z := by
  have slope := analytic.hasStrictDerivAt
  let integral := slope.localInverse y (deriv y z) z regular
  have left : ∀ᶠ t in 𝓝 z, integral (y t) = t := slope.eventually_left_inverse regular
  have right : ∀ᶠ w in 𝓝 (y z), y (integral w) = w := slope.eventually_right_inverse regular
  let radical := fun w => deriv y (integral w)
  have properties : ∀ᶠ w in 𝓝 (y z), radical w ≠ 0 ∧
      (radical w)^2 = P w ∧ HasDerivAt integral (1 / radical w) w := by
    rw [← slope.map_nhds_eq regular, eventually_map]
    filter_upwards [analytic.eventually_analyticAt, analytic.deriv.continuousAt.eventually_ne regular,
      equation, left.eventually_nhds] with t smooth nonzero square inverse
    unfold radical
    rw [inverse.self_of_nhds, one_div]
    exact ⟨nonzero, square, (smooth.hasStrictDerivAt.to_local_left_inverse nonzero
      inverse).hasDerivAt⟩
  have primitive : AnalyticAt ℂ integral (y z) :=
    Complex.analyticAt_iff_eventually_differentiableAt.mpr
      (properties.mono fun _ facts => facts.2.2.differentiableAt)
  have branch : AnalyticAt ℂ radical (y z) := by
    have atCenter : AnalyticAt ℂ (deriv y) (integral (y z)) := by
      rw [left.self_of_nhds]
      exact analytic.deriv
    exact atCenter.comp primitive
  exact ⟨integral, radical, primitive, branch, left, right.and properties⟩

-- A punctured neighborhood of zero consists of regular points. Indeed,
-- after removal of the lattice term, z³ ℘′(z) tends to −2.
private theorem regularNearPole (L : PeriodPair) :
    ∀ᶠ z in 𝓝[≠] (0 : ℂ), ℘'[L] z ≠ 0 := by
  let scaled := fun z : ℂ => z^3 * L.derivWeierstrassPExcept 0 z - 2
  have continuous : ContinuousAt scaled 0 :=
    ((continuousAt_id.pow 3).mul (L.analyticAt_derivWeierstrassPExcept 0).continuousAt).sub
      continuousAt_const
  have nonzero : scaled 0 ≠ 0 := by norm_num [scaled]
  filter_upwards [mem_nhdsWithin_of_mem_nhds (continuous.eventually_ne nonzero),
    self_mem_nhdsWithin] with z away (hz : z ≠ 0)
  intro zero
  have difference : L.derivWeierstrassPExcept 0 z - 2 / z^3 = 0 := by
    simpa using (L.derivWeierstrassPExcept_sub 0 z).trans zero
  apply away
  unfold scaled
  rw [sub_eq_zero.mp difference]
  field_simp
  ring

private theorem inverseAtRegularPoint (L : PeriodPair) (z : ℂ) (regular : ℘'[L] z ≠ 0) :
    InverseRadicalIntegral ℘[L] (fun w => 4*w^3 - L.g₂*w - L.g₃) z := by
  have outside : z ∉ L.lattice := fun hz => regular (L.derivWeierstrassP_coe ⟨z, hz⟩)
  apply inverseOfRadicalEquation (L.analyticOnNhd_weierstrassP z outside)
  · rwa [L.deriv_weierstrassP]
  filter_upwards [L.isClosed_lattice.isOpen_compl.mem_nhds outside] with t ht
  rw [L.deriv_weierstrassP]
  exact L.derivWeierstrassP_sq t ht

-- PDF 345:51–58, printed p. 324. Supplied proof in the cubic
-- first-kind form of (5.184). Repeat the same inversion for sine
-- and identify the normalized real primitive on the central branch.
theorem p345_l51 (L : PeriodPair) :
    (∀ x : ℝ, |x| < 1 → Real.sin (Real.arcsin x) = x ∧
      HasDerivAt Real.arcsin (1 / Real.sqrt (1-x^2)) x) ∧
    InverseRadicalIntegral Complex.sin (fun w => 1-w^2) 0 ∧
    Meromorphic ℘[L] ∧ LinearIndependent ℝ ![L.ω₁, L.ω₂] ∧
    Function.Periodic ℘[L] L.ω₁ ∧ Function.Periodic ℘[L] L.ω₂ ∧
    (∀ᶠ z in 𝓝[≠] (0 : ℂ), ℘'[L] z ≠ 0) ∧
    ∀ z : ℂ, ℘'[L] z ≠ 0 →
      InverseRadicalIntegral ℘[L] (fun w => 4*w^3 - L.g₂*w - L.g₃) z := by
  refine ⟨?_, ?_, L.meromorphic_weierstrassP, L.indep,
    L.periodic_weierstrassP ⟨_, L.ω₁_mem_lattice⟩, L.periodic_weierstrassP ⟨_, L.ω₂_mem_lattice⟩,
    regularNearPole L, inverseAtRegularPoint L⟩
  · intro x inside
    exact ⟨Real.sin_arcsin (abs_lt.mp inside).1.le (abs_lt.mp inside).2.le, (p330_l30 inside).1⟩
  apply inverseOfRadicalEquation Complex.analyticAt_sin
  · simp
  exact Eventually.of_forall fun t => by
    rw [(Complex.hasDerivAt_sin t).deriv]
    linear_combination Complex.sin_sq_add_cos_sq t

abbrev EllipticFunctionsInvertFirstKindIntegrals := p345_l51

end
end Zorich.MathematicalAnalysis1.Chapter05
