import Copson.MetricSpaces.Chapter01.Limits
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases

noncomputable section
open Filter Topology
namespace Copson.MetricSpaces.Chapter01

abbrev p006_l04 := Option ℂ
abbrev ExtendedPlane := p006_l04

private def scale (z : ℂ) : ℝ := 1 + ‖z‖ ^ 2
private lemma scalePositive (z : ℂ) : 0 < scale z := by unfold scale; positivity

def spherePoint : ExtendedPlane → EuclideanSpace ℝ (Fin 3)
  | none => !₂[0, 0, 1]
  | some z => !₂[2 * z.re / scale z, 2 * z.im / scale z, 1 - 2 / scale z]

def p006_l06 (z w : ExtendedPlane) := dist (spherePoint z) (spherePoint w)
abbrev Chord := p006_l06

private lemma coordinates (z : ℂ) : scale z = 1 + (z.re * z.re + z.im * z.im) := by
  rw [scale, Complex.sq_norm, Complex.normSq_apply]

theorem p006_l09 (point : ExtendedPlane) :
    ‖spherePoint point‖ = 1 ∧ ∀ z, point = some z →
      (spherePoint point 0 / (1 - spherePoint point 2) = z.re ∧
       spherePoint point 1 / (1 - spherePoint point 2) = z.im) := by
  cases point with
  | none =>
    have squared : ‖spherePoint none‖ ^ 2 = 1 := by
      simp [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ, spherePoint]
    exact ⟨by nlinarith [norm_nonneg (spherePoint none)], by simp⟩
  | some z =>
    have positive := scalePositive z
    have squared : ‖spherePoint (some z)‖ ^ 2 = 1 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      simp [Fin.sum_univ_succ, spherePoint]
      field_simp
      rw [coordinates]
      ring
    refine ⟨by nlinarith [norm_nonneg (spherePoint (some z))], ?_⟩
    rintro w equality
    cases equality
    simp [spherePoint, sub_sub_cancel]
    all_goals first | constructor <;> field_simp | field_simp
abbrev UnitSphereProjection := p006_l09

theorem p006_l10 : Set.range spherePoint = {point | ‖point‖ = 1} := by
  ext point
  constructor
  · rintro ⟨z, rfl⟩
    exact (p006_l09 z).1
  · intro onSphere
    change ‖point‖ = 1 at onSphere
    have sum : point 0 ^ 2 + (point 1 ^ 2 + point 2 ^ 2) = 1 := by
      simpa [onSphere, Fin.sum_univ_succ] using (EuclideanSpace.real_norm_sq_eq point).symm
    by_cases pole : point 2 = 1
    · rw [pole] at sum
      have first : point 0 = 0 := by nlinarith [sq_nonneg (point 1)]
      have second : point 1 = 0 := by nlinarith [sq_nonneg (point 0)]
      refine ⟨none, ?_⟩
      ext i
      fin_cases i <;> simp [spherePoint, first, second, pole]
    · have nonzero : 1 - point 2 ≠ 0 := sub_ne_zero.mpr (Ne.symm pole)
      let z : ℂ := ⟨point 0 / (1 - point 2), point 1 / (1 - point 2)⟩
      have factor : scale z = 2 / (1 - point 2) := by
        rw [coordinates]
        dsimp only [z]
        field_simp
        nlinarith
      refine ⟨some z, ?_⟩
      ext i
      fin_cases i
      · change 2 * z.re / scale z = point 0
        rw [factor]
        dsimp only [z]
        field_simp <;> ring
      · change 2 * z.im / scale z = point 1
        rw [factor]
        dsimp only [z]
        field_simp <;> ring
      · change 1 - 2 / scale z = point 2
        rw [factor]
        field_simp <;> ring
abbrev SphereImage := p006_l10

theorem p006_l08 (z w : ℂ) :
    Chord (some z) (some w) =
      2 * ‖z - w‖ / Real.sqrt ((1 + ‖z‖ ^ 2) * (1 + ‖w‖ ^ 2)) := by
  change dist (spherePoint (some z)) (spherePoint (some w)) =
    2 * ‖z - w‖ / Real.sqrt (scale z * scale w)
  have positiveZ := scalePositive z
  have positiveW := scalePositive w
  apply (sq_eq_sq₀ dist_nonneg (by positivity)).mp
  rw [EuclideanSpace.dist_sq_eq, div_pow, Real.sq_sqrt (by positivity), mul_pow,
    Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
  simp [Fin.sum_univ_succ, spherePoint, Real.dist_eq, sq_abs]
  field_simp
  simp only [coordinates]
  ring
abbrev FiniteChordFormula := p006_l08

theorem p006_l12 (z w via : ExtendedPlane) : Chord z w ≤ Chord z via + Chord via w :=
  dist_triangle _ _ _
abbrev ChordTriangle := p006_l12

theorem p006_l15 (bound : ℝ) : ∃ z w : ℂ, bound < dist z w := by
  refine ⟨↑(|bound| + 1), 0, ?_⟩
  rw [dist_zero_right, Complex.norm_real, Real.norm_eq_abs]
  exact lt_of_lt_of_le (by linarith [le_abs_self bound] : bound < |bound| + 1) (le_abs_self _)
abbrev UnboundedOrdinaryPlane := p006_l15

theorem p006_l18 (z w : ExtendedPlane) : Chord z w ≤ 2 := by
  unfold Chord p006_l06
  calc
    _ ≤ dist (spherePoint z) 0 + dist 0 (spherePoint w) := dist_triangle _ _ _
    _ = 2 := by rw [dist_zero_right, dist_zero_left, (p006_l09 z).1, (p006_l09 w).1]; norm_num
abbrev SphereDiameterBound := p006_l18

theorem p006_l20 (z : ℂ) : Chord (some z) none = 2 / Real.sqrt (1 + ‖z‖ ^ 2) := by
  change dist (spherePoint (some z)) (spherePoint none) = 2 / Real.sqrt (scale z)
  have positive := scalePositive z
  apply (sq_eq_sq₀ dist_nonneg (by positivity)).mp
  rw [EuclideanSpace.dist_sq_eq, div_pow, Real.sq_sqrt positive.le]
  simp [Fin.sum_univ_succ, spherePoint, Real.dist_eq, sq_abs]
  field_simp
  simp only [coordinates]
  ring
abbrev ChordToInfinity := p006_l20

theorem p006_l13 (terms : Sequence ℂ) (limit : ℂ) :
    NullSequence (fun n => Chord (some (terms n)) (some limit)) ↔
      Tendsto terms atTop (𝓝 limit) := by
  have decomposition (z : ℂ) :
      Chord (some z) (some limit) = ‖z - limit‖ * Chord (some z) none /
        Real.sqrt (1 + ‖limit‖ ^ 2) := by
    rw [p006_l08, p006_l20, Real.sqrt_mul (by positivity)]
    field_simp <;> ring
  constructor
  · intro small
    have sphereLimit : Tendsto (fun n => spherePoint (some (terms n))) atTop
        (𝓝 (spherePoint (some limit))) := tendsto_iff_dist_tendsto_zero.mpr small
    have height : Tendsto (fun n => Chord (some (terms n)) none) atTop
        (𝓝 (Chord (some limit) none)) := sphereLimit.dist tendsto_const_nhds
    have away (z : ℂ) : Chord (some z) none ≠ 0 := by rw [p006_l20]; positivity
    have recover (z : ℂ) :
        Chord (some z) (some limit) * Real.sqrt (1 + ‖limit‖ ^ 2) / Chord (some z) none =
        ‖z - limit‖ := by
      rw [decomposition]
      have := away z
      field_simp
    rw [p005_l27]
    unfold NullSequence p005_l17 at *
    have quotient :=
      (small.mul (tendsto_const_nhds (x := Real.sqrt (1 + ‖limit‖ ^ 2)))).div height (away limit)
    simp only [zero_mul, zero_div] at quotient
    exact quotient.congr fun n => recover (terms n)
  · intro convergence
    have normLimit := (p005_l27 terms limit).mp convergence
    unfold NullSequence p005_l17 at *
    have height : Tendsto (fun n => Chord (some (terms n)) none) atTop
        (𝓝 (Chord (some limit) none)) := by
      simp only [p006_l20]
      exact tendsto_const_nhds.div (tendsto_const_nhds.add (convergence.norm.pow 2)).sqrt
        (by positivity)
    simpa only [decomposition, zero_mul, zero_div] using
      (normLimit.mul height).div_const (Real.sqrt (1 + ‖limit‖ ^ 2))
abbrev FiniteChordConvergence := p006_l13

theorem p006_l24 (z : ℂ) {ε : ℝ} (positive : 0 < ε) (small : ε < 2) :
    Chord (some z) none < ε ↔ Real.sqrt (4 / ε ^ 2 - 1) < ‖z‖ := by
  have radicand : 0 ≤ 4 / ε ^ 2 - 1 := by
    rw [sub_nonneg, le_div_iff₀ (by positivity)]
    nlinarith
  rw [p006_l20, div_lt_iff₀ (by positivity), Real.sqrt_lt radicand (norm_nonneg z),
    sub_lt_iff_lt_add, div_lt_iff₀ (by positivity),
    ← sq_lt_sq₀ (show (0 : ℝ) ≤ 2 by norm_num)
      (show 0 ≤ ε * Real.sqrt (1 + ‖z‖ ^ 2) by positivity),
    mul_pow, Real.sq_sqrt (by positivity)]
  ring_nf
abbrev InfinityThreshold := @p006_l24

theorem p006_l26 (bound : ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ ε < 2 ∧ bound < Real.sqrt (4 / ε ^ 2 - 1) := by
  let ε := 1 / Real.sqrt (1 + bound ^ 2)
  have positive : 0 < ε := by unfold ε; positivity
  have root := Real.sq_sqrt (show 0 ≤ 1 + bound ^ 2 by positivity)
  have small : ε < 2 := by
    unfold ε
    rw [div_lt_iff₀ (by positivity)]
    have lower : 1 ≤ Real.sqrt (1 + bound ^ 2) :=
      (Real.le_sqrt zero_le_one (by positivity)).mpr (by nlinarith [sq_nonneg bound])
    linarith
  refine ⟨ε, positive, small, (le_abs_self bound).trans_lt ?_⟩
  rw [Real.lt_sqrt (abs_nonneg _), sq_abs, lt_sub_iff_add_lt, lt_div_iff₀ (by positivity)]
  unfold ε
  rw [div_pow, root]
  field_simp
  nlinarith [sq_nonneg bound]
abbrev CofinalInfinityThresholds := p006_l26

theorem p006_l21 (terms : Sequence ℂ) :
    Tendsto (fun n => ‖terms n‖) atTop atTop ↔ ∀ ε : ℝ, 0 < ε → ε < 2 →
      {n | ¬ Chord (some (terms n)) none < ε}.Finite := by
  constructor
  · intro escape ε positive small
    rw [← eventually_cofinite, Nat.cofinite_eq_atTop]
    exact (escape.eventually (eventually_gt_atTop _)).mono fun n large =>
      (p006_l24 _ positive small).mpr large
  · intro close
    apply tendsto_atTop.2
    intro bound
    obtain ⟨ε, positive, small, large⟩ := p006_l26 bound
    have tail := close ε positive small
    rw [← eventually_cofinite, Nat.cofinite_eq_atTop] at tail
    exact tail.mono fun n near => (large.trans ((p006_l24 _ positive small).mp near)).le
abbrev ConvergenceToInfinity := p006_l21

end Copson.MetricSpaces.Chapter01
