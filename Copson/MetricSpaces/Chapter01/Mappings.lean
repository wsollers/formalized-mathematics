import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Complex.Conformal
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Set.Restrict
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

noncomputable section
open Set FormalMultilinearSeries
namespace Copson.MetricSpaces.Chapter01

def cayley (z : ℂ) := (z - 1) / (z + 1)

private lemma rightDenominator {z : ℂ} (right : 0 < z.re) : z + 1 ≠ 0 := by
  intro vanishes
  have realPart := congrArg Complex.re vanishes
  simp only [Complex.add_re, Complex.one_re, Complex.zero_re] at realPart
  linarith

theorem p022_l22 {z : ℂ} (right : 0 < z.re) :
    ‖cayley z‖ < 1 ∧ ConformalAt cayley z := by
  have nonzero := rightDenominator right
  constructor
  · rw [cayley, norm_div, div_lt_one (norm_pos_iff.mpr nonzero),
      ← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)]
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.add_re,
      Complex.sub_im, Complex.add_im, Complex.one_re, Complex.one_im]
    linarith
  · have derivative := ((hasDerivAt_id' z).sub_const 1).fun_div
      ((hasDerivAt_id' z).add_const 1) nonzero
    apply derivative.differentiableAt.conformalAt
    rw [derivative.deriv]
    exact div_ne_zero (by ring_nf <;> norm_num) (pow_ne_zero _ nonzero)
abbrev ConformalHalfPlaneMap := @p022_l22

theorem p023_l11 : BijOn cayley {z : ℂ | 0 < z.re} {w | ‖w‖ < 1} := by
  refine ⟨fun _ right => (p022_l22 right).1, ?_, ?_⟩
  · intro z rightZ w rightW same
    have cross := (div_eq_div_iff (rightDenominator rightZ) (rightDenominator rightW)).mp same
    apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show (2 : ℂ) * (z - w) = 0 from by
      calc
        _ = (z - 1) * (w + 1) - (w - 1) * (z + 1) := by ring
        _ = 0 := sub_eq_zero.mpr cross)).resolve_left
    norm_num
  · intro w inside
    change ‖w‖ < 1 at inside
    have nonzero : 1 - w ≠ 0 := by
      intro equality
      rw [← sub_eq_zero.mp equality, norm_one] at inside
      exact lt_irrefl _ inside
    let z := (1 + w) / (1 - w)
    have right : 0 < z.re := by
      have small := (sq_lt_sq₀ (norm_nonneg w) zero_le_one).mpr inside
      rw [Complex.sq_norm, Complex.normSq_apply] at small
      unfold z
      rw [Complex.div_re, ← add_div]
      apply div_pos _ (Complex.normSq_pos.mpr nonzero)
      simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
        Complex.one_re, Complex.one_im]
      linarith
    refine ⟨z, right, (div_eq_iff (rightDenominator right)).mpr ?_⟩
    unfold z
    field_simp
    ring
abbrev CayleyBijection := p023_l11

section Graphs
variable {X Y Z : Type*}

theorem p023_l02 [Nonempty X] [Nonempty Y] (mapping : X → Y) (x : X) :
    (∃! y, (x, y) ∈ graphOn mapping univ) ∧
      (∀ y, y ∈ range mapping ↔ ∃ source, mapping source = y) := by
  refine ⟨⟨mapping x, by simp, fun y member => ?_⟩, fun _ => Iff.rfl⟩
  exact (mem_graphOn.mp member).2.symm
abbrev MappingAndRange := @p023_l02

theorem p023_l08 [Nonempty X] [Nonempty Y] (mapping : X → Y) :
    range mapping = univ ∨ range mapping ⊂ univ :=
  Set.eq_or_ssubset_of_subset (subset_univ _)
abbrev RangeAlternatives := @p023_l08

theorem p023_l10 [Nonempty X] (mapping : X → Y) (value : Y) :
    range mapping = {value} ↔ ∀ x, mapping x = value := by
  constructor
  · intro singleton x
    exact mem_singleton_iff.mp (singleton ▸ mem_range_self (f := mapping) x)
  · intro constant
    rw [show mapping = (fun _ => value) from funext constant, range_const]
abbrev ConstantRange := @p023_l10

theorem p023_l15 : graphOn (fun x : ℝ => x ^ 2) univ =
    {point : ℝ × ℝ | point.2 = point.1 ^ 2} := by
  ext point
  simp [eq_comm]
abbrev ParabolaGraph := p023_l15

theorem p023_l21 [Nonempty X] [Nonempty Y] (graph : Set (X × Y)) :
    (∀ x, ∃! y, (x, y) ∈ graph) ↔ ∃! mapping : X → Y, graph = graphOn mapping univ := by
  constructor
  · intro functional
    let mapping := fun x => (functional x).exists.choose
    have member (x : X) : (x, mapping x) ∈ graph := (functional x).exists.choose_spec
    have unique (x : X) (y : Y) (belongs : (x, y) ∈ graph) : y = mapping x :=
      (functional x).unique belongs (member x)
    refine ⟨mapping, ?_, ?_⟩
    · ext ⟨x, y⟩
      simp only [mem_graphOn, mem_univ, true_and]
      exact ⟨fun belongs => (unique x y belongs).symm, fun equal => equal ▸ member x⟩
    · intro other represents
      funext x
      exact unique x _ (by rw [represents]; simp)
  · rintro ⟨mapping, rfl, _⟩ x
    exact (p023_l02 mapping x).1
abbrev FunctionalGraphCriterion := @p023_l21

theorem p023_l26 (mapping : X × Y → Z) (x : X) (y : Y) :
    ∃! value, ((x, y), value) ∈ graphOn mapping univ :=
  ⟨mapping (x, y), by simp, fun _ member => (mem_graphOn.mp member).2.symm⟩
abbrev ProductDomainEvaluation := @p023_l26

def p024_l04 (part : Set X) (restricted : part → Y) (extended : X → Y) : Prop :=
  part ⊂ univ ∧ ∀ x : part, restricted x = extended x
abbrev ProperExtension := @p024_l04

theorem p024_l08 (part : Set X) (restricted : part → Y) (extended : X → Y) :
    p024_l04 part restricted extended ↔ part ⊂ univ ∧ restricted = part.restrict extended :=
  ⟨fun data => ⟨data.1, funext data.2⟩, fun data => ⟨data.1, congrFun data.2⟩⟩
abbrev ExtensionRestriction := @p024_l08
end Graphs

theorem p023_l32 (coefficients : ℕ → ℂ) :
    AnalyticOnNhd ℂ (fun z : ℂ => ∑' n, coefficients n * z ^ n)
      (Metric.eball 0 (ofScalars ℂ coefficients).radius) := by
  have regular : AnalyticOnNhd ℂ (ofScalarsSum coefficients : ℂ → ℂ)
      (Metric.eball 0 (ofScalars ℂ coefficients).radius) := (ofScalars ℂ coefficients).analyticOnNhd
  simpa only [ofScalarsSum_eq_tsum, smul_eq_mul] using regular
abbrev AnalyticSeriesSum := p023_l32

def p023_l35 (radius : ℝ) (original extension : ℂ → ℂ) (region : Set ℂ) :=
  0 < radius ∧ IsOpen region ∧ IsConnected region ∧ Metric.ball 0 radius ⊂ region ∧
  AnalyticOnNhd ℂ original (Metric.ball 0 radius) ∧ AnalyticOnNhd ℂ extension region ∧
  EqOn original extension (Metric.ball 0 radius)
abbrev AnalyticContinuation := p023_l35

theorem p023_l34 :
    (∀ z : ℂ, Summable (fun n : ℕ => z ^ n) ↔ ‖z‖ < 1) ∧
    AnalyticContinuation 1 (fun z => ∑' n : ℕ, z ^ n) (fun z => (1 - z)⁻¹)
      {z | z.re < 1} := by
  let region := {z : ℂ | z.re < 1}
  have contains : Metric.ball (0 : ℂ) 1 ⊆ region := by
    intro z inside
    exact (Complex.re_le_norm z).trans_lt (by simpa [Metric.mem_ball] using inside)
  have convex : Convex ℝ region := convex_halfSpace_lt Complex.reLm.isLinear 1
  have regular : AnalyticOnNhd ℂ (fun z : ℂ => (1 - z)⁻¹) region := by
    intro z inside
    apply (analyticAt_const.sub analyticAt_id).inv
    change 1 - z ≠ 0
    intro equal
    change z.re < 1 at inside
    simpa [← sub_eq_zero.mp equal] using inside
  have agree : EqOn (fun z : ℂ => ∑' n : ℕ, z ^ n) (fun z => (1 - z)⁻¹) (Metric.ball 0 1) :=
    fun _ inside => (hasSum_geometric_of_norm_lt_one (by simpa [Metric.mem_ball] using inside)).tsum_eq
  refine ⟨fun _ => summable_geometric_iff_norm_lt_one, zero_lt_one,
    isOpen_lt Complex.continuous_re continuous_const, convex.isConnected ⟨0, by simp [region]⟩,
    ⟨contains, ?_⟩, ?_, regular, agree⟩
  · intro subset
    have inside := subset (show (-1 : ℂ) ∈ region by simp [region])
    simpa [Metric.mem_ball] using inside
  · intro z inside
    exact (regular z (contains inside)).congr
      (Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds inside) fun _ member =>
        (agree member).symm)
abbrev GeometricSeriesContinuation := p023_l34

end Copson.MetricSpaces.Chapter01
