import Bruckner.ElementaryRealAnalysis.Chapter12.PlanarImplicit
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Positivity

/-! Examples 12.39, 12.41 and 12.42; Figures 12.6–7.
Example 12.41 requires a distinction between a solution in the sense of
(75), even a continuous one, and a differentiable solution. -/

noncomputable section
namespace Bruckner.ElementaryRealAnalysis.Chapter12

open Chapter11 Filter Set Real
open scoped Topology

abbrev example_12_39_function (z : Rn 2) : ℝ := z 1 ^ 2 - z 0

abbrev SidewaysParabolaEquation := example_12_39_function

theorem example_12_39 (x y : ℝ) :
    (SidewaysParabolaEquation !₂[x, y] = 0 ↔ x = y ^ 2) ∧
    (SidewaysParabolaEquation !₂[x, y] = 0 ↔
      0 ≤ x ∧ (y = √x ∨ y = -√x)) := by
  change (y ^ 2 - x = 0 ↔ x = y ^ 2) ∧ (y ^ 2 - x = 0 ↔ _)
  refine ⟨sub_eq_zero.trans eq_comm, ?_⟩
  rw [sub_eq_zero, ← sq_eq_sq_iff_eq_or_eq_neg]
  constructor
  · intro h
    have hx : 0 ≤ x := h ▸ sq_nonneg y
    exact ⟨hx, h.trans (sq_sqrt hx).symm⟩
  · rintro ⟨hx, h⟩
    exact h.trans (sq_sqrt hx)

abbrev ParabolaSolvedInEitherCoordinate := example_12_39

theorem p771_l23 {x : ℝ} (hx : 0 < x) :
    SidewaysParabolaEquation !₂[x, √x] = 0 ∧
    SidewaysParabolaEquation !₂[x, -√x] = 0 ∧ -√x < √x := by
  have h := sqrt_pos.mpr hx
  exact ⟨(example_12_39 _ _).2.mpr ⟨hx.le, .inl rfl⟩,
    (example_12_39 _ _).2.mpr ⟨hx.le, .inr rfl⟩, by linarith⟩

abbrev EveryPositiveAbscissaHasTwoDistinctOrdinates := @p771_l23

theorem p771_l24 {a b : ℝ} (ha : 0 < a) (hb : SidewaysParabolaEquation !₂[a, b] = 0) :
    ∃ φ : ℝ → ℝ, (φ = Real.sqrt ∨ φ = fun t => -√t) ∧ φ a = b ∧
      ContinuousOn φ (Ioi 0) ∧ Ioi 0 ∈ 𝓝 a ∧ SolvesPlanarEquationOn SidewaysParabolaEquation φ (Ioi 0) := by
  rcases ((example_12_39 a b).2.mp hb).2 with h | h
  · exact ⟨Real.sqrt, .inl rfl, h.symm, continuous_sqrt.continuousOn, Ioi_mem_nhds ha,
      fun _ ht => (p771_l23 ht).1⟩
  · exact ⟨fun t => -√t, .inr rfl, h.symm, continuous_sqrt.neg.continuousOn, Ioi_mem_nhds ha,
      fun _ ht => (p771_l23 ht).2.1⟩

abbrev ChooseAContinuousSquareRootBranchThroughEitherPoint := @p771_l24

theorem p771_l26 {I : Set ℝ} (hI : I ∈ 𝓝 (0 : ℝ)) :
    ¬ ∃ φ, SolvesPlanarEquationOn SidewaysParabolaEquation φ I := by
  rintro ⟨φ, hφ⟩
  obtain ⟨l, r, h₀, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp hI
  obtain ⟨t, ht, ht'⟩ := exists_between h₀.1
  exact ht'.not_ge (((example_12_39 t (φ t)).2.mp
    (hφ (hsub ⟨ht, ht'.trans h₀.2⟩))).1)

abbrev NoParabolaBranchOnANeighborhoodOfZero := @p771_l26

theorem p775_l15 (x y : ℝ) :
    ContDiff ℝ 1 SidewaysParabolaEquation ∧
    HasPartialAt SidewaysParabolaEquation 0 !₂[x, y] (-1) ∧
    HasPartialAt SidewaysParabolaEquation 1 !₂[x, y] (2 * y) := by
  have hp (i : Fin 2) : ContDiff ℝ 1 (fun z : Rn 2 => z i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  exact ⟨((hp 1).pow 2).sub (hp 0),
    ChainExamples.sliceX.mpr ((hasDerivAt_id' x).const_sub (y ^ 2)),
    ChainExamples.sliceY.mpr ((ChainExamples.square y).sub_const x)⟩

abbrev SmoothParabolaAndItsTwoFirstPartials := p775_l15

theorem p771_l27 :
    (∀ t : ℝ, SidewaysParabolaEquation !₂[t ^ 2, t] = 0) ∧
    HasDerivAt (fun t : ℝ => (!₂[t ^ 2, t] : Rn 2)) !₂[0, 1] 0 ∧
    HasPartialAt SidewaysParabolaEquation 1 !₂[0, 0] 0 ∧
    Partial SidewaysParabolaEquation 1 !₂[0, 0] = 0 := by
  have hy : HasPartialAt SidewaysParabolaEquation 1 !₂[0, 0] 0 := by
    simpa only [mul_zero] using (p775_l15 0 0).2.2
  refine ⟨fun t => (example_12_39 _ _).1.mpr rfl, ?_, hy, p713_l18 hy⟩
  simpa only [mul_zero] using
    ChainExamples.pair (ChainExamples.square 0) (hasDerivAt_id' (0 : ℝ))

abbrev VerticalVelocityAndZeroVerticalPartialAtTheVertex := p771_l27

theorem figure_12_6 {a b : ℝ} (hb : 0 < b) (hz : SidewaysParabolaEquation !₂[a, b] = 0) :
    let I := Icc (a - a / 2) (a + a / 2)
    I ∈ 𝓝 a ∧ √a = b ∧ ContinuousOn Real.sqrt I ∧
      ∀ x ∈ I, 0 < √x ∧ SidewaysParabolaEquation !₂[x, √x] = 0 ∧
        SidewaysParabolaEquation !₂[x, -√x] = 0 ∧
        ∀ y : ℝ, 0 < y → (SidewaysParabolaEquation !₂[x, y] = 0 ↔ y = √x) := by
  intro I
  have he := (example_12_39 a b).1.mp hz
  have ha : 0 < a := by rw [he]; positivity
  refine ⟨Icc_mem_nhds (sub_lt_self _ (half_pos ha)) (lt_add_of_pos_right _ (half_pos ha)),
    (sqrt_eq_iff_eq_sq ha.le hb.le).mpr he, continuous_sqrt.continuousOn, ?_⟩
  intro x hx
  have hx' : 0 < x := by linarith [hx.1]
  refine ⟨sqrt_pos.mpr hx', (p771_l23 hx').1, (p771_l23 hx').2.1, fun y hy => ?_⟩
  rw [(example_12_39 x y).1, ← sqrt_eq_iff_eq_sq hx'.le hy.le, eq_comm]

abbrev HighlightedUpperArcIsAGraphOverTheMarkedInterval := @figure_12_6

theorem figure_12_7 {a b : ℝ} (hb : 0 < b) (hz : SidewaysParabolaEquation !₂[a, b] = 0) :
    let I := Ioo (a - a / 2) (a + a / 2)
    let c := b - b / 2
    let d := b + b / 2
    a ∈ I ∧ b ∈ Ioo c d ∧ ∀ x ∈ I,
      SidewaysParabolaEquation !₂[x, c] < 0 ∧ 0 < SidewaysParabolaEquation !₂[x, d] ∧
      √x ∈ Ioo c d ∧ ∀ y ∈ Icc c d, 0 < Partial SidewaysParabolaEquation 1 !₂[x, y] ∧
        (SidewaysParabolaEquation !₂[x, y] = 0 ↔ y = √x) := by
  intro I c d
  have he := (example_12_39 a b).1.mp hz
  have ha : 0 < a := by rw [he]; positivity
  have hc : 0 < c := by dsimp [c]; linarith
  have hd : 0 < d := by dsimp [d]; linarith
  refine ⟨⟨sub_lt_self _ (half_pos ha), lt_add_of_pos_right _ (half_pos ha)⟩,
    ⟨sub_lt_self _ (half_pos hb), lt_add_of_pos_right _ (half_pos hb)⟩, ?_⟩
  intro x hx
  have hl : c ^ 2 < x := by dsimp [c]; nlinarith [hx.1]
  have hr : x < d ^ 2 := by dsimp [d]; nlinarith [hx.2]
  have hpos : 0 < x := (sq_nonneg c).trans_lt hl
  refine ⟨sub_neg.mpr hl, sub_pos.mpr hr,
    ⟨(Real.lt_sqrt hc.le).mpr hl, (Real.sqrt_lt hpos.le hd.le).mpr hr⟩, ?_⟩
  intro y hy
  have hy' := hc.trans_le hy.1
  rw [p713_l18 (p775_l15 x y).2.2]
  exact ⟨by positivity, ((figure_12_6 hb hz).2.2.2 x (Ioo_subset_Icc_self hx)).2.2.2 y hy'⟩

abbrev CenteredParabolaRectangleCutsOnlyTheUpperBranch := @figure_12_7

abbrev example_12_41_function (z : Rn 2) : ℝ := z 0 ^ 2 - z 1 ^ 4

abbrev QuarticImplicitEquation := example_12_41_function

theorem example_12_41_local :
    Ioi (0 : ℝ) ∈ 𝓝 1 ∧ √(1 : ℝ) = 1 ∧ ContDiffOn ℝ 1 Real.sqrt (Ioi 0) ∧
      SolvesPlanarEquationOn QuarticImplicitEquation Real.sqrt (Ioi 0) := by
  refine ⟨Ioi_mem_nhds zero_lt_one, sqrt_one,
    fun x hx => (Real.contDiffAt_sqrt (show 0 < x from hx).ne').contDiffWithinAt, ?_⟩
  intro x hx
  change x ^ 2 - √x ^ 4 = 0
  rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, sq_sqrt (show 0 < x from hx).le, sub_self]

abbrev QuarticHasASmoothPositiveBranchThroughOne := example_12_41_local

-- A continuous solution exists even on the whole line, contrary to the
-- unrestricted nonexistence assertion at PDF 775:11.
theorem example_12_41_counterexample :
    let φ := fun x : ℝ => √(|x|)
    φ 1 = 1 ∧ φ 0 = 0 ∧ Continuous φ ∧ SolvesPlanarEquationOn QuarticImplicitEquation φ univ := by
  intro φ
  refine ⟨by simp [φ], by simp [φ], continuous_sqrt.comp continuous_abs, ?_⟩
  intro x _
  change x ^ 2 - (√(|x|)) ^ 4 = 0
  rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, sq_sqrt (abs_nonneg x), sq_abs, sub_self]

abbrev QuarticAdmitsAGlobalContinuousSolutionThroughOne := example_12_41_counterexample

theorem example_12_41_corrected {I : Set ℝ} (hI : I ∈ 𝓝 (0 : ℝ))
    {φ : ℝ → ℝ} (hφ : SolvesPlanarEquationOn QuarticImplicitEquation φ I) :
    ¬ DifferentiableAt ℝ φ 0 := by
  intro hd
  apply not_differentiableAt_abs_zero
  apply (hd.fun_pow 2).congr_of_eventuallyEq
  filter_upwards [hI] with x hx
  have he : x ^ 2 = (φ x) ^ 4 := sub_eq_zero.mp (hφ hx)
  change |x| = φ x ^ 2
  rw [← sqrt_sq_eq_abs, he, show (4 : ℕ) = 2 * 2 by norm_num, pow_mul,
    sqrt_sq (sq_nonneg _)]

abbrev QuarticHasNoDifferentiableBranchAcrossZero := @example_12_41_corrected

theorem example_12_42_regular {x y : ℝ} (hz : SidewaysParabolaEquation !₂[x, y] = 0)
    (hy : y ≠ 0) :
    Partial SidewaysParabolaEquation 1 !₂[x, y] ≠ 0 ∧
    ∃ φ : ℝ → ℝ, φ x = y ∧ ContDiffAt ℝ 1 φ x ∧
      (∀ᶠ t in 𝓝 x, SidewaysParabolaEquation !₂[t, φ t] = 0) ∧
      ∀ ψ : ℝ → ℝ, ContinuousAt ψ x → ψ x = y →
        (∀ᶠ t in 𝓝 x, SidewaysParabolaEquation !₂[t, ψ t] = 0) → ψ =ᶠ[𝓝 x] φ := by
  have hn : Partial SidewaysParabolaEquation 1 !₂[x, y] ≠ 0 := by
    rw [p713_l18 (p775_l15 x y).2.2]
    exact mul_ne_zero two_ne_zero hy
  exact ⟨hn, p772_l12 isOpen_univ (p775_l15 x y).1.contDiffOn (mem_univ _) hz hn⟩

abbrev NonzeroParabolaOrdinatesGiveRegularImplicitBranches := @example_12_42_regular

theorem example_12_42 {I : Set ℝ} (hI : I.OrdConnected) (h₄ : (4 : ℝ) ∈ I) (h₀ : 0 ∉ I) :
    √(4 : ℝ) = 2 ∧ ContDiffOn ℝ 1 Real.sqrt I ∧
      SolvesPlanarEquationOn SidewaysParabolaEquation Real.sqrt I ∧
      ∀ x ∈ I, HasDerivAt Real.sqrt (1 / (2 * √x)) x ∧
        -Partial SidewaysParabolaEquation 0 !₂[x, √x] /
          Partial SidewaysParabolaEquation 1 !₂[x, √x] = 1 / (2 * √x) := by
  have hp (x : ℝ) (hx : x ∈ I) : 0 < x :=
    lt_of_not_ge fun h => h₀ (hI.out hx h₄ ⟨h, by norm_num⟩)
  refine ⟨(sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).mpr (by norm_num),
    fun x hx => (Real.contDiffAt_sqrt (hp x hx).ne').contDiffWithinAt,
    fun x hx => (p771_l23 (hp x hx)).1, fun x hx => ⟨Real.hasDerivAt_sqrt (hp x hx).ne', ?_⟩⟩
  rw [p713_l18 (p775_l15 x √x).2.1, p713_l18 (p775_l15 x √x).2.2, neg_neg]

abbrev PositiveRootThroughFourAndItsImplicitDerivative := @example_12_42

theorem p775_l16 {I : Set ℝ} (hI : I.OrdConnected) (h₄ : (4 : ℝ) ∈ I) (h₀ : 0 ∉ I)
    {φ : ℝ → ℝ} (hc : ContinuousOn φ I) (hφ : φ 4 = 2)
    (hz : SolvesPlanarEquationOn SidewaysParabolaEquation φ I) :
    EqOn φ Real.sqrt I := by
  intro x hx
  have he := (example_12_39 x (φ x)).1.mp (hz hx)
  have hp : 0 < φ x := by
    refine lt_of_not_ge fun h => ?_
    obtain ⟨t, ht, ht'⟩ := hI.isPreconnected.intermediate_value hx h₄ hc
      (show (0 : ℝ) ∈ Icc (φ x) (φ 4) from ⟨h, by rw [hφ]; norm_num⟩)
    have ht₀ : t = 0 := by simpa [ht'] using (example_12_39 t (φ t)).1.mp (hz ht)
    exact h₀ (ht₀ ▸ ht)
  have hx₀ : 0 ≤ x := ((example_12_39 x (φ x)).2.mp (hz hx)).1
  exact ((sqrt_eq_iff_eq_sq hx₀ hp.le).mpr he).symm

abbrev AContinuousParabolaBranchThroughFourCannotSwitchSigns := @p775_l16

end Bruckner.ElementaryRealAnalysis.Chapter12
