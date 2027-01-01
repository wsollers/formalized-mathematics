import OSearcoid.MetricSpaces.Chapter08.Criteria
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Pow

noncomputable section
namespace OSearcoid.MetricSpaces.Chapter08

open Metric Set Filter
open scoped Topology
variable {X Y : Type*} [MetricSpace X] [MetricSpace Y] {f : X → Y} {z : X} {ε δ : ℝ}

def p144_l41 (f : X → Y) (z : X) (ε : ℝ) : Set ℝ :=
  {r | 0 < r ∧ ∀ x, dist x z < r → dist (f x) (f z) < ε}
abbrev GoodRadii {X Y : Type*} [MetricSpace X] [MetricSpace Y] := @p144_l41 X Y _ _

theorem p144_l40 : ContinuousAt f z ↔ ∀ ε > 0, (GoodRadii f z ε).Nonempty :=
  Metric.continuousAt_iff
abbrev ContinuityMakesEachRadiusSetInhabited := @p144_l40

theorem p144_l43 (good : δ ∈ GoodRadii f z ε) : Ioc 0 δ ⊆ GoodRadii f z ε :=
  fun _ inside => ⟨inside.1, fun x close => good.2 x (close.trans_le inside.2)⟩
abbrev AllSmallerPositiveRadiiWork := @p144_l43

theorem question_8_1_3_finite (existsGood : (GoodRadii f z ε).Nonempty)
    (finite : BddAbove (GoodRadii f z ε)) :
    IsGreatest (GoodRadii f z ε) (sSup (GoodRadii f z ε)) := by
  obtain ⟨r, good⟩ := existsGood
  refine ⟨⟨good.1.trans_le (le_csSup finite good), fun x close => ?_⟩,
    fun _ member => le_csSup finite member⟩
  obtain ⟨s, works, fits⟩ := exists_lt_of_lt_csSup ⟨r, good⟩ close
  exact works.2 x fits
abbrev FiniteSupremumIsAnAdmissibleMaximum := @question_8_1_3_finite

theorem question_8_1_3_infinite (unbounded : ¬ BddAbove (GoodRadii f z ε)) :
    ¬ ∃ r, IsGreatest (GoodRadii f z ε) r :=
  fun ⟨r, greatest⟩ => unbounded ⟨r, greatest.2⟩
abbrev NoGreatestRadiusWhenUnbounded := @question_8_1_3_infinite

-- The function is increasing because of Errata OSearcoid-017.
theorem p144_l50 (f : X → Y) (z : X) : Monotone (GoodRadii f z) ∧
    Monotone (fun ε => (⨆ r ∈ GoodRadii f z ε, (r : EReal))) := by
  have nested : Monotone (GoodRadii f z) :=
    fun _ _ order _ member => ⟨member.1, fun x fits => (member.2 x fits).trans_le order⟩
  exact ⟨nested, fun _ _ order => iSup_mono fun r => iSup_mono' fun member =>
    ⟨nested order member, le_rfl⟩⟩
abbrev IncreasingToleranceEnlargesTheRadiusSupremum := @p144_l50

open Classical in
def radiusRatio (f : X → Y) (z : X) (ε : ℝ) :=
  if BddAbove (GoodRadii f z ε) then ε / sSup (GoodRadii f z ε) else 0

theorem p145_l10 (z : X) (y : Y) (positive : 0 < ε) :
    ¬ BddAbove (GoodRadii (fun _ => y) z ε) := by
  rintro ⟨bound, upper⟩
  exact (lt_add_one (max 0 bound) |>.trans_le (upper (show max 0 bound + 1 ∈
    GoodRadii (fun _ => y) z ε from ⟨by positivity, fun _ _ => by simpa using positive⟩))).not_ge
    (le_max_right _ _)
abbrev ConstantMapsAdmitUnboundedRadii := @p145_l10

theorem p145_l11 (constantNear : ∀ᶠ x in 𝓝 z, f x = f z) :
    ∃ r > 0, (∀ ε > 0, r ∈ GoodRadii f z ε) ∧
      Tendsto (radiusRatio f z) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨r, positive, inside⟩ := Metric.mem_nhds_iff.mp constantNear
  have works (ε : ℝ) (pos : 0 < ε) : r ∈ GoodRadii f z ε :=
    ⟨positive, fun x near => by rw [show f x = f z from inside near, dist_self]; exact pos⟩
  refine ⟨r, positive, works, ?_⟩
  have upper : Tendsto (fun ε : ℝ => ε / r) (𝓝[>] 0) (𝓝 0) := by
    simpa using (show Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) from
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).div_const r
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds upper
  · filter_upwards [self_mem_nhdsWithin] with ε (pos : 0 < ε)
    unfold radiusRatio
    split
    · next finite => exact div_nonneg pos.le (positive.le.trans (le_csSup finite (works ε pos)))
    · exact le_rfl
  filter_upwards [self_mem_nhdsWithin] with ε (pos : 0 < ε)
  unfold radiusRatio
  split
  · next finite => exact div_le_div_of_nonneg_left pos.le positive (le_csSup finite (works ε pos))
  · exact (div_pos pos positive).le
abbrev LocalConstancyForcesVanishingRadiusRatio := @p145_l11

theorem radiusUpper {x : X} (fails : ε ≤ dist (f x) (f z)) :
    dist x z ∈ upperBounds (GoodRadii f z ε) :=
  fun _ good => le_of_not_gt fun near => fails.not_gt (good.2 x near)

theorem p145_l14 (isometry : Isometry f) (positive : 0 < ε)
    (sphere : ∃ x, dist x z = ε) : IsGreatest (GoodRadii f z ε) ε := by
  obtain ⟨x, radius⟩ := sphere
  refine ⟨⟨positive, fun x near => by rwa [isometry.dist_eq]⟩, ?_⟩
  have bound := radiusUpper (f := f) (ε := ε) (x := x) (z := z)
    (by rw [isometry.dist_eq, radius])
  rwa [radius] at bound
abbrev IsometrySharpRadiusWhenTheSphereIsInhabited := @p145_l14

theorem p145_l14_exact (isometry : Isometry f) (positive : 0 < ε) :
    IsGreatest (GoodRadii f z ε) ε ↔ ∀ r > ε, ∃ x, dist x z ∈ Ico ε r := by
  constructor
  · intro greatest r larger
    by_contra empty
    apply larger.not_ge
    apply greatest.2
    refine ⟨positive.trans larger, fun x near => ?_⟩
    rw [isometry.dist_eq]
    exact lt_of_not_ge fun lower => empty ⟨x, lower, near⟩
  intro noGap
  refine ⟨⟨positive, fun x near => by rwa [isometry.dist_eq]⟩, fun r good => ?_⟩
  by_contra! larger
  obtain ⟨x, lower, near⟩ := noGap r larger
  exact lower.not_gt (by simpa only [isometry.dist_eq] using good.2 x near)
abbrev IsometricExceptionsAreExactlyRightGapsInRealizedDistances := @p145_l14_exact

theorem p145_l15 (isometry : Isometry f)
    (spheres : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ x, dist x z = ε) :
    Tendsto (radiusRatio f z) (𝓝[>] 0) (𝓝 1) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [spheres, self_mem_nhdsWithin] with ε sphere (positive : 0 < ε)
  have greatest := p145_l14 isometry positive sphere
  rw [radiusRatio, if_pos (show BddAbove _ from ⟨ε, greatest.2⟩), greatest.csSup_eq,
    div_self positive.ne']
abbrev IsometricRadiusRatioTendsToOneWithSmallSpheres := @p145_l15

theorem p144_l50_counterexample : ¬ AntitoneOn
    (fun ε => sSup (GoodRadii (id : ℝ → ℝ) 0 ε)) (Ioi 0) := by
  intro reverse
  have identity (ε : ℝ) (positive : 0 < ε) : sSup (GoodRadii (id : ℝ → ℝ) 0 ε) = ε :=
    (p145_l14 isometry_id positive ⟨ε, by simp [Real.dist_eq, abs_of_pos positive]⟩).csSup_eq
  have bad := reverse (show (1 : ℝ) ∈ Ioi 0 from mem_Ioi.mpr zero_lt_one)
    (show (2 : ℝ) ∈ Ioi 0 by norm_num) (by norm_num)
  change sSup (GoodRadii (id : ℝ → ℝ) 0 2) ≤ sSup (GoodRadii (id : ℝ → ℝ) 0 1) at bad
  rw [identity 1 zero_lt_one, identity 2 (by norm_num)] at bad
  norm_num at bad
abbrev IdentityRadiiRefuteReversedMonotonicity := p144_l50_counterexample

def semicircle (x : ℝ) := Real.sqrt (1 - x ^ 2)

theorem p145_l16 :
    Tendsto (radiusRatio (fun x : Icc (-1 : ℝ) 1 => semicircle x)
      ⟨1, by norm_num⟩) (𝓝[>] 0) atTop := by
  let endpoint : Icc (-1 : ℝ) 1 := ⟨1, by norm_num⟩
  let arc := fun x : Icc (-1 : ℝ) 1 => semicircle x
  have continuous : Continuous arc := by unfold arc semicircle; fun_prop
  refine tendsto_atTop_mono' _ ?_ tendsto_inv_nhdsGT_zero
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)]
    with ε (positive : 0 < ε) (small : ε < 1)
  let x : Icc (-1 : ℝ) 1 := ⟨1 - ε ^ 2, by constructor <;> nlinarith⟩
  have distance : dist x endpoint = ε ^ 2 := by
    change dist (1 - ε ^ 2) (1 : ℝ) = _
    rw [Real.dist_eq, sub_right_comm, sub_self, zero_sub, abs_neg, abs_of_nonneg (sq_nonneg _)]
  have fails : ε ≤ dist (arc x) (arc endpoint) := by
    change ε ≤ dist (semicircle (1 - ε ^ 2)) (semicircle 1)
    simp only [semicircle, one_pow, sub_self, Real.sqrt_zero, Real.dist_eq, sub_zero,
      abs_of_nonneg (Real.sqrt_nonneg _)]
    apply Real.le_sqrt_of_sq_le
    nlinarith [mul_nonneg (sq_nonneg ε) (show 0 ≤ 1 - ε ^ 2 by nlinarith)]
  have finite : BddAbove (GoodRadii arc endpoint ε) := ⟨_, radiusUpper fails⟩
  have greatest := question_8_1_3_finite
    (p144_l40.mp (continuous.continuousAt (x := endpoint)) ε positive) finite
  change ε⁻¹ ≤ radiusRatio arc endpoint ε
  rw [radiusRatio, if_pos finite]
  calc
    _ = ε / ε ^ 2 := by field_simp
    _ ≤ _ := div_le_div_of_nonneg_left positive.le greatest.1.1
      ((radiusUpper fails greatest.1).trans_eq distance)
abbrev SemicircleEndpointRadiusRatioEscapes := p145_l16

theorem p145_l19 : Tendsto (fun x => |deriv semicircle x|) (𝓝[<] 1) atTop := by
  have shrinks : Tendsto (fun x => 2 * semicircle x) (𝓝[<] 1) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, ?_⟩
    · have continuous : Continuous (fun x => 2 * semicircle x) := by unfold semicircle; fun_prop
      simpa [semicircle] using (continuous.continuousWithinAt
        (x := (1 : ℝ)) (s := Iio 1)).tendsto
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (lt_mem_nhds zero_lt_one)]
      with x (below : x < 1) (above : 0 < x)
    exact mul_pos (by norm_num) (Real.sqrt_pos.mpr (by nlinarith))
  refine tendsto_atTop_mono' _ ?_ shrinks.inv_tendsto_nhdsGT_zero
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (lt_mem_nhds (show (1 : ℝ) / 2 < 1 by norm_num))] with x (below : x < 1) (above : 1/2 < x)
  have radicand : 0 < 1 - x ^ 2 := by nlinarith
  have slope := (((hasDerivAt_pow 2 x).const_sub 1).sqrt radicand.ne').deriv
  change (2 * Real.sqrt (1 - x ^ 2))⁻¹ ≤ |deriv (fun t : ℝ => Real.sqrt (1 - t ^ 2)) x|
  rw [slope, abs_div, abs_of_pos (mul_pos (by norm_num) (Real.sqrt_pos.mpr radicand)),
    ← one_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  norm_num
  linarith [le_abs_self x]
abbrev SemicircleDerivativeMagnitudeDivergesOnApproachFromBelow := p145_l19

end OSearcoid.MetricSpaces.Chapter08
