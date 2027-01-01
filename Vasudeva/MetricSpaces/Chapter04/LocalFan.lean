import Vasudeva.MetricSpaces.Chapter04.Fan
import Mathlib.Analysis.Complex.Basic

noncomputable section
namespace Vasudeva.MetricSpaces.Chapter04
open Set Filter Topology Chapter02

def closedBaseFan := fan (Icc (1/2 : ℝ) 1)

private lemma baseFits : Icc (1/2 : ℝ) 1 ⊆ Ioc (0 : ℝ) 1 :=
  fun _ member => ⟨lt_of_lt_of_le (by norm_num) member.1, member.2⟩

def axisCenter : closedBaseFan := ⟨(3/4,0), .inr ⟨by norm_num, by norm_num⟩⟩

-- Pull back Euclidean balls, rather than using the product's maximum distance.
def planePoint (p : closedBaseFan) := Complex.equivRealProdCLM.symm p.val
def fanBall (r : ℝ) := planePoint ⁻¹' Metric.ball (planePoint axisCenter) r

def visitors (n : ℕ) : closedBaseFan :=
  ⟨(3/4, 3/4 * stepRadius n), .inl (mem_iUnion.mpr ⟨n, ⟨by norm_num, rfl⟩⟩)⟩

private lemma visitorsApproach : Tendsto visitors atTop (𝓝 axisCenter) :=
  tendsto_subtype_rng.mpr (alongSpokes (3/4))

private lemma closedOtherSlopes (n : ℕ) :
    IsClosed (reciprocalSet \ {stepRadius n}) := by
  let avoid := fun i => if stepRadius i = stepRadius n then (0 : ℝ) else stepRadius i
  have tends : Tendsto avoid atTop (𝓝 0) := by
    apply radiusLimit.congr'
    filter_upwards [radiusLimit.eventually (Iio_mem_nhds (radiusPositive n))] with i smaller
    exact (if_neg (ne_of_lt (show stepRadius i < stepRadius n from smaller))).symm
  have equality : reciprocalSet \ {stepRadius n} = insert 0 (range avoid) := by
    ext r
    constructor
    · rintro ⟨atZero | ⟨i, rfl⟩, different⟩
      · exact .inl atZero
      exact .inr ⟨i, if_neg (show stepRadius i ≠ stepRadius n from different)⟩
    · rintro (rfl | ⟨i, rfl⟩)
      · exact ⟨.inl rfl, (radiusPositive n).ne⟩
      unfold avoid
      split_ifs with equal
      · exact ⟨.inl rfl, (radiusPositive n).ne⟩
      exact ⟨.inr ⟨i, rfl⟩, equal⟩
  rw [equality]
  exact tends.isCompact_insert_range.isClosed

def rayTrace (U : Set closedBaseFan) (n : ℕ) : Set U :=
  {p | p.val.val ∈ arm (stepRadius n) (Icc 0 1)}

-- Relative neighborhoods avoiding the vertex see isolated nonzero slopes.
-- `positive` (the vertex is avoided) added because of Errata Vasudeva-037.
theorem p171_l03_corrected (U : Set closedBaseFan) (near : U ∈ 𝓝 axisCenter)
    (positive : ∀ p ∈ U, 0 < p.val.1) :
    ∃ n, (rayTrace U n).Nonempty ∧ rayTrace U n ≠ univ ∧ IsClopen (rayTrace U n) := by
  obtain ⟨n, hits⟩ := (visitorsApproach.eventually near).exists
  let slope := fun p : U => gradient p.val.val
  have broken (p : U) : p.val.val ∈ brokenFan (Icc (1/2 : ℝ) 1) := by
    refine ⟨p.val.property, fun eq => (positive _ p.property).ne' ?_⟩
    exact congrArg Prod.fst (mem_singleton_iff.mp eq)
  have allowed (p : U) : slope p ∈ reciprocalSet := (brokenSlope baseFits (broken p)).2
  have continuous : Continuous slope := by
    have points : Continuous (fun p : U => p.val.val) :=
      continuous_subtype_val.comp continuous_subtype_val
    exact points.snd.div points.fst (fun p => (positive _ p.property).ne')
  have trace : rayTrace U n = {p | slope p = stepRadius n} := by
    ext p
    constructor
    · intro onRay
      exact armGradient onRay (positive _ p.property)
    · intro equal
      have domain : p.val.val.1 ∈ Icc (0 : ℝ) 1 := by
        rcases (brokenDescription baseFits).mp (broken p) with flat | ⟨i, incline⟩
        · exact Ioc_subset_Icc_self (baseFits flat.1)
        exact Ioc_subset_Icc_self incline.1
      refine ⟨domain, ?_⟩
      change gradient p.val.val = stepRadius n at equal
      rw [← equal, gradient]
      have nonzero := (positive _ p.property).ne'
      field_simp <;> ring
  refine ⟨n, ⟨⟨visitors n, hits⟩, ⟨by norm_num [visitors], rfl⟩⟩, ?_, ?_⟩
  · rw [trace]
    let center : U := ⟨axisCenter, mem_of_mem_nhds near⟩
    intro full
    have impossible : slope center = stepRadius n :=
      show center ∈ {p | slope p = stepRadius n} by rw [full]; trivial
    exact (radiusPositive n).ne (by simpa [slope, center, axisCenter, gradient] using impossible)
  rw [trace]
  refine ⟨isClosed_eq continuous continuous_const, ?_⟩
  have other : {p | slope p = stepRadius n}ᶜ =
      slope ⁻¹' (reciprocalSet \ {stepRadius n}) := by
    ext p
    exact ⟨fun ne => ⟨allowed p, ne⟩, fun pair => pair.2⟩
  rw [← isClosed_compl_iff, other]
  exact (closedOtherSlopes n).preimage continuous
abbrev SmallFanNeighborhoodClopenRay := p171_l03_corrected

theorem p171_l04 {r : ℝ} (positive : 0 < r) (small : r ≤ 3/4) :
    let U := fanBall r
    ∃ n, (rayTrace U n).Nonempty ∧ rayTrace U n ≠ univ ∧ IsClopen (rayTrace U n) := by
  have continuous : Continuous planePoint :=
    Complex.equivRealProdCLM.symm.continuous.comp continuous_subtype_val
  apply p171_l03_corrected _ (continuous.continuousAt.preimage_mem_nhds
    (Metric.ball_mem_nhds (planePoint axisCenter) positive))
  intro p near
  change dist (planePoint p) (planePoint axisCenter) < r at near
  rw [dist_eq_norm] at near
  have lower : -r < p.val.1 - 3/4 :=
    (abs_lt.mp ((Complex.abs_re_le_norm _).trans_lt near)).1
  linarith
abbrev SmallFanBallClopenRay := @p171_l04

theorem p171_l02 : ∃ U : Set closedBaseFan, IsOpen U ∧ axisCenter ∈ U ∧
    ∀ V ∈ 𝓝 axisCenter, V ⊆ U → ¬IsConnected V := by
  let U : Set closedBaseFan := {p | 0 < p.val.1}
  refine ⟨U, isOpen_lt continuous_const continuous_subtype_val.fst,
    by norm_num [U, axisCenter], fun V near subset together => ?_⟩
  obtain ⟨n, hits, proper, clopen⟩ := p171_l03_corrected V near (fun _ member => subset member)
  letI : ConnectedSpace V := isConnected_iff_connectedSpace.mp together
  exact proper (clopen.eq_univ hits)
abbrev NoConnectedRefinementAtAxis := p171_l02

theorem example_4_2_2_iii : IsConnected closedBaseFan ∧ ¬LocallyConnectedSpace closedBaseFan := by
  refine ⟨connectedFan baseFits, fun localBasis => ?_⟩
  obtain ⟨U, opened, inside, obstruction⟩ := p171_l02
  obtain ⟨V, subset, openV, contains, together⟩ :=
    locallyConnectedSpace_iff_subsets_isOpen_isConnected.mp localBasis axisCenter U
      (opened.mem_nhds inside)
  exact obstruction V (openV.mem_nhds contains) subset together
abbrev ConnectedNotLocallyConnectedFan := example_4_2_2_iii

theorem p171_l03_counterexample :
    ∃ r : ℝ, 0 < r ∧ ∀ n, ¬IsClopen (rayTrace (fanBall r) n) := by
  have full : fanBall 2 = univ := by
    apply eq_univ_of_forall
    rintro ⟨⟨x,y⟩, member⟩
    let p : closedBaseFan := ⟨(x,y), member⟩
    have bounds : x ∈ Icc (0 : ℝ) 1 ∧ y ∈ Icc (0 : ℝ) 1 := by
      rcases member with spoke | flat
      · obtain ⟨n, onRay⟩ := mem_iUnion.mp spoke
        have small : stepRadius n ≤ 1 := by
          unfold stepRadius
          exact (div_le_iff₀ (by positivity : (0 : ℝ) < n+1)).mpr (by simp)
        refine ⟨onRay.1, ?_⟩
        have height : y = x * stepRadius n := onRay.2
        rw [height]
        refine ⟨mul_nonneg onRay.1.1 (radiusPositive n).le, ?_⟩
        calc
          x * stepRadius n ≤ x * 1 := mul_le_mul_of_nonneg_left small onRay.1.1
          _ ≤ 1 := by rw [mul_one]; exact onRay.1.2
      · have height : y = x * 0 := flat.2
        exact ⟨Ioc_subset_Icc_self (baseFits flat.1), by rw [height]; simp⟩
    change dist (planePoint p) (planePoint axisCenter) < 2
    rw [dist_eq_norm]
    apply lt_of_le_of_lt (Complex.norm_le_abs_re_add_abs_im _)
    change |x - 3/4| + |y - 0| < 2
    rcases bounds with ⟨⟨lower, upper⟩, ⟨bottom, top⟩⟩
    have horizontal : |x - 3/4| ≤ 3/4 := abs_le.mpr ⟨by linarith, by linarith⟩
    rw [sub_zero, abs_of_nonneg bottom]
    linarith
  refine ⟨2, by norm_num, ?_⟩
  rw [full]
  letI : ConnectedSpace closedBaseFan := isConnected_iff_connectedSpace.mp example_4_2_2_iii.1
  letI : ConnectedSpace (univ : Set closedBaseFan) := isConnected_iff_connectedSpace.mp isConnected_univ
  intro n clopen
  have hits : (rayTrace univ n).Nonempty :=
    ⟨⟨visitors n, trivial⟩, ⟨by norm_num [visitors], rfl⟩⟩
  have center : (⟨axisCenter, trivial⟩ : (univ : Set closedBaseFan)) ∈ rayTrace univ n := by
    rw [clopen.eq_univ hits]; trivial
  have impossible : (0 : ℝ) = 3/4 * stepRadius n := center.2
  exact (mul_pos (by norm_num : (0 : ℝ) < 3/4) (radiusPositive n)).ne impossible
abbrev LargeFanBallHasNoClopenRay := p171_l03_counterexample

end Vasudeva.MetricSpaces.Chapter04
