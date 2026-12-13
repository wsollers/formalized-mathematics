import Bruckner.ElementaryRealAnalysis.Chapter13.Homeomorphisms
import Bruckner.ElementaryRealAnalysis.Chapter13.MetricExercises
import Bruckner.ElementaryRealAnalysis.Chapter11.LimitsCoordinates
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! §13.6.2. Compare metrics on one carrier without replacing its ambient
instances. The diagram is expressed by inequalities in the two coordinates. -/

noncomputable section
namespace Bruckner.ElementaryRealAnalysis.Chapter13

open Chapter11 Filter Set
open scoped Topology ENNReal

variable {X Y : Type*}

abbrev topologyOf13 (m : MetricSpace X) := m.toUniformSpace.toTopologicalSpace

abbrev distanceOf13 (m : MetricSpace X) := @dist X m.toDist

abbrev ballOf13 (m : MetricSpace X) (x : X) (r : ℝ) : Set X :=
  {z | distanceOf13 m z x < r}

theorem openCriterion13 (m : MetricSpace X) (A : Set X) :
    IsOpen[topologyOf13 m] A ↔ ∀ x ∈ A, ∃ r > 0, ballOf13 m x r ⊆ A := by
  letI := m
  exact Metric.isOpen_iff

theorem metricId13 {m n : MetricSpace X} (he : topologyOf13 m = topologyOf13 n) :
    @IsHomeomorph X X (topologyOf13 m) (topologyOf13 n) id := by
  rw [he]
  letI := n
  exact IsHomeomorph.id

theorem p856_l19 (m n : MetricSpace X) :
    (∀ A : Set X, IsOpen[topologyOf13 m] A ↔ IsOpen[topologyOf13 n] A) ↔
      @IsHomeomorph X X (topologyOf13 m) (topologyOf13 n) id := by
  constructor
  · exact fun ho => metricId13 (TopologicalSpace.ext_iff.mpr ho)
  · intro h A
    constructor
    · intro hA
      have ho := @IsHomeomorph.isOpenMap X X (topologyOf13 m) (topologyOf13 n) id h A hA
      rwa [image_id] at ho
    · exact fun hA => @Continuous.isOpen_preimage X X (topologyOf13 m) (topologyOf13 n) id (@IsHomeomorph.continuous X X (topologyOf13 m) (topologyOf13 n) id h) A hA

abbrev SameOpensIffIdentityIsHomeomorphism := @p856_l19

theorem p857_l29 [MetricSpace Y] {m n : MetricSpace X}
    (ho : ∀ A : Set X, IsOpen[topologyOf13 m] A ↔ IsOpen[topologyOf13 n] A)
    (A : Set X) (u : ℕ → X) (x : X) (f : X → Y) :
    (@IsClosed X (topologyOf13 m) A ↔ @IsClosed X (topologyOf13 n) A) ∧
    (Tendsto u atTop (@nhds X (topologyOf13 m) x) ↔
      Tendsto u atTop (@nhds X (topologyOf13 n) x)) ∧
    (@Continuous X Y (topologyOf13 m) inferInstance f ↔
      @Continuous X Y (topologyOf13 n) inferInstance f) := by
  have he : topologyOf13 m = topologyOf13 n := TopologicalSpace.ext_iff.mpr ho
  rw [he]
  exact ⟨Iff.rfl, Iff.rfl, Iff.rfl⟩

abbrev EqualOpensPreserveClosedSetsSequencesAndContinuousMaps := @p857_l29

abbrev sumMetric13 := metricOfLaws exercise_13_2_6_one.2
abbrev euclideanMetric13 : MetricSpace (Rn 2) := inferInstance
abbrev maxMetric13 := metricOfLaws exercise_13_2_6_max.2

def threePlaneMetrics13 (m : MetricSpace (Rn 2)) : Prop :=
  m = sumMetric13 ∨ m = euclideanMetric13 ∨ m = maxMetric13

theorem example_13_33 (x y : Rn 2) :
    distanceOf13 sumMetric13 x y = |x 0 - y 0| + |x 1 - y 1| ∧
    distanceOf13 euclideanMetric13 x y = √((x 0 - y 0)^2 + (x 1 - y 1)^2) ∧
    distanceOf13 maxMetric13 x y = max |x 0 - y 0| |x 1 - y 1| ∧
    PlaneSumDistance ≠ PlaneMaximumDistance ∧ PlaneSumDistance ≠ dist ∧
    PlaneMaximumDistance ≠ dist := by
  refine ⟨exercise_13_2_6_one.1 x y, ?_, exercise_13_2_6_max.1 x y, exercise_13_2_6⟩
  exact (dist_eq_norm x y).trans (p693_l29 (x - y)).1

abbrev ThreeDistinctCoordinateMetricsOnThePlane := example_13_33

abbrev p857_l06 := figure_11_4

abbrev StrictNestingOfThreeUnitBalls := p857_l06

abbrev p857_l07 := figure_11_4_contacts

abbrev CommonContactsOfThreeUnitBalls := p857_l07

private theorem diamond13 (a b r : ℝ) :
    |a| + |b| < r ↔ |a + b| < r ∧ |a - b| < r := by
  constructor
  · intro h
    refine ⟨(abs_add_le a b).trans_lt h, ?_⟩
    rw [sub_eq_add_neg]
    exact (abs_add_le a (-b)).trans_lt (by rwa [abs_neg])
  · rw [abs_lt, abs_lt]
    rintro ⟨⟨h₁, h₂⟩, h₃, h₄⟩
    rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb
    · rwa [abs_of_nonneg ha, abs_of_nonneg hb]
    · rw [abs_of_nonneg ha, abs_of_nonpos hb]; linarith
    · rw [abs_of_nonpos ha, abs_of_nonneg hb]; linarith
    · rw [abs_of_nonpos ha, abs_of_nonpos hb]; linarith

theorem p857_l08 (x z : Rn 2) {r : ℝ} (hr : 0 < r) :
    (z ∈ ballOf13 maxMetric13 x r ↔
      z 0 ∈ Ioo (x 0 - r) (x 0 + r) ∧ z 1 ∈ Ioo (x 1 - r) (x 1 + r)) ∧
    (∀ i, (x i + r) - (x i - r) = 2 * r) ∧
    (z ∈ ballOf13 euclideanMetric13 x r ↔ (z 0 - x 0)^2 + (z 1 - x 1)^2 < r^2) ∧
    (z ∈ ballOf13 sumMetric13 x r ↔
      |(z 0 - x 0) + (z 1 - x 1)| < r ∧ |(z 0 - x 0) - (z 1 - x 1)| < r) ∧
    dist (!₂[x 0 + r, x 1] : Rn 2) !₂[x 0, x 1 + r] = r * √2 := by
  obtain ⟨hd, hs, hw⟩ := p694_l05 x z hr
  refine ⟨hs, hw, hd, ?_, ?_⟩
  · change PlaneSumDistance z x < r ↔ _
    rw [exercise_13_2_6_one.1]
    exact diamond13 _ _ _
  · rw [dist_eq_norm, (p693_l29 _).1]
    change √(((x 0 + r) - x 0)^2 + (x 1 - (x 1 + r))^2) = r * √2
    rw [show ((x 0 + r) - x 0)^2 + (x 1 - (x 1 + r))^2 = r^2 * 2 by ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hr.le]

abbrev TranslatedSquareDiskAndDiamondWithSideLengths := @p857_l08

theorem exercise_13_6_24_5 (x : Rn 2) {r : ℝ} (hr : 0 < r) :
    ballOf13 sumMetric13 x r ⊆ ballOf13 euclideanMetric13 x r ∧
    ballOf13 euclideanMetric13 x r ⊆ ballOf13 maxMetric13 x r :=
  ⟨(p694_l12 x hr).1, (p694_l12 x hr).2.1⟩

abbrev ConcentricBallInclusionsFive := @exercise_13_6_24_5

theorem exercise_13_6_24_6 (x : Rn 2) {r : ℝ} (hr : 0 < r) :
    ∃ s > 0, ballOf13 maxMetric13 x s ⊆ ballOf13 sumMetric13 x r := by
  refine ⟨r / 2, half_pos hr, fun z hz => ?_⟩
  change PlaneMaximumDistance z x < r / 2 at hz
  rw [exercise_13_2_6_max.1, max_lt_iff] at hz
  change PlaneSumDistance z x < r
  rw [exercise_13_2_6_one.1]
  linarith [hz.1, hz.2]

abbrev SmallerMaximumBallFitsInDiamondSix := @exercise_13_6_24_6

theorem p857_l25 {m n : MetricSpace (Rn 2)} (hm : threePlaneMetrics13 m)
    (hn : threePlaneMetrics13 n) (x : Rn 2) {r : ℝ} (hr : 0 < r) :
    ∃ s > 0, ballOf13 n x s ⊆ ballOf13 m x r := by
  obtain ⟨s, hs, h⟩ := exercise_13_6_24_6 x hr
  obtain ⟨h₁, h₂⟩ := exercise_13_6_24_5 x hr
  obtain ⟨k₁, k₂⟩ := exercise_13_6_24_5 x hs
  have hu : ballOf13 n x s ⊆ ballOf13 maxMetric13 x s := by
    rcases hn with rfl | rfl | rfl
    · exact k₁.trans k₂
    · exact k₂
    · exact Subset.rfl
  refine ⟨s, hs, (hu.trans h).trans ?_⟩
  rcases hm with rfl | rfl | rfl
  · exact Subset.rfl
  · exact h₁
  · exact h₁.trans h₂

abbrev ThreePlanarBallBasesRefineOneAnother := @p857_l25

theorem p857_l26 {m n : MetricSpace (Rn 2)} (hm : threePlaneMetrics13 m)
    (hn : threePlaneMetrics13 n) (A : Set (Rn 2)) :
    IsOpen[topologyOf13 m] A ↔ IsOpen[topologyOf13 n] A := by
  have step {d e : MetricSpace (Rn 2)} (hd : threePlaneMetrics13 d)
      (he : threePlaneMetrics13 e) (ha : IsOpen[topologyOf13 d] A) :
      IsOpen[topologyOf13 e] A := by
    refine (openCriterion13 e A).mpr fun x hx => ?_
    obtain ⟨r, hr, hb⟩ := (openCriterion13 d A).mp ha x hx
    obtain ⟨s, hs, h⟩ := p857_l25 hd he x hr
    exact ⟨s, hs, h.trans hb⟩
  exact ⟨step hm hn, step hn hm⟩

abbrev SameOpenSetsForThreePlanarMetrics := @p857_l26

theorem p857_l31 [MetricSpace Y] {m n : MetricSpace (Rn 2)} (hm : threePlaneMetrics13 m)
    (hn : threePlaneMetrics13 n) (u : ℕ → Rn 2) (x : Rn 2) (f : Rn 2 → Y) :
    (Tendsto u atTop (@nhds _ (topologyOf13 m) x) ↔
      Tendsto u atTop (@nhds _ (topologyOf13 n) x)) ∧
    (@Continuous _ Y (topologyOf13 m) inferInstance f ↔
      @Continuous _ Y (topologyOf13 n) inferInstance f) :=
  (p857_l29 (m := m) (n := n) (p857_l26 hm hn) univ u x f).2

abbrev SamePlanarSequenceLimitsAndContinuousMaps := @p857_l31

theorem example_13_37 {m n : MetricSpace (Rn 2)} (hm : threePlaneMetrics13 m)
    (hn : threePlaneMetrics13 n) :
    @IsHomeomorph (Rn 2) (Rn 2) (topologyOf13 m) (topologyOf13 n) id ∧
    topologyOf13 m = topologyOf13 n :=
  ⟨(p856_l19 m n).mp (p857_l26 hm hn), TopologicalSpace.ext_iff.mpr (p857_l26 hm hn)⟩

abbrev ThreePlanarMetricsHomeomorphicByIdentity := @example_13_37

theorem p857_l35 {m n : MetricSpace (Rn 2)} (hm : threePlaneMetrics13 m)
    (hn : threePlaneMetrics13 n) (P : (T : Type) → [MetricSpace T] → Prop)
    (hP : TopologicalProperty P) : @P (Rn 2) m ↔ @P (Rn 2) n :=
  @hP (Rn 2) (Rn 2) m n (@IsHomeomorph.homeomorph _ _ (topologyOf13 m) (topologyOf13 n) id (example_13_37 hm hn).1)

abbrev ThreePlaneMetricsAgreeOnTopologicalProperties := @p857_l35

def exercise_13_6_34 (p : ℝ) (x y : Rn 2) : ℝ :=
  (|x 0 - y 0| ^ p + |x 1 - y 1| ^ p) ^ (1 / p)

abbrev PlanePowerDistance := exercise_13_6_34

private def powerCoordinates13 (p : ℝ) :
    Rn 2 ≃ₜ PiLp (ENNReal.ofReal p) (fun _ : Fin 2 => ℝ) :=
  (PiLp.homeomorph 2 (fun _ : Fin 2 => ℝ)).trans
    (PiLp.homeomorph (ENNReal.ofReal p) (fun _ : Fin 2 => ℝ)).symm

def planePowerMetric13 {p : ℝ} (hp : 1 ≤ p) : MetricSpace (Rn 2) :=
  letI : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp⟩
  (powerCoordinates13 p).isEmbedding.comapMetricSpace (powerCoordinates13 p)

theorem p862_l14 {p : ℝ} (hp : 1 ≤ p) (x y : Rn 2) :
    distanceOf13 (planePowerMetric13 hp) x y = PlanePowerDistance p x y := by
  have hp' : 0 < p := zero_lt_one.trans_le hp
  have ht := ENNReal.toReal_ofReal hp'.le
  change dist (powerCoordinates13 p x) (powerCoordinates13 p y) = _
  rw [PiLp.dist_eq_sum (show 0 < (ENNReal.ofReal p).toReal by rwa [ht]),
    ht, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq] <;> rfl

abbrev PowerDistanceRealizedByMetric := @p862_l14

theorem exercise_13_6_34_c {p q : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q) :
    @IsHomeomorph (Rn 2) (Rn 2) (topologyOf13 (planePowerMetric13 hp))
      (topologyOf13 (planePowerMetric13 hq)) id :=
  metricId13 (m := planePowerMetric13 hp) (n := planePowerMetric13 hq) rfl

abbrev AllPowerMetricsHomeomorphicByIdentity := @exercise_13_6_34_c

private theorem powerBounds13 {p : ℝ} (hp : 0 < p) (x y : Rn 2) :
    PlaneMaximumDistance x y ≤ PlanePowerDistance p x y ∧
    PlanePowerDistance p x y ≤ (2 : ℝ) ^ p⁻¹ * PlaneMaximumDistance x y := by
  unfold PlanePowerDistance exercise_13_6_34
  rw [exercise_13_2_6_max.1, one_div]
  set a := |x 0 - y 0|
  set b := |x 1 - y 1|
  have ha : 0 ≤ a := abs_nonneg _
  have hb : 0 ≤ b := abs_nonneg _
  have hm : 0 ≤ max a b := ha.trans (le_max_left _ _)
  have h₁ := Real.rpow_nonneg ha p
  have h₂ := Real.rpow_nonneg hb p
  constructor
  · rw [Real.le_rpow_inv_iff_of_pos hm (add_nonneg h₁ h₂) hp]
    rcases le_total a b with h | h
    · rw [max_eq_right h]
      exact le_add_of_nonneg_left h₁
    · rw [max_eq_left h]
      exact le_add_of_nonneg_right h₂
  · calc
      _ ≤ (2 * max a b ^ p) ^ p⁻¹ := by
        apply Real.rpow_le_rpow (add_nonneg h₁ h₂) _ (inv_nonneg.mpr hp.le)
        rw [two_mul]
        exact add_le_add (Real.rpow_le_rpow ha (le_max_left _ _) hp.le)
          (Real.rpow_le_rpow hb (le_max_right _ _) hp.le)
      _ = _ := by
        rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (Real.rpow_nonneg hm _),
          Real.rpow_rpow_inv hm hp.ne']

theorem exercise_13_6_34_b (x y : Rn 2) :
    Tendsto (fun p : ℝ => PlanePowerDistance p x y) atTop (𝓝 (PlaneMaximumDistance x y)) := by
  have ht : Tendsto (fun p : ℝ => (2 : ℝ) ^ p⁻¹) atTop (𝓝 1) := by
    simpa only [Real.rpow_zero] using
      (tendsto_const_nhds (x := (2 : ℝ))).rpow (tendsto_inv_atTop_zero (𝕜 := ℝ))
        (Or.inl (by norm_num))
  have hu : Tendsto (fun p : ℝ => (2 : ℝ) ^ p⁻¹ * PlaneMaximumDistance x y)
      atTop (𝓝 (PlaneMaximumDistance x y)) := by
    simpa only [one_mul] using ht.mul_const (PlaneMaximumDistance x y)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    ((eventually_gt_atTop (0 : ℝ)).mono fun _ hp => (powerBounds13 hp x y).1)
    ((eventually_gt_atTop (0 : ℝ)).mono fun _ hp => (powerBounds13 hp x y).2)

abbrev PowerDistancesTendToMaximumDistance := exercise_13_6_34_b

/-- Exact outlines for every exponent (including 1, 2, 4, 8): the boundary
is the equality in the displayed sublevel test. The final assertion gives
eventual membership even for points on the limiting square's boundary. -/
theorem exercise_13_6_34_a (z : Rn 2) :
    (∀ p : ℝ, 0 < p → (PlanePowerDistance p z 0 < 1 ↔ |z 0|^p + |z 1|^p < 1)) ∧
    (∀ᶠ p : ℝ in atTop, PlanePowerDistance p z 0 < 1 ↔ maxNorm z < 1) := by
  constructor
  · intro p hp
    change (|z 0 - 0| ^ p + |z 1 - 0| ^ p) ^ (1 / p) < 1 ↔ _
    rw [sub_zero, sub_zero, one_div,
      Real.rpow_inv_lt_iff_of_pos (by positivity) zero_le_one hp, Real.one_rpow]
  · have hm : PlaneMaximumDistance z 0 = maxNorm z := by
      change maxNorm (z - 0) = _
      rw [sub_zero]
    rw [← hm]
    by_cases hz : PlaneMaximumDistance z 0 < 1
    · exact ((exercise_13_6_34_b z 0).eventually (gt_mem_nhds hz)).mono
        fun _ h => iff_of_true h hz
    · exact (eventually_gt_atTop (0 : ℝ)).mono fun _ hp =>
        iff_of_false (fun h => hz ((powerBounds13 hp z 0).1.trans_lt h)) hz

abbrev PowerUnitBallProfilesAndSquareLimit := exercise_13_6_34_a

theorem exercise_13_6_34_a_sketch (z : Rn 2) {p : ℝ} (hp : 0 < p) :
    PlanePowerDistance p z 0 < 1 ↔
      |z 0| < 1 ∧ |z 1| < (1 - |z 0| ^ p) ^ (1 / p) := by
  rw [(exercise_13_6_34_a z).1 p hp, one_div]
  have hx := Real.rpow_nonneg (abs_nonneg (z 0)) p
  have hy := Real.rpow_nonneg (abs_nonneg (z 1)) p
  have hb : |z 0| ^ p < 1 ↔ |z 0| < 1 := by
    simpa only [Real.one_rpow] using
      Real.rpow_lt_rpow_iff (abs_nonneg (z 0)) zero_le_one hp
  constructor
  · intro h
    have h₀ : |z 0| ^ p < 1 := by linarith
    exact ⟨hb.mp h₀, (Real.lt_rpow_inv_iff_of_pos (abs_nonneg _) (sub_nonneg.mpr h₀.le)
      hp).mpr (by linarith)⟩
  · rintro ⟨h₀, h⟩
    rw [Real.lt_rpow_inv_iff_of_pos (abs_nonneg _) (sub_nonneg.mpr (hb.mpr h₀).le) hp] at h
    linarith

abbrev VerticalSlicesOfAllPowerUnitBalls := @exercise_13_6_34_a_sketch

end Bruckner.ElementaryRealAnalysis.Chapter13
