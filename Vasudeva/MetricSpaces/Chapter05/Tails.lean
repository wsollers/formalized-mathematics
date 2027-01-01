import Vasudeva.MetricSpaces.Chapter05.Ascoli
import Vasudeva.MetricSpaces.Chapter02.Density
import Vasudeva.MetricSpaces.Chapter01.PowerExercises

noncomputable section
namespace Vasudeva.MetricSpaces.Chapter05
open Set Metric Filter Topology Bornology Chapter01 Chapter02
open scoped ENNReal
variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

theorem p198_l11 (positive : 0 < p.toReal) (x y : PowerSpace ℝ p) :
    dist x y = (∑' i, |x i - y i| ^ p.toReal) ^ (1/p.toReal) := by
  simpa only [Real.norm_eq_abs] using (example_1_2_2_vii positive x y).2
abbrev PowerSequenceDistance := @p198_l11

theorem p198_l22 (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    CompleteSpace (PowerSpace ℝ p) ∧ ¬CompactSpace (PowerSpace ℝ p) := by
  obtain ⟨closed, _, fails⟩ := remark_5_1_6_power p
  exact ⟨inferInstance, fun compact => fails closed.isCompact⟩
abbrev CompleteButNoncompactPowerSpace := p198_l22

theorem p198_l26 (positive : 0 < p.toReal) {M : ℝ} (large : 0 < M) :
    ∃ n : ℕ, M ^ p.toReal < n ∧
      let x : PowerSpace ℝ p := ∑ i ∈ Finset.range n, lp.single p i (1 : ℝ)
      dist x 0 = (n : ℝ) ^ (1/p.toReal) ∧ M < dist x 0 := by
  obtain ⟨n, enough⟩ := exists_nat_gt (M ^ p.toReal)
  refine ⟨n, enough, ?_⟩
  intro x
  have power : ‖x‖ ^ p.toReal = (n : ℝ) := by
    simpa [x] using lp.norm_sum_single (E := fun _ : ℕ => ℝ) positive
      (fun _ => 1) (Finset.range n)
  rw [dist_zero_right]
  constructor
  · rw [← power, ← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel positive.ne',
      Real.rpow_one]
  · exact (Real.rpow_lt_rpow_iff large.le (norm_nonneg _) positive).mp (by rw [power]; exact enough)
abbrev ArbitrarilyLongInitialBlocks := @p198_l26

def tail (n : ℕ) (x : PowerSpace ℝ p) := x - cutoff n x

lemma cutoffValue (n : ℕ) (x : PowerSpace ℝ p) (i : ℕ) :
    cutoff n x i = if i < n then x i else 0 := by
  rw [cutoff, lp.coeFn_sum, Finset.sum_apply]
  split
  · rename_i inside
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_range.mpr inside)]
    · exact lp.single_apply_self _ _ _
    exact fun j _ different => lp.single_apply_ne _ _ _ different.symm
  · rename_i outside
    exact Finset.sum_eq_zero fun j member => lp.single_apply_ne _ _ _
      (ne_of_gt ((Finset.mem_range.mp member).trans_le (le_of_not_gt outside)))

lemma tailValue (n : ℕ) (x : PowerSpace ℝ p) (i : ℕ) :
    tail n x i = if i < n then 0 else x i := by
  simp only [tail, lp.coeFn_sub, Pi.sub_apply, cutoffValue]
  split <;> simp

theorem p198_l41 (positive : 0 < p.toReal) (n : ℕ) (x : PowerSpace ℝ p) :
    ‖tail n x‖ = (∑' i, if i < n then 0 else |x i| ^ p.toReal) ^ (1/p.toReal) := by
  rw [lp.norm_eq_tsum_rpow positive]
  congr 1
  apply tsum_congr
  intro i
  rw [tailValue]
  split <;> simp [Real.norm_eq_abs, Real.zero_rpow positive.ne']
abbrev ShiftedPowerTailFormula := @p198_l41

theorem equation_5_7 (finitePower : p ≠ ∞) {A : Set (PowerSpace ℝ p)} (finite : A.Finite)
    {ε : ℝ} (positive : 0 < ε) :
    ∃ n, ∀ x ∈ A, ‖tail n x‖ < ε/2 := by
  suffices eventuallySmall : ∀ᶠ n in atTop, ∀ x ∈ A, ‖tail n x‖ < ε/2 from eventuallySmall.exists
  apply (eventually_all_finite finite).mpr
  intro x _
  have convergence : Tendsto (fun n => cutoff n x) atTop (𝓝 x) :=
    (lp.hasSum_single finitePower x).tendsto_sum_nat
  filter_upwards [convergence.eventually (ball_mem_nhds x (half_pos positive))] with n near
  simpa [tail, mem_ball, dist_eq_norm, norm_sub_rev] using near
abbrev CommonCutForFiniteFamily := @equation_5_7

theorem equation_5_8 (n : ℕ) (x y : PowerSpace ℝ p) :
    dist (tail n x) (tail n y) ≤ dist x y := by
  rw [dist_eq_norm, dist_eq_norm]
  apply lp.norm_mono (one_pos.trans_le (Fact.out : 1 ≤ p)).ne'
  intro i
  simp only [lp.coeFn_sub, Pi.sub_apply, tailValue]
  split <;> simp
abbrev TailProjectionNonexpansive := @equation_5_8

theorem p200_l08 {Y : Set (PowerSpace ℝ p)} {M : ℝ} (bound : ∀ x ∈ Y, ‖x‖ ≤ M)
    (n : ℕ) : TotallyBounded (cutoff n '' Y) := by
  have compact : IsCompact (Set.pi univ (fun _ : Fin n => Icc (-M) M)) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  have continuous : Continuous (headSum p n) := by
    apply continuous_finsetSum
    exact fun i _ => (lp.isometry_single i.val).continuous.comp (continuous_apply i)
  apply (compact.image continuous).totallyBounded.subset
  rintro _ ⟨x, inside, rfl⟩
  refine ⟨fun i => x i.val, fun i _ => abs_le.mp ?_, ?_⟩
  · rw [← Real.norm_eq_abs]
    exact (lp.norm_apply_le_norm (one_pos.trans_le (Fact.out : 1 ≤ p)).ne' x i.val).trans
      (bound x inside)
  · unfold cutoff headSum
    rw [Fin.sum_univ_eq_sum_range (fun i => lp.single p i (x i))]
abbrev TotallyBoundedZeroPaddedHeads := @p200_l08

theorem p200_l10 {Y : Set (PowerSpace ℝ p)} {M : ℝ} (bound : ∀ x ∈ Y, ‖x‖ ≤ M)
    (n : ℕ) :
    let heads := (fun x : PowerSpace ℝ p => WithLp.toLp p (fun i : Fin n => x i.val)) '' Y
    IsBounded heads ∧ TotallyBounded heads := by
  intro heads
  have box : IsCompact (Set.pi univ (fun _ : Fin n => Icc (-M) M)) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  have compact := box.image (PiLp.homeomorph p (fun _ : Fin n => ℝ)).symm.continuous
  have subset : heads ⊆ (PiLp.homeomorph p (fun _ : Fin n => ℝ)).symm ''
      Set.pi univ (fun _ : Fin n => Icc (-M) M) := by
    rintro _ ⟨x, member, rfl⟩
    refine ⟨fun i => x i.val, fun i _ => abs_le.mp ?_, rfl⟩
    rw [← Real.norm_eq_abs]
    exact (lp.norm_apply_le_norm (one_pos.trans_le (Fact.out : 1 ≤ p)).ne' x i.val).trans
      (bound x member)
  exact ⟨compact.isBounded.subset subset, compact.totallyBounded.subset subset⟩
abbrev BoundedFinitePowerHeads := @p200_l10

theorem theorem_5_5_6 (finitePower : p ≠ ∞) (Y : Set (PowerSpace ℝ p)) :
    TotallyBounded Y ↔ (∃ M > 0, ∀ x ∈ Y, ‖x‖ ≤ M) ∧
      ∀ ε > 0, ∃ n, ∀ x ∈ Y, ‖tail n x‖ < ε := by
  constructor
  · intro bounded
    obtain ⟨M, controls⟩ := bounded.isBounded.exists_norm_le
    refine ⟨⟨max M 1, one_pos.trans_le (le_max_right _ _), fun x inside =>
      (controls x inside).trans (le_max_left _ _)⟩, fun ε positive => ?_⟩
    obtain ⟨A, finite, cover⟩ := Metric.totallyBounded_iff.mp bounded _ (half_pos positive)
    obtain ⟨n, small⟩ := equation_5_7 finitePower finite positive
    refine ⟨n, fun x inside => ?_⟩
    obtain ⟨y, center, near⟩ := mem_iUnion₂.mp (cover inside)
    have estimate := dist_triangle (tail n x) (tail n y) 0
    rw [dist_zero_right, dist_zero_right] at estimate
    linarith [small y center, equation_5_8 n x y, mem_ball.mp near]
  · rintro ⟨⟨M, _, controls⟩, small⟩
    apply Metric.totallyBounded_iff.mpr
    intro ε positive
    obtain ⟨n, short⟩ := small _ (half_pos positive)
    obtain ⟨A, finite, covers⟩ := Metric.totallyBounded_iff.mp (p200_l08 controls n) _
      (half_pos positive)
    refine ⟨A, finite, fun x inside => ?_⟩
    obtain ⟨y, center, near⟩ := mem_iUnion₂.mp (covers (mem_image_of_mem _ inside))
    have distance : dist x (cutoff n x) < ε/2 := by rw [dist_eq_norm]; exact short x inside
    exact mem_iUnion₂.mpr ⟨y, center, mem_ball.mpr (by
      linarith [dist_triangle x (cutoff n x) y, mem_ball.mp near])⟩
abbrev TotalBoundednessByUniformTails := @theorem_5_5_6

theorem p200_l39_counterexample :
    let x := basis 2 1
    ¬ ({cutoff 1 x} : Set (PowerSpace ℝ 2)) ⊆ {x} := by
  intro x subset
  have same : cutoff 1 x = x := subset (mem_singleton _)
  have coordinate := congrArg (fun v : PowerSpace ℝ 2 => v 1) same
  simp [cutoffValue, x, basis] at coordinate
abbrev TruncationCanLeaveSet := p200_l39_counterexample

-- `A ⊆ Y` required because of Errata Vasudeva-044.
theorem p200_l39_corrected (finitePower : p ≠ ∞) {Y : Set (PowerSpace ℝ p)}
    (bounded : ∃ M > 0, ∀ x ∈ Y, ‖x‖ ≤ M) (small : ∀ ε > 0, ∃ n, ∀ x ∈ Y, ‖tail n x‖ < ε)
    {ε : ℝ} (positive : 0 < ε) :
    ∃ A ⊆ Y, A.Finite ∧ Y ⊆ ⋃ y ∈ A, ball y ε :=
  Metric.finite_approx_of_totallyBounded ((theorem_5_5_6 finitePower Y).mpr
    ⟨bounded, small⟩) ε positive
abbrev InternalNetAfterAmbientApproximation := @p200_l39_corrected

theorem p201_l01 {X : Type*} [MetricSpace X] (unit : UnitDiscrete X) (Y : Set X) :
    IsCompact Y ↔ Y.Finite := by
  refine ⟨fun compact => ?_, Set.Finite.isCompact⟩
  obtain ⟨indices, cover⟩ := compact.elim_finite_subcover (fun x : X => {x})
    (fun _ => example_2_1_6_iii unit _) (fun x _ => mem_iUnion.mpr ⟨x, mem_singleton x⟩)
  refine indices.finite_toSet.subset ?_
  intro x member
  obtain ⟨y, selected, same⟩ := mem_iUnion₂.mp (cover member)
  rw [mem_singleton_iff.mp same]
  exact selected
abbrev DiscreteCompactSetsFinite := @p201_l01

theorem p201_l11 {n : ℕ} (Y : Set (EuclideanSpace ℝ (Fin n))) :
    IsCompact Y ↔ IsClosed Y ∧ IsBounded Y := isCompact_iff_isClosed_bounded
abbrev EuclideanCompactSets := @p201_l11

theorem p201_l15 {X Y : Type*} [MetricSpace X] [MetricSpace Y] (e : X ≃ₜ Y) (S : Set X) :
    IsCompact S ↔ IsCompact (e '' S) := e.isCompact_image.symm
abbrev CompactSetsUnderEquivalentMetrics := @p201_l15

theorem p201_l18 (n : ℕ) (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] (S : Set (Fin n → ℝ)) :
    IsCompact ((WithLp.toLp p : (Fin n → ℝ) → Tuple p n) '' S) ↔
      IsClosed ((WithLp.toLp q : (Fin n → ℝ) → Tuple q n) '' S) ∧
      IsBounded ((WithLp.toLp q : (Fin n → ℝ) → Tuple q n) '' S) :=
  (PiLp.homeomorph p (fun _ : Fin n => ℝ)).symm.isCompact_image.trans
    ((PiLp.homeomorph q (fun _ : Fin n => ℝ)).symm.isCompact_image.symm.trans
      isCompact_iff_isClosed_bounded)
abbrev CompactnessAcrossFinitePowerMetrics := p201_l18

def hilbertCube : Set (PowerSpace ℝ 2) := {x | ∀ i, |x i| ≤ stepRadius i}

theorem exercise_5_6_5 : IsCompact hilbertCube := by
  obtain ⟨envelope, coordinates, limit⟩ := exercise_1_6_12
  have compare (x) (inside : x ∈ hilbertCube) (i : ℕ) : ‖x i‖ ≤ ‖envelope i‖ := by
    have value : envelope i = stepRadius i := coordinates i
    rw [value, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (radiusPositive i)]
    exact inside i
  have closed : IsClosed hilbertCube := by
    rw [show hilbertCube = ⋂ i, {x : PowerSpace ℝ 2 | |x i| ≤ stepRadius i} by
      ext x; simp [hilbertCube]]
    exact isClosed_iInter fun i => isClosed_le
      (lp.lipschitzWith_one_eval (E := fun _ : ℕ => ℝ) 2 i).continuous.abs continuous_const
  apply TotallyBounded.isCompact_of_isClosed _ closed
  apply (theorem_5_5_6 (by norm_num : (2 : ℝ≥0∞) ≠ ∞) _).mpr
  refine ⟨⟨‖envelope‖ + 1, by positivity, fun x inside =>
    (lp.norm_mono (by norm_num : (2 : ℝ≥0∞) ≠ 0) (compare x inside)).trans
      (le_add_of_nonneg_right zero_le_one)⟩, fun ε positive => ?_⟩
  obtain ⟨n, near⟩ := (limit.eventually (ball_mem_nhds envelope positive)).exists
  have short : ‖tail (n+1) envelope‖ < ε := by
    rw [tail, ← dist_eq_norm, dist_comm]; exact near
  refine ⟨n+1, fun x inside => lt_of_le_of_lt (lp.norm_mono (by norm_num) ?_) short⟩
  intro i
  rw [tailValue, tailValue]
  split
  · exact le_rfl
  exact compare x inside i
abbrev HilbertCubeCompact := exercise_5_6_5

theorem p202_l38 (u : ℕ → PowerSpace ℝ 2) (inside : ∀ n, u n ∈ hilbertCube) :
    ∃ x ∈ hilbertCube, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ i, Tendsto (fun n => u (φ n) i) atTop (𝓝 (x i)) := by
  obtain ⟨x, member, φ, increasing, limit⟩ := exercise_5_6_5.tendsto_subseq inside
  exact ⟨x, member, φ, increasing, fun i => example_1_3_3_vii limit i⟩
abbrev HilbertCubeCoordinateSubsequence := p202_l38

end Vasudeva.MetricSpaces.Chapter05
