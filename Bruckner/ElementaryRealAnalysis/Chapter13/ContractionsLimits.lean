import Bruckner.ElementaryRealAnalysis.Chapter13.Contractions
import Bruckner.ElementaryRealAnalysis.Chapter13.SequenceSpaces

/-! §13.9, perturbations and limits. In a sequence of maps or coordinates,
Lean index `n` denotes the book's position `n + 1`. -/

noncomputable section
namespace Bruckner.ElementaryRealAnalysis.Chapter13

open Filter Function
open scoped NNReal ENNReal Topology

variable {X : Type*} [MetricSpace X] {K L : ℝ≥0} {A B : X → X}
  {F : ℕ → X → X} {u : ℕ → X} {a b : X} {ε : ℝ}

/-- Note 349 only needs the indicated alternative at the two fixed points. -/
theorem note_349 {α : ℝ} (hα : α < 1)
    (h : ∀ x y, dist (A x) (A y) ≤ α * dist x y ∨ dist (B x) (B y) ≤ α * dist x y)
    (ha : IsFixedPt A a) (hb : IsFixedPt B b) (he : ∀ x, dist (A x) (B x) < ε) :
    dist a (B a) < ε ∧ dist a b < ε / (1 - α) := by
  have ha' := he a
  have hb' := he b
  rw [ha.eq] at ha'
  rw [hb.eq] at hb'
  refine ⟨ha', (lt_div_iff₀ (sub_pos.mpr hα)).mpr ?_⟩
  rcases h a b with h | h
  · rw [ha.eq] at h
    linarith [dist_triangle a (A b) b]
  · rw [hb.eq] at h
    linarith [dist_triangle a (B a) b]

abbrev EitherContractionEstimateBoundsDisplacement := @note_349

theorem exercise_13_9_9 (hA : ContractingWith K A) (hB : ContractingWith L B)
    (ha : IsFixedPt A a) (hb : IsFixedPt B b) (he : ∀ x, dist (A x) (B x) < ε) :
    dist a b < ε / (1 - K) ∧ dist a b < ε / (1 - L) :=
  ⟨(note_349 (NNReal.coe_lt_one.mpr hA.1) (fun x y => .inl (hA.dist_le_mul x y)) ha hb he).2,
   (note_349 (NNReal.coe_lt_one.mpr hB.1) (fun x y => .inr (hB.dist_le_mul x y)) ha hb he).2⟩

abbrev PerturbationBoundsUsingBothFactors := @exercise_13_9_9

theorem equation_13_11 (hK : K < 1) :
    (∀ n, ContractingWith K (F n)) ↔
    ∀ n x y, dist (F n x) (F n y) ≤ (K : ℝ) * dist x y :=
  ⟨fun h n => (h n).dist_le_mul, fun h n => ⟨hK, LipschitzWith.of_dist_le_mul (h n)⟩⟩

abbrev OneFactorForTheEntireFamily := @equation_13_11

section Pointwise
variable [Nonempty X] [CompleteSpace X]

theorem exercise_13_9_11 (hF : ∀ n, ContractingWith K (F n))
    (ht : ∀ x, Tendsto (fun n => F n x) atTop (𝓝 (A x))) :
    ∃ hA : ContractingWith K A,
      Tendsto (fun n => (hF n).fixedPoint (F n)) atTop (𝓝 (hA.fixedPoint A)) := by
  have hA : ContractingWith K A := by
    refine ⟨(hF 0).1, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    exact le_of_tendsto' ((ht x).dist (ht y)) fun n => (hF n).dist_le_mul x y
  let z := hA.fixedPoint A
  have hz : A z = z := hA.fixedPoint_isFixedPt
  have hr : Tendsto (fun n => dist z (F n z)) atTop (𝓝 0) := by
    simpa only [hz, dist_self] using (tendsto_const_nhds (x := z)).dist (ht z)
  refine ⟨hA, tendsto_iff_dist_tendsto_zero.mpr ?_⟩
  refine squeeze_zero (fun _ => dist_nonneg)
    (g := fun n => dist z (F n z) / (1 - K)) ?_ ?_
  · intro n
    rw [dist_comm]
    exact (hF n).dist_fixedPoint_le z
  · simpa using hr.div_const (1 - (K : ℝ))

abbrev CommonContractionFactorPreservesFixedPointLimits := @exercise_13_9_11

end Pointwise

abbrev p889_l23 := RealSquareSequences

abbrev ContractionSequenceHilbertSpace := p889_l23

def p889_l24 (n : ℕ) (x : p889_l23) : p889_l23 :=
  lp.single 2 n (1 / ((n : ℝ) + 1) + (n : ℝ) / (n + 1) * x n)

abbrev MovingCoordinateMap := p889_l24

private theorem evalBound (x y : p889_l23) (n : ℕ) :
    dist (x n) (y n) ≤ dist x y := by
  simpa only [NNReal.coe_one, one_mul] using
    (lp.lipschitzWith_one_eval (E := fun _ : ℕ => ℝ) 2 n).dist_le_mul x y

theorem p889_l29 (n : ℕ) :
    ContractingWith ⟨(n : ℝ) / (n + 1), by positivity⟩ (p889_l24 n) ∧
    ∀ x, IsFixedPt (p889_l24 n) x ↔ x = lp.single 2 n 1 := by
  have h : ContractingWith ⟨(n : ℝ) / (n + 1), by positivity⟩ (p889_l24 n) := by
    constructor
    · change (n : ℝ) / (n + 1) < 1
      exact (div_lt_one (by positivity)).mpr (lt_add_one _)
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    unfold p889_l24
    rw [(lp.isometry_single (E := fun _ : ℕ => ℝ) (p := 2) n).dist_eq, dist_add_left,
      Real.dist_eq, ← mul_sub, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (n : ℝ) / (n + 1))]
    exact mul_le_mul_of_nonneg_left (by simpa only [Real.dist_eq] using evalBound x y n)
      (by positivity)
  have he : IsFixedPt (p889_l24 n) (lp.single 2 n 1) := by
    unfold IsFixedPt p889_l24
    rw [lp.single_apply_self, mul_one, ← add_div, add_comm (1 : ℝ), div_self (by positivity)]
  exact ⟨h, fun x => ⟨fun hx => h.fixedPoint_unique' hx he, by rintro rfl; exact he⟩⟩

abbrev MovingCoordinateFixesOnlyItsUnitVector := p889_l29

theorem p889_l30 (x : p889_l23) :
    Tendsto (fun n => p889_l24 n x) atTop (𝓝 0) := by
  have hs : Summable (fun n => ‖x n‖ ^ 2) := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
      (lp.memℓp x).summable (by norm_num)
  have hx : Tendsto (fun n => x n) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hs.tendsto_atTop_zero.sqrt
  have hz : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1) + (n : ℝ) / (n + 1) * x n)
      atTop (𝓝 0) := by
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).add
      ((tendsto_natCast_div_add_atTop (1 : ℝ)).mul hx)
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simp only [p889_l24, lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2)]
  exact tendsto_zero_iff_norm_tendsto_zero.mp hz

abbrev MovingCoordinateMapsConvergePointwiseToZero := p889_l30

theorem exercise_13_9_12 :
    ContractingWith 0 (fun _ : p889_l23 => (0 : p889_l23)) ∧
    (¬ ∃ x : p889_l23, Tendsto (fun n : ℕ => lp.single 2 n 1) atTop (𝓝 x)) ∧
    ¬ ∃ K : ℝ≥0, ∀ n, ContractingWith K (p889_l24 n) := by
  let e : ℕ → p889_l23 := fun n => lp.single 2 n 1
  have hn : ¬ ∃ x, Tendsto e atTop (𝓝 x) := by
    rintro ⟨x, hx⟩
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hx.cauchySeq 1 zero_lt_one
    have h := (evalBound (e N) (e (N + 1)) N).trans_lt (hN N le_rfl (N + 1) (Nat.le_succ _))
    simp [e, Real.dist_eq, Nat.ne_of_lt (Nat.lt_succ_self N)] at h
  refine ⟨⟨zero_lt_one, LipschitzWith.of_dist_le_mul fun _ _ => by simp⟩, hn, ?_⟩
  rintro ⟨k, hk⟩
  obtain ⟨hA, ht⟩ := exercise_13_9_11 (A := fun _ => 0) hk p889_l30
  have he (n : ℕ) : (hk n).fixedPoint (p889_l24 n) = e n :=
    ((p889_l29 n).2 _).mp (hk n).fixedPoint_isFixedPt
  exact hn ⟨_, ht.congr' (Eventually.of_forall he)⟩

abbrev EscapingFixedPointsRequireNoCommonFactor := exercise_13_9_12

theorem note_350 (hA : ContractingWith K A) (ht : TendstoUniformly F A atTop)
    (hu : ∀ n, IsFixedPt (F n) (u n)) :
    Tendsto (fun n => dist (u n) (A (u n))) atTop (𝓝 0) ∧
    Tendsto (fun p : ℕ × ℕ =>
      |dist (u p.1) (u p.2) - dist (A (u p.1)) (A (u p.2))|) atTop (𝓝 0) ∧
    CauchySeq u ∧ ∀ x, Tendsto u atTop (𝓝 x) → IsFixedPt A x := by
  have hr : Tendsto (fun n => dist (u n) (A (u n))) atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun δ hδ => ?_
    filter_upwards [Metric.tendstoUniformly_iff.mp ht δ hδ] with n hn
    simpa only [(hu n).eq, Real.dist_0_eq_abs, abs_dist, dist_comm (A (u n))] using hn (u n)
  have hs : Tendsto (fun p : ℕ × ℕ => dist (u p.1) (A (u p.1)) +
      dist (u p.2) (A (u p.2))) atTop (𝓝 0) := by
    rw [← prod_atTop_atTop_eq]
    simpa only [comp_def, zero_add] using (hr.comp (tendsto_fst (g := atTop (α := ℕ)))).add
      (hr.comp (tendsto_snd (f := atTop (α := ℕ))))
  refine ⟨hr, squeeze_zero (fun _ => abs_nonneg _) (fun p => ?_) hs, ?_, ?_⟩
  · rw [← Real.dist_eq]
    exact dist_dist_dist_le _ _ _ _
  · apply cauchySeq_iff_tendsto_dist_atTop_0.mpr
    exact squeeze_zero (fun _ => dist_nonneg) (fun p => hA.dist_inequality (u p.1) (u p.2))
      (by simpa using hs.div_const (1 - (K : ℝ)))
  · intro x hx
    exact (dist_eq_zero.mp (tendsto_nhds_unique
      (hx.dist ((hA.toLipschitzWith.continuous.tendsto x).comp hx)) hr)).symm

abbrev VanishingResidualsGiveCauchyFixedPointSequence := @note_350

theorem exercise_13_9_13 [Nonempty X] [CompleteSpace X]
    (hA : ContractingWith K A) (ht : TendstoUniformly F A atTop)
    (hu : ∀ n, IsFixedPt (F n) (u n)) : Tendsto u atTop (𝓝 (hA.fixedPoint A)) := by
  obtain ⟨_, _, hc, hl⟩ := note_350 hA ht hu
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hc
  rwa [← hA.fixedPoint_unique (hl x hx)]

abbrev UniformLimitContractionAttractsSelectedFixedPoints := @exercise_13_9_13

end Bruckner.ElementaryRealAnalysis.Chapter13
