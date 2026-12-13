import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! §13.9. The initial point has index zero. Completeness enters only
when a limit must be produced, not when identifying it. -/

noncomputable section
namespace Bruckner.ElementaryRealAnalysis.Chapter13

open Filter Function Set
open scoped NNReal Topology

theorem p880_l20 {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b)) (hm : MapsTo f (Icc a b) (Icc a b)) :
    ∃ x ∈ Icc a b, IsFixedPt f x :=
  exists_mem_Icc_isFixedPt_of_mapsTo hf hab hm

abbrev IntervalSelfMapHasFixedPoint := @p880_l20

theorem example_13_68 :
    Continuous (fun x : ℝ => x + 1) ∧ ¬ ∃ x, IsFixedPt (fun t : ℝ => t + 1) x := by
  refine ⟨continuous_id.add continuous_const, ?_⟩
  rintro ⟨x, hx⟩
  exact (lt_add_one x).ne hx.eq.symm

abbrev TranslationWithoutFixedPoint := example_13_68

/-- For a sphere in the sense of Exercises 13.5.17 and 13.7.8, as opposed to
the solid closed ball of Brouwer's theorem, the antipodal map is an obstruction. -/
theorem p881_l06_counterexample :
    (Metric.sphere (0 : ℝ) 1).Nonempty ∧ Continuous (fun x : ℝ => -x) ∧
      MapsTo (fun x : ℝ => -x) (Metric.sphere 0 1) (Metric.sphere 0 1) ∧
      ¬ ∃ x ∈ Metric.sphere 0 1, IsFixedPt (fun t : ℝ => -t) x := by
  refine ⟨⟨1, by simp [Metric.mem_sphere]⟩, continuous_id.neg, ?_, ?_⟩
  · intro x hx
    simpa [Metric.mem_sphere] using hx
  · rintro ⟨x, hx, he⟩
    change -x = x at he
    have : x = 0 := by linarith
    simp [this, Metric.mem_sphere] at hx

abbrev AntipodalMapRefutesBoundarySphereClaim := p881_l06_counterexample

variable {X : Type*} [MetricSpace X] {K : ℝ≥0} {A : X → X} {x y : X}

abbrev definition_13_70 (A : X → X) := ∃ K : ℝ≥0, 0 < K ∧ ContractingWith K A

abbrev StrictFactorContraction := @definition_13_70

/-- A zero Lipschitz constant can always be enlarged to a positive one. -/
theorem definition_13_70_iff :
    definition_13_70 A ↔ ∃ K : ℝ≥0, ContractingWith K A := by
  constructor
  · rintro ⟨k, _, hk⟩
    exact ⟨k, hk⟩
  · rintro ⟨k, hk⟩
    obtain ⟨l, hkl, hl⟩ := exists_between hk.1
    refine ⟨l, lt_of_le_of_lt bot_le hkl, hl, LipschitzWith.of_dist_le_mul fun u v => ?_⟩
    exact (hk.dist_le_mul u v).trans (mul_le_mul_of_nonneg_right
      (show (k : ℝ) ≤ l from hkl.le) dist_nonneg)

abbrev PositiveOrNonnegativeFactorEquivalent := @definition_13_70_iff

abbrev definition_13_71 (A : X → X) (x : X) := IsFixedPt A x

abbrev MetricFixedPoint := @definition_13_71

theorem p881_l12 (hA : ContractingWith K A) (hne : x ≠ y) :
    dist (A x) (A y) < dist x y :=
  (hA.dist_le_mul x y).trans_lt (mul_lt_of_lt_one_left (dist_pos.mpr hne) hA.1)

abbrev ContractionStrictlyShrinksSeparation := @p881_l12

theorem lemma_13_72 (hA : ContractingWith K A) (hx : IsFixedPt A x) (hy : IsFixedPt A y) :
    x = y :=
  hA.fixedPoint_unique' hx hy

abbrev ContractionsHaveAtMostOneFixedPoint := @lemma_13_72

theorem exercise_13_9_5 (hA : ContractingWith K A) : Continuous A :=
  hA.toLipschitzWith.continuous

abbrev EveryContractionIsContinuous := @exercise_13_9_5

theorem equation_13_9 (hA : ContractingWith K A) (s t : X) (n : ℕ) :
    dist (A^[n] s) (A^[n] t) ≤ (K : ℝ) ^ n * dist s t := by
  simpa only [NNReal.coe_pow] using (hA.toLipschitzWith.iterate n).dist_le_mul s t

abbrev IteratedContractionInequality := @equation_13_9

theorem equation_13_10 (hA : ContractingWith K A) (x₀ : X) (hx : IsFixedPt A x) :
    (∀ n : ℕ, dist (A^[n] x₀) x ≤ (K : ℝ) ^ n * dist x₀ x) ∧
    Tendsto (fun n : ℕ => (K : ℝ) ^ n * dist x₀ x) atTop (𝓝 0) := by
  refine ⟨fun n => ?_, ?_⟩
  · simpa only [(hx.iterate n).eq] using equation_13_9 hA x₀ x n
  · simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one K.coe_nonneg
      (NNReal.coe_lt_one.mpr hA.1)).mul_const (dist x₀ x)

abbrev GeometricBoundToAnyFixedPoint := @equation_13_10

theorem lemma_13_73 (hA : ContractingWith K A) (x₀ x : X) :
    IsFixedPt A x ↔ Tendsto (fun n => A^[n] x₀) atTop (𝓝 x) := by
  constructor
  · intro hx
    obtain ⟨hb, ht⟩ := equation_13_10 hA x₀ hx
    exact tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg) hb ht)
  · intro ht
    exact isFixedPt_of_tendsto_iterate ht (exercise_13_9_5 hA).continuousAt

abbrev OrbitConvergesExactlyToFixedPoints := @lemma_13_73

theorem p882_l11 (hA : ContractingWith K A) (x₀ : X) (hn : ¬ ∃ x, IsFixedPt A x) :
    ¬ ∃ x, Tendsto (fun n => A^[n] x₀) atTop (𝓝 x) := by
  rintro ⟨x, hx⟩
  exact hn ⟨x, (lemma_13_73 hA x₀ x).mpr hx⟩

abbrev NoFixedPointImpliesDivergentOrbits := @p882_l11

theorem p884_l28 (hA : ContractingWith K A) (x₀ : X) {n m : ℕ} (hnm : n ≤ m) :
    dist (A^[n] x₀) (A^[m] x₀) ≤ (K : ℝ) ^ n * dist x₀ (A x₀) / (1 - K) := by
  have hs := hA.toLipschitzWith.dist_iterate_succ_le_geometric x₀
  have ht := aux_hasSum_of_le_geometric (f := fun k => A^[k] x₀)
    (NNReal.coe_lt_one.mpr hA.1) hs
  have hb : dist x₀ (A^[m - n] x₀) ≤ dist x₀ (A x₀) / (1 - K) := by
    refine (dist_le_range_sum_of_dist_le (f := fun k => A^[k] x₀) (m - n)
      (d := fun k => dist x₀ (A x₀) * (K : ℝ) ^ k) (fun {k} _ => hs k)).trans ?_
    exact sum_le_hasSum _ (fun i _ => mul_nonneg dist_nonneg (pow_nonneg K.coe_nonneg i)) ht
  calc
    _ = dist (A^[n] x₀) (A^[n] (A^[m - n] x₀)) := by
      rw [← iterate_add_apply, Nat.add_sub_of_le hnm]
    _ ≤ _ := (equation_13_9 hA x₀ _ n).trans (by
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left hb (pow_nonneg K.coe_nonneg n))

abbrev OrbitTailBoundBeforeTakingLimits := @p884_l28

theorem p885_l16 (hA : ContractingWith K A) (x₀ : X) : CauchySeq (fun n => A^[n] x₀) :=
  cauchySeq_of_le_geometric (K : ℝ) (dist x₀ (A x₀)) (NNReal.coe_lt_one.mpr hA.1)
    (hA.toLipschitzWith.dist_iterate_succ_le_geometric x₀)

abbrev EveryContractingOrbitIsCauchy := @p885_l16

section Banach
variable [Nonempty X] [CompleteSpace X]

theorem theorem_13_75 (hA : ContractingWith K A) : ∃! x, IsFixedPt A x := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  obtain ⟨a, ha⟩ := cauchySeq_tendsto_of_complete (p885_l16 hA x₀)
  have hf := (lemma_13_73 hA x₀ a).mpr ha
  exact ⟨a, hf, fun _ hy => lemma_13_72 hA hy hf⟩

abbrev BanachContractionPrinciple := @theorem_13_75

theorem p885_l19 (hA : ContractingWith K A) (x₀ : X) :
    Tendsto (fun n => A^[n] x₀) atTop (𝓝 (hA.fixedPoint A)) ∧
    ∀ n : ℕ, dist (A^[n] x₀) (hA.fixedPoint A) ≤ (K : ℝ) ^ n * dist x₀ (hA.fixedPoint A) :=
  ⟨hA.tendsto_iterate_fixedPoint x₀, (equation_13_10 hA x₀ hA.fixedPoint_isFixedPt).1⟩

abbrev GeometricallyConvergentSuccessiveApproximations := @p885_l19

theorem exercise_13_9_10 (hA : ContractingWith K A) (x₀ : X) (n : ℕ) :
    dist (A^[n] x₀) (hA.fixedPoint A) ≤ (K : ℝ) ^ n * dist x₀ (A x₀) / (1 - K) := by
  rw [mul_comm]
  exact hA.apriori_dist_iterate_fixedPoint_le x₀ n

abbrev FirstStepControlsIterationError := @exercise_13_9_10

end Banach

theorem p881_l09 {f : ℝ → ℝ} {α : ℝ} (hα : α ∈ Ioo 0 1)
    (hf : ∀ x y, |f x - f y| ≤ α * |x - y|) : ContractingWith ⟨α, hα.1.le⟩ f := by
  refine ⟨hα.2, LipschitzWith.of_dist_le_mul ?_⟩
  intro u v
  change dist (f u) (f v) ≤ α * dist u v
  simpa only [Real.dist_eq] using hf u v

abbrev RealDifferenceBoundDefinesAContraction := @p881_l09

theorem exercise_13_9_1 {f : ℝ → ℝ} {α : ℝ} (hα : α ∈ Ioo 0 1)
    (hf : ∀ x y, |f x - f y| ≤ α * |x - y|) : ∃! x, IsFixedPt f x :=
  theorem_13_75 (p881_l09 hα hf)

abbrev RealLipschitzFactorBelowOneGivesUniqueSolution := @exercise_13_9_1

theorem example_13_69 :
    ∀ f ∈ ({fun x : ℝ => x / 2, fun x : ℝ => Real.sin (x / 2)} : Set (ℝ → ℝ)),
      ContractingWith (1 / 2) f ∧ ∀ x, IsFixedPt f x ↔ x = 0 := by
  have hh : LipschitzWith (1 / 2) (fun x : ℝ => x / 2) := by
    refine LipschitzWith.of_dist_le_mul fun u v => ?_
    rw [Real.dist_eq, Real.dist_eq, ← sub_div, abs_div]
    norm_num <;> exact le_of_eq (by ring)
  intro f hf
  have h : ContractingWith (1 / 2) f ∧ IsFixedPt f 0 := by
    rcases mem_insert_iff.mp hf with rfl | hf
    · exact ⟨⟨by norm_num, hh⟩, by simp [IsFixedPt]⟩
    · rw [mem_singleton_iff] at hf
      subst f
      exact ⟨⟨by norm_num, by simpa only [one_mul, Function.comp_def] using
        Real.lipschitzWith_sin.comp hh⟩, by simp [IsFixedPt]⟩
  exact ⟨h.1, fun x => ⟨fun hx => h.1.fixedPoint_unique' hx h.2, fun e => e.symm ▸ h.2⟩⟩

abbrev HalvingAndSineOfHalfFixOnlyZero := example_13_69

theorem exercise_13_9_6 :
    ¬ CompleteSpace (Ioi (0 : ℝ)) ∧
    ∃ f : Ioi (0 : ℝ) → Ioi (0 : ℝ), ContractingWith (1 / 2) f ∧ ¬ ∃ x, IsFixedPt f x := by
  let f : Ioi (0 : ℝ) → Ioi (0 : ℝ) := fun x => ⟨x.val / 2, mem_Ioi.mpr (half_pos (mem_Ioi.mp x.property))⟩
  have hh := (example_13_69 (fun t => t / 2) (mem_insert _ _))
  have hc : ContractingWith (1 / 2) f :=
    ⟨hh.1.1, LipschitzWith.of_dist_le_mul fun u v => hh.1.dist_le_mul u.val v.val⟩
  have hn : ¬ ∃ x, IsFixedPt f x := by
    rintro ⟨x, hx⟩
    exact (ne_of_gt x.property) ((hh.2 x.val).mp (congrArg Subtype.val hx.eq))
  refine ⟨?_, f, hc, hn⟩
  intro h
  letI : CompleteSpace (Ioi (0 : ℝ)) := h
  letI : Nonempty (Ioi (0 : ℝ)) := ⟨⟨1, mem_Ioi.mpr zero_lt_one⟩⟩
  exact hn (theorem_13_75 hc).exists

abbrev PositiveRayLosesHalvingFixedPoint := exercise_13_9_6

end Bruckner.ElementaryRealAnalysis.Chapter13
