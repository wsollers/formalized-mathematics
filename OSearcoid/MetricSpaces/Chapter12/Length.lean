import OSearcoid.MetricSpaces.Chapter11.Paths
import Mathlib.Topology.EMetricSpace.VariationOnFromTo
import Mathlib.Topology.Order.LeftRight

noncomputable section
namespace OSearcoid.MetricSpaces.Chapter12

open Set Filter Metric Function
open scoped Topology NNReal ENNReal
variable {X : Type*} [MetricSpace X]

def definition_12_9_1_partition (t : unitInterval) (edges : ℕ) (u : ℕ → unitInterval) :=
  0 < edges ∧ Monotone u ∧ u 0 = 0 ∧ u edges = t
abbrev PrefixPartition := definition_12_9_1_partition

def definition_12_9_1 (f : unitInterval → X) (t : unitInterval) :=
  eVariationOn f (Icc 0 t)
abbrev PrefixLength {X : Type*} [MetricSpace X] := @definition_12_9_1 X _

def definition_12_9_1_total (f : unitInterval → X) := PrefixLength f 1
abbrev PathLength {X : Type*} [MetricSpace X] := @definition_12_9_1_total X _

theorem wholeLength (f : unitInterval → X) : PathLength f = eVariationOn f univ := by
  simp only [PathLength, definition_12_9_1_total, PrefixLength, definition_12_9_1,
    ← unitInterval.univ_eq_Icc]

def polygonSum (f : unitInterval → X) (n : ℕ) (u : ℕ → unitInterval) :=
  ∑ i ∈ Finset.range n, edist (f (u (i+1))) (f (u i))

theorem p233_l47 (f : unitInterval → X) (t : unitInterval) :
    PrefixLength f t = ⨆ n, ⨆ u, ⨆ _ : PrefixPartition t n u, polygonSum f n u := by
  apply le_antisymm
  · refine iSup_le ?_
    rintro ⟨n, u, monotone, inside⟩
    let v : ℕ → unitInterval := fun i => if i = 0 then 0 else if i ≤ n+1 then u (i-1) else t
    have ordered : Monotone v := by
      intro i j order
      dsimp [v]
      split_ifs
      all_goals first | exact le_rfl | exact unitInterval.nonneg' | exact (inside _).2 |
        exact monotone (by omega) | omega
    have endpoints : PrefixPartition t (n+2) v :=
      ⟨by omega, ordered, by simp [v], by simp [v]⟩
    refine le_iSup_of_le (n+2) (le_iSup_of_le v (le_iSup_of_le endpoints ?_))
    unfold polygonSum
    rw [Finset.sum_range_succ, Finset.sum_range_succ']
    apply le_trans _ (le_add_right le_rfl)
    apply le_trans _ (le_add_right le_rfl)
    apply Finset.sum_le_sum
    intro i member
    have before := Finset.mem_range.mp member
    simp [v, show i+1+1 ≤ n+1 by omega, show i+1 ≤ n+1 by omega]
  refine iSup_le fun n => iSup_le fun u => iSup_le fun partition => ?_
  apply eVariationOn.sum_le_of_monotoneOn_Iic (partition.2.1.monotoneOn _)
  intro i before
  exact ⟨unitInterval.nonneg', (partition.2.1 before).trans_eq partition.2.2.2⟩
abbrev ExtendedVariationEqualsTheEndpointPartitionSupremum := @p233_l47

theorem joinLengths (f : unitInterval → X) {r s : unitInterval} (order : r ≤ s) :
    PrefixLength f r + eVariationOn f (Icc r s) = PrefixLength f s := by
  simpa only [PrefixLength, definition_12_9_1, univ_inter] using
    (eVariationOn.Icc_add_Icc f unitInterval.nonneg' order (mem_univ r))

theorem theorem_12_9_5 (f : unitInterval → X) {r s : unitInterval} (order : r ≤ s) :
    PrefixLength f r + edist (f r) (f s) ≤ PrefixLength f s := by
  rw [← joinLengths f order]
  exact add_le_add le_rfl (eVariationOn.edist_le f (left_mem_Icc.mpr order) (right_mem_Icc.mpr order))
abbrev EarlierLengthPlusEndpointDistanceBoundsLaterLength := @theorem_12_9_5

theorem p306_l35 {f : unitInterval → X} {k : ℝ≥0} (bound : LipschitzWith k f)
    {t : unitInterval} {n : ℕ} {u : ℕ → unitInterval} (partition : PrefixPartition t n u) :
    polygonSum f n u ≤ ENNReal.ofReal (k * t.val) := by
  have ordered := partition.2.1
  calc
    _ ≤ ∑ i ∈ Finset.range n, ENNReal.ofReal
          (k * ((u (i+1)).val - (u i).val)) := by
      apply Finset.sum_le_sum
      intro i _
      rw [edist_dist]
      apply ENNReal.ofReal_le_ofReal
      simpa [Subtype.dist_eq, Real.dist_eq, abs_of_nonneg
        (sub_nonneg.mpr (show (u i).val ≤ (u (i+1)).val from ordered (Nat.le_succ i)))]
        using bound.dist_le_mul (u (i+1)) (u i)
    _ = _ := by
      rw [← ENNReal.ofReal_sum_of_nonneg, ← Finset.mul_sum, Finset.sum_range_sub
        (fun i => (u i).val), partition.2.2.1, partition.2.2.2]
      · simp
      exact fun i _ => mul_nonneg k.property (sub_nonneg.mpr (ordered (Nat.le_succ i)))
abbrev EveryInscribedPolygonIsBoundedBySpeedTimesTime := @p306_l35

theorem exercise_12_15 {f : unitInterval → X} {k : ℝ≥0} (bound : LipschitzWith k f)
    (t : unitInterval) : PrefixLength f t ≤ ENNReal.ofReal (k * t.val) := by
  rw [p233_l47]
  exact iSup_le fun _ => iSup_le fun _ => iSup_le fun partition => p306_l35 bound partition
abbrev LipschitzPathLengthBoundOnEveryPrefix := @exercise_12_15

def distanceRun (f : unitInterval → X) := variationOnFromTo f univ 0

theorem distanceRunEq (f : unitInterval → X) (t : unitInterval) :
    distanceRun f t = (PrefixLength f t).toReal := by
  rw [distanceRun, variationOnFromTo.eq_of_le _ _ unitInterval.nonneg', univ_inter]; rfl

theorem finitePrefix {f : unitInterval → X} (finite : PathLength f ≠ ∞) (t : unitInterval) :
    PrefixLength f t ≠ ∞ :=
  ne_top_of_le_ne_top finite (eVariationOn.mono f (Icc_subset_Icc_right unitInterval.le_one'))

theorem runBound {f : unitInterval → X} (finite : PathLength f ≠ ∞)
    {r s : unitInterval} (order : r ≤ s) :
    distanceRun f r + dist (f r) (f s) ≤ distanceRun f s := by
  rw [distanceRunEq, distanceRunEq, dist_edist, ← ENNReal.toReal_add
    (finitePrefix finite r) (edist_ne_top _ _)]
  exact ENNReal.toReal_mono (finitePrefix finite s) (theorem_12_9_5 f order)

theorem p235_l48 {f : unitInterval → X} (finite : PathLength f ≠ ∞) :
    Monotone (distanceRun f) := fun _ _ order =>
  (le_add_of_nonneg_right dist_nonneg).trans (runBound finite order)
abbrev FiniteDistanceRunIsNondecreasing := @p235_l48

theorem theorem_12_9_6 (f : C(unitInterval, X)) (finite : PathLength f ≠ ∞) :
    Continuous (distanceRun f) ∧ range (distanceRun f) = Icc 0 (PathLength f).toReal := by
  have bounded : BoundedVariationOn f univ := by rw [wholeLength] at finite; exact finite
  have continuous : Continuous (distanceRun f) := by
    apply continuous_iff_continuousAt.mpr
    intro t
    apply continuousAt_iff_continuous_left'_right'.mpr
    constructor
    · simpa [ContinuousWithinAt, distanceRun] using
        (variationOnFromTo.tendsto_left (mem_univ (0 : unitInterval)) (mem_univ t)
          bounded.locallyBoundedVariationOn
          (f.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds))
    simpa [ContinuousWithinAt, distanceRun] using
      (variationOnFromTo.tendsto_right (mem_univ (0 : unitInterval)) (mem_univ t)
        bounded.locallyBoundedVariationOn
        (f.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds))
  have start : distanceRun f 0 = 0 := variationOnFromTo.self _ _ _
  have finish : distanceRun f 1 = (PathLength f).toReal := distanceRunEq _ _
  refine ⟨continuous, Subset.antisymm (range_subset_iff.mpr fun t =>
    ⟨start.symm.trans_le (p235_l48 finite unitInterval.nonneg'),
      (p235_l48 finite unitInterval.le_one').trans_eq finish⟩) ?_⟩
  rw [← start, ← finish]
  exact intermediate_value_univ _ _ continuous
abbrev FinitePathLengthVariesContinuouslyThroughTheFullInterval := @theorem_12_9_6

theorem p235_l56 (f : C(unitInterval, X)) (finite : PathLength f ≠ ∞)
    (positive : 0 < (PathLength f).toReal) :
    ∃ clock : unitInterval → unitInterval, Continuous clock ∧ Monotone clock ∧
      Surjective clock ∧ clock 0 = 0 ∧ clock 1 = 1 ∧
      ∀ x, distanceRun f x = (PathLength f).toReal * (clock x).val := by
  let L := (PathLength f).toReal
  have start : distanceRun f 0 = 0 := variationOnFromTo.self _ _ _
  have finish : distanceRun f 1 = L := distanceRunEq _ _
  obtain ⟨continuous, full⟩ := theorem_12_9_6 f finite
  have bounds (x) : distanceRun f x ∈ Icc 0 L := full ▸ mem_range_self x
  let clock (x : unitInterval) : unitInterval :=
    ⟨distanceRun f x / L, div_nonneg (bounds x).1 positive.le,
      (div_le_one positive).mpr (bounds x).2⟩
  have regular : Continuous clock := (continuous.div_const L).subtype_mk _
  have initial : clock 0 = 0 := Subtype.ext (by simp [clock, start])
  have final : clock 1 = 1 := by
    apply Subtype.ext
    change distanceRun f 1 / L = 1
    rw [finish]
    exact div_self positive.ne'
  refine ⟨clock, regular, fun _ _ before =>
    div_le_div_of_nonneg_right (p235_l48 finite before) positive.le, ?_, initial, final,
    fun x => (mul_div_cancel₀ _ positive.ne').symm⟩
  intro t
  exact intermediate_value_univ 0 1 regular
    (by rw [initial, final]; exact ⟨unitInterval.nonneg', unitInterval.le_one'⟩ :
      t ∈ Icc (clock 0) (clock 1))
abbrev NormalizedAccumulatedLengthIsAContinuousMonotoneSurjection := @p235_l56

theorem p235_l58 {f : unitInterval → X} (finite : PathLength f ≠ ∞) (x y : unitInterval) :
    dist (f x) (f y) ≤ |distanceRun f x - distanceRun f y| := by
  rcases le_total x y with order | order
  · linarith [runBound finite order, neg_le_abs (distanceRun f x - distanceRun f y)]
  linarith [runBound finite order, dist_comm (f x) (f y), le_abs_self (distanceRun f x - distanceRun f y)]
abbrev EqualAccumulatedLengthsForceEqualPathValues := @p235_l58

theorem p236_l03 {clock : unitInterval → unitInterval} (regular : Continuous clock)
    (ordered : Monotone clock) (start : clock 0 = 0) {s t : unitInterval} (endTime : clock s = t)
    {n : ℕ} {u : ℕ → unitInterval} (partition : PrefixPartition t n u) :
    ∃ v : ℕ → unitInterval, PrefixPartition s n v ∧ ∀ i ≤ n, clock (v i) = u i := by
  have covers : ∀ a : unitInterval, a ≤ t → ∃ b ≤ s, clock b = a := by
    intro a before
    obtain ⟨b, inside, hits⟩ := intermediate_value_Icc
      (show (0 : unitInterval) ≤ s from unitInterval.nonneg') regular.continuousOn
      (show a ∈ Icc (clock 0) (clock s) by rw [start, endTime]; exact ⟨unitInterval.nonneg', before⟩)
    exact ⟨b, inside.2, hits⟩
  choose lift bounded rightInverse using covers
  have earlier (i) (before : i < n) : u i ≤ t :=
    (partition.2.1 before.le).trans_eq partition.2.2.2
  let v (i : ℕ) := if i = 0 then (0 : unitInterval)
    else if before : i < n then lift (u i) (earlier i before) else s
  have rises : Monotone v := by
    intro i j order
    by_cases left : i = 0
    · rw [show v i = 0 by simp [v, left]]; exact unitInterval.nonneg'
    have right : j ≠ 0 := by omega
    by_cases last : j < n
    · have first := order.trans_lt last
      simp only [v, if_neg left, if_neg right, dif_pos first, dif_pos last]
      rcases (partition.2.1 order).eq_or_lt with same | strict
      · exact le_of_eq (by congr 1 <;> exact same)
      by_contra! reverse
      have impossible := ordered reverse.le
      rw [rightInverse, rightInverse] at impossible
      exact strict.not_ge impossible
    simp only [v, if_neg left, if_neg right, dif_neg last]
    split
    · exact bounded _ _
    exact le_rfl
  refine ⟨v, ⟨partition.1, rises, by simp [v], by simp [v, partition.1.ne']⟩, ?_⟩
  intro i before
  by_cases zero : i = 0
  · simp [v, zero, start, partition.2.2.1]
  rcases before.eq_or_lt with last | early
  · simp [v, last, partition.1.ne', endTime, partition.2.2.2]
  simp [v, zero, early, rightInverse]
abbrev AMonotoneClockLiftsPartitionsWithPrescribedEndpoints := @p236_l03

theorem p236_l15_upper {f g : unitInterval → X} {clock : unitInterval → unitInterval}
    (regular : Continuous clock) (ordered : Monotone clock) (start : clock 0 = 0)
    (factors : g ∘ clock = f) (s : unitInterval) :
    PrefixLength g (clock s) ≤ PrefixLength f s := by
  rw [p233_l47]
  refine iSup_le fun n => iSup_le fun u => iSup_le fun partition => ?_
  obtain ⟨v, valid, hits⟩ := p236_l03 regular ordered start (s := s) rfl partition
  have equal : polygonSum g n u = polygonSum f n v := by
    rw [← factors]
    refine Finset.sum_congr rfl fun i member => ?_
    have before := Finset.mem_range.mp member
    simp only [comp_apply, hits i before.le, hits (i+1) before]
  rw [equal, p233_l47]
  exact le_iSup_of_le n (le_iSup_of_le v (le_iSup_of_le valid le_rfl))
abbrev LiftingPartitionsOnlyGivesTheReparametrizedUpperBound := @p236_l15_upper

-- The partition is moved forward, which gives the other inequality, because of Errata OSearcoid-037.
theorem p236_l15_reverse {f g : unitInterval → X} {clock : unitInterval → unitInterval}
    (monotone : Monotone clock) (factors : g ∘ clock = f) (s : unitInterval) :
    PrefixLength f s ≤ PrefixLength g (clock s) := by
  rw [← factors]
  exact eVariationOn.comp_le_of_monotoneOn g clock (monotone.monotoneOn _)
    (fun _ inside => ⟨unitInterval.nonneg', monotone inside.2⟩)
abbrev PushTheOriginalPartitionForwardForTheReverseLengthBound := @p236_l15_reverse

theorem theorem_12_9_7 (f : C(unitInterval, X)) (finite : PathLength f ≠ ∞)
    (positive : 0 < (PathLength f).toReal) :
    ∃ g : C(unitInterval, X), g 0 = f 0 ∧ g 1 = f 1 ∧ range g = range f ∧
      LipschitzWith (PathLength f).toNNReal g ∧
      ∀ t : unitInterval, PrefixLength g t = ENNReal.ofReal ((PathLength f).toReal * t.val) := by
  let L := (PathLength f).toReal
  obtain ⟨clock, _, ordered, onto, initial, final, scale⟩ := p235_l56 f finite positive
  choose lift rightInverse using onto
  let path := f ∘ lift
  have atLift (t) : distanceRun f (lift t) = L * t.val := by rw [scale (lift t), rightInverse]
  have factors (x) : path (clock x) = f x := by
    apply dist_le_zero.mp
    apply (p235_l58 finite (lift (clock x)) x).trans
    rw [atLift, ← scale, sub_self, abs_zero]
  have speed : LipschitzWith (PathLength f).toNNReal path := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    apply (p235_l58 finite (lift x) (lift y)).trans
    rw [atLift, atLift, ← mul_sub, abs_mul, abs_of_pos positive, Subtype.dist_eq, Real.dist_eq]
    exact le_rfl
  let g : C(unitInterval, X) := ⟨path, speed.continuous⟩
  refine ⟨g, (congrArg path initial.symm).trans (factors 0),
    (congrArg path final.symm).trans (factors 1),
    Subset.antisymm (range_comp_subset_range lift ⇑f) (range_subset_iff.mpr fun x =>
      ⟨clock x, factors x⟩), speed, fun t => le_antisymm (exercise_12_15 speed t) ?_⟩
  have lower := p236_l15_reverse (g := path) (f := ⇑f) ordered (funext factors) (lift t)
  rw [rightInverse] at lower
  change ENNReal.ofReal (L * t.val) ≤ PrefixLength path t
  rw [← atLift, distanceRunEq, ENNReal.ofReal_toReal (finitePrefix finite _)]
  exact lower
abbrev ConstantSpeedReparametrizationPreservesEndpointsAndImage := @theorem_12_9_7

end OSearcoid.MetricSpaces.Chapter12
