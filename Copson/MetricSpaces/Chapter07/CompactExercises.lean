import Copson.MetricSpaces.Chapter06.Arzela
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.MeasureTheory.Constructions.UnitInterval
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Connected.TotallyDisconnected

noncomputable section
open Set Metric Filter Topology MeasureTheory
open scoped unitInterval
namespace Copson.MetricSpaces.Chapter07

private lemma noCircleEmbedding (value : Circle → ℝ) (regular : Continuous value)
    (one : Function.Injective value) : False := by
  obtain ⟨left, right, ordered⟩ : ∃ left right, value left < value right := by
    rcases lt_or_gt_of_ne (one.ne (Circle.neg_ne_self 1)) with less | more
    · exact ⟨_, _, less⟩
    · exact ⟨_, _, more⟩
  obtain ⟨middle, lower, upper⟩ := exists_between ordered
  obtain ⟨removed, rfl⟩ := (isPreconnected_range regular).ordConnected.out
    (mem_range_self left) (mem_range_self right) (show middle ∈ Icc _ _ from ⟨lower.le, upper.le⟩)
  have connected := (Circle.isPathConnected_compl_singleton removed).isConnected.2.image
    value regular.continuousOn
  obtain ⟨other, outside, equal⟩ := connected.ordConnected.out
    (mem_image_of_mem value (show left ∈ ({removed} : Set Circle)ᶜ from
      fun same => lower.ne (congrArg value same)))
    (mem_image_of_mem value (show right ∈ ({removed} : Set Circle)ᶜ from
      fun same => upper.ne (congrArg value (Eq.symm same))))
    (show value removed ∈ Icc _ _ from ⟨lower.le, upper.le⟩)
  exact outside (one equal)

theorem exercise_7_13 : IsEmpty (Icc (-1 : ℝ) 1 ≃ₜ closedBall (0 : ℂ) 1) := by
  constructor
  intro equivalence
  let boundary : Circle → closedBall (0 : ℂ) 1 :=
    fun z => ⟨z, by simp [mem_closedBall, Circle.norm_coe]⟩
  have regular : Continuous boundary := continuous_subtype_val.subtype_mk _
  apply noCircleEmbedding (fun z => (equivalence.symm (boundary z)).val)
    (continuous_subtype_val.comp (equivalence.symm.continuous.comp regular))
  intro z w same
  have equal : boundary z = boundary w := equivalence.symm.injective (Subtype.ext same)
  exact Circle.coe_injective (congrArg (fun p : closedBall (0 : ℂ) 1 => p.val) equal)
abbrev IntervalNotHomeomorphicToClosedDisc := exercise_7_13

def exercise_7_14_family : Set C(I, ℝ) :=
  {trace | trace 0 = 0 ∧ trace 1 = 1 ∧ ‖trace‖ ≤ 1}
abbrev PinnedTraces := exercise_7_14_family

def exercise_7_14_function (trace : PinnedTraces) := ∫ t : I, (trace.val t) ^ 2
abbrev TraceEnergy := exercise_7_14_function

private lemma squareBound (trace : PinnedTraces) (t : I) : trace.val t ^ 2 ≤ 1 := by
  have bound := (trace.val.norm_coe_le_norm t).trans trace.property.2.2
  rw [Real.norm_eq_abs, abs_le] at bound
  nlinarith [bound.1, bound.2]

theorem exercise_7_14_i (trace : PinnedTraces) : TraceEnergy trace ∈ Icc (0 : ℝ) 1 := by
  refine ⟨integral_nonneg (fun t => sq_nonneg _), ?_⟩
  have integrable : Integrable (fun t => trace.val t ^ 2) volume :=
    (trace.val.continuous.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  simpa [TraceEnergy, exercise_7_14_function] using
    integral_mono integrable (integrable_const (1 : ℝ)) (squareBound trace)
abbrev EnergyInUnitInterval := exercise_7_14_i

theorem exercise_7_14_ii :
    Continuous (fun trace : PinnedTraces => (⟨TraceEnergy trace, exercise_7_14_i trace⟩ : I)) := by
  apply Continuous.subtype_mk
  apply continuous_iff_continuousAt.mpr
  intro trace
  apply tendsto_integral_filter_of_norm_le_const (F := fun x : PinnedTraces => fun t : I => x.val t ^ 2)
  · exact Eventually.of_forall fun x => (x.val.continuous.pow 2).aestronglyMeasurable
  · exact ⟨1, Eventually.of_forall fun x => Eventually.of_forall fun t => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact squareBound x t⟩
  · exact Eventually.of_forall fun t => (show Continuous
      (fun x : PinnedTraces => x.val t ^ 2) by fun_prop).continuousAt
abbrev ContinuousEnergyMapping := exercise_7_14_ii

def powerTrace (n : ℕ) : C(I, ℝ) := ⟨fun t => t.val ^ (n + 1), by fun_prop⟩

theorem exercise_7_14_iii (n : ℕ) : powerTrace n ∈ PinnedTraces := by
  refine ⟨by simp [powerTrace], by simp [powerTrace], (ContinuousMap.norm_le _ zero_le_one).mpr ?_⟩
  intro t
  change ‖t.val ^ (n + 1)‖ ≤ 1
  rw [norm_pow, Real.norm_eq_abs, abs_of_nonneg t.property.1]
  exact pow_le_one₀ t.property.1 t.property.2
abbrev PositivePowersArePinned := exercise_7_14_iii

theorem exercise_7_14_iv : ¬ IsCompact PinnedTraces := by
  intro compact
  obtain ⟨trace, pinned, indices, increasing, converges⟩ := compact.tendsto_subseq exercise_7_14_iii
  have zero : EqOn trace (fun _ => 0) (Iio (1 : I)) := by
    intro t below
    have evaluation : Continuous (fun g : C(I, ℝ) => g t) := by fun_prop
    exact tendsto_nhds_unique (evaluation.continuousAt.tendsto.comp converges)
      (((tendsto_add_atTop_iff_nat 1).mpr
        (tendsto_pow_atTop_nhds_zero_of_lt_one t.property.1
          (show t.val < 1 from below))).comp increasing.tendsto_atTop)
  have adherent : (1 : I) ∈ closure (Iio (1 : I)) := by
    rw [closure_Iio' (show ∃ t : I, t < 1 from ⟨0, zero_lt_one⟩)]
    exact self_mem_Iic
  exact zero_ne_one ((zero.closure trace.continuous continuous_const adherent).symm.trans pinned.2.1)
abbrev PowerTracesWitnessNoncompactness := exercise_7_14_iv

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y] {A : Set X}

def signTest (A : Set X) (regular : (X → ℝ) → Prop) :=
  ∀ value : X → ℝ, regular value → MapsTo value A ({1, -1} : Set ℝ) →
    ∀ x ∈ A, ∀ y ∈ A, value x = value y

private lemma signsFinite : ({1, -1} : Set ℝ).Finite := (finite_singleton _).insert _

theorem exercise_7_15_i (connected : IsPreconnected A) : signTest A Continuous :=
  fun _ regular signs _ left _ right =>
    connected.constant_of_mapsTo signsFinite.isDiscrete regular.continuousOn signs left right
abbrev ConnectedForcesConstantSigns := @exercise_7_15_i

theorem exercise_7_15_ii_counterexample :
    let punctured := ({0} : Set ℝ)ᶜ
    signTest punctured Continuous ∧ ¬ IsPreconnected punctured := by
  intro punctured
  constructor
  · intro value regular signs x _ y _
    have globalSigns : MapsTo value univ ({1, -1} : Set ℝ) := by
      intro point _
      exact closure_minimal signs (signsFinite.isClosed.preimage regular)
        (dense_compl_singleton (0 : ℝ) point)
    exact exercise_7_15_i isPreconnected_univ value regular globalSigns x trivial y trivial
  · intro connected
    have contradiction := connected.ordConnected.out
      (show (-1 : ℝ) ∈ punctured by norm_num [punctured])
      (show (1 : ℝ) ∈ punctured by norm_num [punctured])
      (show (0 : ℝ) ∈ Icc (-1) 1 by norm_num)
    exact contradiction rfl
abbrev PuncturedLinePassesAmbientSignTest := exercise_7_15_ii_counterexample

-- Continuity on `A` only because of Errata Copson-034.
theorem exercise_7_15_ii_corrected :
    IsPreconnected A ↔ signTest A (fun value => ContinuousOn value A) := by
  refine ⟨fun connected _ regular signs _ left _ right =>
    connected.constant_of_mapsTo signsFinite.isDiscrete regular signs left right, ?_⟩
  intro tests
  apply isPreconnected_of_forall_constant
  intro label regular x left y right
  let encode : Bool → ℝ := fun flag => if flag then 1 else -1
  have two : MapsTo (encode ∘ label) A ({1, -1} : Set ℝ) := by
    intro point _
    cases flag : label point <;> simp [Function.comp, flag, encode]
  have one : Function.Injective encode := by
    intro p q
    cases p <;> cases q <;> norm_num [encode]
  exact one (tests _ ((continuous_of_discreteTopology (f := encode)).comp_continuousOn regular)
    two x left y right)
abbrev RelativeSignCriterion := @exercise_7_15_ii_corrected

theorem exercise_7_15_iii {ι : Type*} {sets : ι → Set X}
    (connected : ∀ i, IsPreconnected (sets i)) (common : (⋂ i, sets i).Nonempty) :
    IsPreconnected (⋃ i, sets i) := by
  obtain ⟨point, shared⟩ := common
  apply exercise_7_15_ii_corrected.mpr
  intro value regular signs x first y second
  have same (i : ι) (z : X) (inside : z ∈ sets i) : value z = value point :=
    exercise_7_15_ii_corrected.mp (connected i) value (regular.mono (subset_iUnion sets i))
      (fun _ member => signs (mem_iUnion_of_mem i member)) _ inside _ (mem_iInter.mp shared i)
  obtain ⟨i, left⟩ := mem_iUnion.mp first
  obtain ⟨j, right⟩ := mem_iUnion.mp second
  exact (same i x left).trans (same j y right).symm
abbrev ConnectedUnionThroughCommonPoint := @exercise_7_15_iii

variable [CompactSpace X] {sets : ℕ → Set X} {f : X → Y} {value : Y}

theorem exercise_7_16_i (closed : ∀ n, IsClosed (sets n)) : IsClosed (⋂ n, sets n) :=
  isClosed_iInter closed
abbrev ClosedNestedIntersection := @exercise_7_16_i

theorem exercise_7_16_ii_counterexample :
    ∃ family : ℕ → Set (Icc (0 : ℝ) 1), (∀ n, IsClosed (family n)) ∧
      (∀ n, family (n + 1) ⊆ family n) ∧ (⋂ n, family n) = ∅ :=
  ⟨fun _ => ∅, fun _ => isClosed_empty, fun _ => Subset.rfl, Set.iInter_const (ι := ℕ) ∅⟩
abbrev EmptyTermsCanEmptyIntersection := exercise_7_16_ii_counterexample

-- `inhabited` added because of Errata Copson-035.
theorem exercise_7_16_ii_corrected (closed : ∀ n, IsClosed (sets n))
    (nested : ∀ n, sets (n + 1) ⊆ sets n) (inhabited : ∀ n, (sets n).Nonempty) :
    (⋂ n, sets n).Nonempty :=
  IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed sets nested inhabited
    (closed 0).isCompact closed
abbrev NonemptyNestedCompactIntersection := @exercise_7_16_ii_corrected

theorem exercise_7_16_iii (common : value ∈ ⋂ n, f '' sets n) :
    ∃ (indices : ℕ → ℕ) (points : ℕ → X) (limit : X), StrictMono indices ∧
      (∀ n, points n ∈ sets (indices n) ∧ f (points n) = value) ∧
      Tendsto points atTop (𝓝 limit) := by
  choose preimages inside equal using (show ∀ n, ∃ x ∈ sets n, f x = value from mem_iInter.mp common)
  obtain ⟨limit, indices, increasing, converges⟩ := CompactSpace.tendsto_subseq preimages
  exact ⟨indices, preimages ∘ indices, limit, increasing, fun n =>
    ⟨inside _, equal _⟩, converges⟩
abbrev ConvergentSelectedPreimages := @exercise_7_16_iii

theorem exercise_7_16_iv (closed : ∀ n, IsClosed (sets n))
    (nested : ∀ n, sets (n + 1) ⊆ sets n) {indices : ℕ → ℕ} {points : ℕ → X} {limit : X}
    (increasing : StrictMono indices) (inside : ∀ n, points n ∈ sets (indices n))
    (converges : Tendsto points atTop (𝓝 limit)) : ∀ n, limit ∈ sets n := by
  have decreasing : Antitone sets := antitone_nat_of_succ_le nested
  intro n
  apply (closed n).mem_of_tendsto converges
  filter_upwards [increasing.tendsto_atTop.eventually (eventually_ge_atTop n)] with k late
  exact decreasing late (inside k)
abbrev SelectedLimitBelongsToEachSet := @exercise_7_16_iv

theorem exercise_7_16_v (closed : ∀ n, IsClosed (sets n))
    (nested : ∀ n, sets (n + 1) ⊆ sets n) (regular : Continuous f) :
    (⋂ n, f '' sets n) ⊆ f '' (⋂ n, sets n) := by
  intro y common
  obtain ⟨indices, points, limit, increasing, inside, converges⟩ := exercise_7_16_iii common
  refine ⟨limit, mem_iInter.mpr (exercise_7_16_iv closed nested increasing
    (fun n => (inside n).1) converges), ?_⟩
  exact tendsto_nhds_unique (regular.continuousAt.tendsto.comp converges)
    (tendsto_const_nhds.congr' (Eventually.of_forall fun n => (inside n).2.symm))
abbrev CommonImageHasCommonPreimage := @exercise_7_16_v

theorem exercise_7_17 (X : Type*) [MetricSpace X] :
    (∀ x y : X × X, dist x y = max (dist x.1 y.1) (dist x.2 y.2)) ∧
    UniformContinuous (fun pair : X × X => dist pair.1 pair.2) :=
  ⟨fun _ _ => Prod.dist_eq, uniformContinuous_dist⟩
abbrev UniformDistanceOnMaximumProduct := exercise_7_17

end Copson.MetricSpaces.Chapter07
