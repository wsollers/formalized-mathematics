import Wilansky.TopologyForAnalysis.Chapter04.UniformContinuity
import Wilansky.TopologyForAnalysis.Chapter02.DistanceTopology
import Wilansky.TopologyForAnalysis.Chapter02.NaturalSpaces

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter04
open Set Filter Topology Chapter02

theorem problem_4_2_113_a (X : Type*) [Infinite X] :
    ∃ d : X → X → ℝ, ∃ metric : IsMetric d, DistanceTopology d = ⊥ ∧
      @USemimetric X (asSpace metric.1) := by
  classical
  refine ⟨discreteDistance,example_2_2_1 X,bot_unique ?_,?_⟩
  · intro U _ x member
    refine ⟨1,one_pos,fun y close => ?_⟩
    by_cases same : y = x
    · rwa [same]
    · simp [discreteDistance,same] at close
  · intro A B _ _ apart close
    obtain ⟨a,first,b,second,near⟩ := close 1 one_pos
    have different : a ≠ b := fun same => disjoint_left.1 apart (same ▸ first) second
    change discreteDistance a b < 1 at near
    simp [discreteDistance,different] at near
abbrev DiscreteUniformlySeparatedMetric := problem_4_2_113_a

-- Use one common tag along the chosen sequence and a distinct tag
-- at each remaining point, keeping the sequence distances unchanged.
theorem problem_4_2_113_hint {X : Type*} (points : ℕ ↪ X) :
    ∃ d : X → X → ℝ, IsMetric d ∧ DistanceTopology d = ⊥ ∧
      ∀ m n, d (points m) (points n) = reciprocalDistance m n := by
  classical
  let rank := Function.invFun points
  have inverse : Function.LeftInverse rank points := Function.leftInverse_invFun points.injective
  let tag (x : X) := if x = points (rank x) then none else some x
  have unique (x y : X) (index : rank x = rank y) (same : tag x = tag y) : x = y := by
    unfold tag at same
    rw [index] at same
    split_ifs at same <;> grind
  let d (x y : X) := reciprocalDistance (rank x) (rank y) + discreteDistance (tag x) (tag y)
  have discreteMetric := example_2_2_1 (Option X)
  have valid : IsMetric d := by
    refine ⟨⟨fun x y => add_nonneg (reciprocalMetric.1.nonnegative _ _)
      (discreteMetric.1.nonnegative _ _),fun x y => ?_,fun x => ?_,fun x y z => ?_⟩,
      fun x y different => ?_⟩
    · exact congrArg₂ (· + ·) (reciprocalMetric.1.symmetric _ _) (discreteMetric.1.symmetric _ _)
    · simp only [d,reciprocalMetric.1.diagonal,discreteMetric.1.diagonal,zero_add]
    · unfold d
      linarith [reciprocalMetric.1.triangle (rank x) (rank y) (rank z),
        discreteMetric.1.triangle (tag x) (tag y) (tag z)]
    · by_cases index : rank x = rank y
      · exact add_pos_of_nonneg_of_pos (reciprocalMetric.1.nonnegative _ _)
          (discreteMetric.2 _ _ (fun same => different (unique x y index same)))
      · exact add_pos_of_pos_of_nonneg (reciprocalMetric.2 _ _ index)
          (discreteMetric.1.nonnegative _ _)
  refine ⟨d,valid,bot_unique ?_,fun m n => ?_⟩
  · intro U _ x member
    have isolated : IsOpen[DistanceTopology reciprocalDistance] {rank x} := by
      rw [reciprocalDiscrete]; trivial
    obtain ⟨r,positive,small⟩ := isolated (rank x) rfl
    refine ⟨min r 1,lt_min positive one_pos,fun y nearby => ?_⟩
    obtain ⟨near,below⟩ := lt_min_iff.1 nearby
    have index : rank y = rank x := small (rank y)
      (lt_of_le_of_lt (le_add_of_nonneg_right (discreteMetric.1.nonnegative _ _)) near)
    have same : tag y = tag x := by
      by_contra different
      have less : discreteDistance (tag y) (tag x) < 1 :=
        lt_of_le_of_lt (le_add_of_nonneg_left (reciprocalMetric.1.nonnegative _ _)) below
      simp [discreteDistance,different] at less
    rwa [unique y x index same]
  · simp [d,tag,inverse m,inverse n,discreteDistance]
abbrev ExtendReciprocalSequenceMetric := @problem_4_2_113_hint

theorem problem_4_2_113_b (X : Type*) [Infinite X] :
    ∃ d : X → X → ℝ, ∃ metric : IsMetric d, DistanceTopology d = ⊥ ∧
      ¬ @USemimetric X (asSpace metric.1) := by
  classical
  let points := Infinite.natEmbedding X
  obtain ⟨d,metric,discrete,isometric⟩ := problem_4_2_113_hint points
  refine ⟨d,metric,discrete,fun separated => ?_⟩
  letI : PseudoMetricSpace X := asSpace metric.1
  have closed (U : Set X) : IsClosed U := by
    apply isOpen_compl_iff.1
    have topology : (asSpace metric.1).toUniformSpace.toTopologicalSpace = ⊥ :=
      p035_l32.symm.trans discrete
    change IsOpen[(asSpace metric.1).toUniformSpace.toTopologicalSpace] Uᶜ
    rw [topology]; trivial
  let A := range (fun n : ℕ => points (2*n))
  let B := range (fun n : ℕ => points (2*n+1))
  have apart : Disjoint A B := by
    apply disjoint_left.2
    rintro _ ⟨m,rfl⟩ ⟨n,equal⟩
    have impossible := points.injective equal
    omega
  apply separated A B (closed _) (closed _) apart
  intro ε small
  obtain ⟨n,threshold⟩ := smallReciprocal small
  refine ⟨_,mem_range_self n,_,mem_range_self n,?_⟩
  change d (points (2*n)) (points (2*n+1)) < ε
  rw [isometric,reciprocalDistance,Real.dist_eq,
    abs_of_pos (sub_pos.2 (reciprocalDecreases (Nat.lt_succ_self _)))]
  exact (sub_lt_self _ (reciprocalPositive _)).trans_le
    ((reciprocalDecreases.antitone (show n ≤ 2*n by omega)).trans threshold.le)
abbrev DiscreteMetricWithVanishingCrossGap := problem_4_2_113_b

theorem problem_4_2_114 {M : Type*} [MetricSpace M] (e : Ioc (0:ℝ) 1 ≃ₜ M) :
    ¬ USemimetric M := by
  let a : ℕ → Ioc (0:ℝ) 1 := fun n => ⟨reciprocal (n+1),reciprocalPositive _,
    (reciprocalDecreases (Nat.zero_lt_succ n)).le.trans (by norm_num [reciprocal])⟩
  have close (n : ℕ) : ∃ b : Ioc (0:ℝ) 1, Irrational b.val ∧ b.val < (a n).val ∧
      dist (e (a n)) (e b) < reciprocal n := by
    obtain ⟨δ,positive,control⟩ := Metric.continuousAt_iff.1 (e.continuous.continuousAt (x := a n))
      (reciprocal n) (reciprocalPositive n)
    obtain ⟨b,irrational,above,below⟩ := exists_irrational_btwn
      (max_lt (a n).property.1 (sub_lt_self (a n).val positive))
    let y : Ioc (0:ℝ) 1 := ⟨b,(max_lt_iff.1 above).1,below.le.trans (a n).property.2⟩
    refine ⟨y,irrational,below,?_⟩
    rw [dist_comm]
    apply control
    change dist b (a n).val < δ
    rw [Real.dist_eq,abs_lt]
    constructor <;> linarith [(max_lt_iff.1 above).2]
  choose b irrational smaller near using close
  have limitA : Tendsto (fun n => (a n).val) atTop (𝓝 0) :=
    (show Tendsto reciprocal atTop (𝓝 0) from tendsto_one_div_add_atTop_nhds_zero_nat).comp
      (tendsto_add_atTop_nat 1)
  have limitB : Tendsto (fun n => (b n).val) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds limitA
      (fun n => (b n).property.1.le) (fun n => (smaller n).le)
  have closed (s : ℕ → Ioc (0:ℝ) 1) (limit : Tendsto (fun n => (s n).val) atTop (𝓝 0)) :
      IsClosed (e '' range s) := by
    apply e.isClosedMap
    have equal : range s = Subtype.val ⁻¹' insert (0:ℝ) (range (fun n => (s n).val)) := by
      ext x
      constructor
      · rintro ⟨n,rfl⟩; exact .inr ⟨n,rfl⟩
      · rintro (zero | ⟨n,equal⟩)
        · exact (x.property.1.ne' zero).elim
        · exact ⟨n,Subtype.ext equal⟩
    rw [equal]
    exact limit.isCompact_insert_range.isClosed.preimage continuous_subtype_val
  have apart : Disjoint (e '' range a) (e '' range b) := by
    apply disjoint_left.2
    rintro _ ⟨_,⟨m,rfl⟩,rfl⟩ ⟨_,⟨n,rfl⟩,same⟩
    apply (irrational n).ne_rat (1 / (((m+1 : ℕ) : ℚ)+1))
    rw [e.injective same]
    simp [a,reciprocal]
  intro separated
  apply separated _ _ (closed a limitA) (closed b limitB) apart
  intro ε positive
  obtain ⟨n,small⟩ := smallReciprocal positive
  exact ⟨_,⟨_,mem_range_self n,rfl⟩,_,⟨_,mem_range_self n,rfl⟩,(near n).trans small⟩
abbrev HalfOpenIntervalHasNoUMetric := @problem_4_2_114

end Wilansky.TopologyForAnalysis.Chapter04
