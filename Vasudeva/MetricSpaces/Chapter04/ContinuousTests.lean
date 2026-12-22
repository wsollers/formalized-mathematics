import Vasudeva.MetricSpaces.Chapter04.Separations

noncomputable section
namespace Vasudeva.MetricSpaces.Chapter04
open Set Function
variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]

theorem theorem_4_1_4 {S : Set ℝ} (inhabited : S.Nonempty) :
    IsConnected S ↔ S.OrdConnected :=
  ⟨fun connected => connected.isPreconnected.ordConnected,
    fun interval => ⟨inhabited, interval.isPreconnected⟩⟩
abbrev RealConnectedIffInterval := @theorem_4_1_4

-- The two independent endpoint choices give the nine interval shapes.
theorem p165_l14 {S : Set ℝ} (connected : IsConnected S) :
    ∃ L U : Set ℝ, S = L ∩ U ∧
      (L = univ ∨ ∃ a, L = Ioi a ∨ L = Ici a) ∧
      (U = univ ∨ ∃ b, U = Iio b ∨ U = Iic b) := by
  let L := {x : ℝ | ∃ y ∈ S, y ≤ x}
  let U := {x : ℝ | ∃ y ∈ S, x ≤ y}
  refine ⟨L, U, ?_, ?_, ?_⟩
  · ext x
    constructor
    · exact fun member => ⟨⟨x, member, le_rfl⟩, ⟨x, member, le_rfl⟩⟩
    · rintro ⟨⟨_, left, lower⟩, ⟨_, right, upper⟩⟩
      exact connected.Icc_subset left right ⟨lower, upper⟩
  · by_cases bounded : BddBelow S
    · refine .inr ⟨sInf S, ?_⟩
      by_cases attained : sInf S ∈ S
      · right; ext x
        exact ⟨fun ⟨_, member, bound⟩ => (csInf_le bounded member).trans bound,
          fun bound => ⟨_, attained, bound⟩⟩
      left; ext x
      constructor
      · rintro ⟨y, member, bound⟩
        exact lt_of_lt_of_le ((csInf_le bounded member).lt_of_ne
          (fun eq => attained (eq.symm ▸ member))) bound
      · intro above
        obtain ⟨y, member, smaller⟩ := exists_lt_of_csInf_lt connected.nonempty above
        exact ⟨y, member, smaller.le⟩
    left; apply eq_univ_of_forall; intro x
    obtain ⟨y, member, smaller⟩ := not_bddBelow_iff.mp bounded x
    exact ⟨y, member, smaller.le⟩
  · by_cases bounded : BddAbove S
    · refine .inr ⟨sSup S, ?_⟩
      by_cases attained : sSup S ∈ S
      · right; ext x
        exact ⟨fun ⟨_, member, bound⟩ => bound.trans (le_csSup bounded member),
          fun bound => ⟨_, attained, bound⟩⟩
      left; ext x
      constructor
      · rintro ⟨y, member, bound⟩
        exact lt_of_le_of_lt bound ((le_csSup bounded member).lt_of_ne
          (fun eq => attained (eq ▸ member)))
      · intro below
        obtain ⟨y, member, larger⟩ := exists_lt_of_lt_csSup connected.nonempty below
        exact ⟨y, member, larger.le⟩
    left; apply eq_univ_of_forall; intro x
    obtain ⟨y, member, larger⟩ := not_bddAbove_iff.mp bounded x
    exact ⟨y, member, larger.le⟩
abbrev IntervalEndpointChoices := @p165_l14

theorem p163_l04 {S : Set ℝ} (interval : S.OrdConnected) :
    ¬∃ U V : Set S, U.Nonempty ∧ V.Nonempty ∧ U ∪ V = univ ∧
      Disjoint U V ∧ IsOpen U ∧ IsOpen V := by
  rintro ⟨U, V, left, right, cover, apart, opened, other⟩
  letI : PreconnectedSpace S := isPreconnected_iff_preconnectedSpace.mp interval.isPreconnected
  obtain ⟨_, inLeft, inRight⟩ := nonempty_inter opened other cover left right
  exact disjoint_left.mp apart inLeft inRight
abbrev NoRelativeOpenIntervalPartition := @p163_l04

theorem remark_4_1_5 : ConnectedSpace ℝ ∧ ∀ S : Set ℝ, IsClopen S ↔ S = ∅ ∨ S = univ :=
  ⟨inferInstance, fun _ => isClopen_iff⟩
abbrev RealClopenDichotomy := remark_4_1_5

theorem p166_l04 : Chapter01.definition_1_2_1 (Chapter01.discrete : Bool → Bool → ℝ) ∧
    ∀ S : Set Bool, IsOpen S := ⟨Chapter01.example_1_2_2_v Bool, isOpen_discrete⟩
abbrev DiscreteTwoPointSpace := p166_l04

theorem p166_l21 (S : Set Bool) :
    IsOpen S ∧ (S = ∅ ∨ S = {false} ∨ S = {true} ∨ S = univ) := by
  refine ⟨isOpen_discrete _, ?_⟩
  by_cases zero : false ∈ S <;> by_cases one : true ∈ S
  · exact .inr (.inr (.inr (eq_univ_of_forall fun b => by cases b <;> assumption)))
  · right; left; ext b; cases b <;> simp [zero, one]
  · right; right; left; ext b; cases b <;> simp [zero, one]
  · left; ext b; cases b <;> simp [zero, one]
abbrev BinaryOpenSets := p166_l21

theorem p166_l13 {A B : Set X} (parts : Separation A B) :
    Continuous B.boolIndicator ∧ Surjective B.boolIndicator ∧
      B.boolIndicator ⁻¹' {false} = A ∧ B.boolIndicator ⁻¹' {true} = B := by
  have complement : Bᶜ = A := by
    ext x
    have covered : x ∈ A ∪ B := by rw [parts.2.2.1]; trivial
    exact ⟨covered.resolve_right, fun member => disjoint_left.mp parts.disjoint member⟩
  refine ⟨(continuous_boolIndicator_iff_isClopen B).mpr parts.symm.clopen, ?_,
    (preimage_boolIndicator_false B).trans complement, preimage_boolIndicator_true B⟩
  intro bit
  cases bit
  · obtain ⟨x, left⟩ := parts.1
    exact ⟨x, (B.notMem_iff_boolIndicator x).mp (disjoint_left.mp parts.disjoint left)⟩
  · obtain ⟨y, right⟩ := parts.2.1
    exact ⟨y, (B.mem_iff_boolIndicator y).mp right⟩
abbrev BinaryMapOfSeparation := @p166_l13

theorem theorem_4_1_6 (X : Type*) [MetricSpace X] :
    Disconnected X ↔ ∃ f : X → Bool, Continuous f ∧ Surjective f := by
  constructor
  · rintro ⟨A, B, parts⟩
    exact ⟨B.boolIndicator, (p166_l13 parts).1, (p166_l13 parts).2.1⟩
  rintro ⟨f, continuous, onto⟩
  apply (theorem_4_1_3_iv_corrected X).mpr
  obtain ⟨x, zero⟩ := onto false
  obtain ⟨y, one⟩ := onto true
  refine ⟨f ⁻¹' {true}, ⟨y, one⟩, ?_, (isClopen_discrete _).preimage continuous⟩
  intro full
  have impossible : x ∈ f ⁻¹' {true} := by rw [full]; trivial
  simp [zero] at impossible
abbrev BinarySurjectionTest := @theorem_4_1_6

theorem corollary_4_1_7 (X : Type*) [MetricSpace X] [Nonempty X] :
    ConnectedSpace X ↔ ∀ f : X → Bool, Continuous f →
      (∀ x, f x = false) ∨ (∀ x, f x = true) := by
  rw [p164_l02, theorem_4_1_6]
  constructor
  · intro noMap f continuous
    by_cases hasOne : ∃ x, f x = true
    · right; intro x
      cases value : f x with
      | true => rfl
      | false => exact (noMap ⟨f, continuous, fun b => by
          cases b
          · exact ⟨x, value⟩
          · exact hasOne⟩).elim
    left; intro x
    cases value : f x with
    | false => rfl
    | true => exact (hasOne ⟨x, value⟩).elim
  rintro constant ⟨f, continuous, onto⟩
  rcases constant f continuous with zeros | ones
  · obtain ⟨x, value⟩ := onto true
    simp [zeros] at value
  · obtain ⟨x, value⟩ := onto false
    simp [ones] at value
abbrev BinaryConstancyTest := @corollary_4_1_7

theorem theorem_4_1_8 [ConnectedSpace X] {f : X → Y} (continuous : Continuous f) :
    IsConnected (range f) := isConnected_range continuous
abbrev ConnectedContinuousRange := @theorem_4_1_8

theorem theorem_4_1_9 {a b y : ℝ} {f : ℝ → ℝ} (ordered : a ≤ b)
    (continuous : ContinuousOn f (Icc a b))
    (between : y ∈ Icc (f a) (f b) ∨ y ∈ Icc (f b) (f a)) :
    ∃ x ∈ Icc a b, f x = y :=
  between.elim (fun value => intermediate_value_Icc ordered continuous value)
    (fun value => intermediate_value_Icc' ordered continuous value)
abbrev ClosedIntervalIntermediateValue := @theorem_4_1_9

theorem theorem_4_1_10 [Nonempty X]
    (intermediate : ∀ f : X → ℝ, Continuous f → (range f).OrdConnected) :
    ConnectedSpace X := by
  rw [p164_l02, theorem_4_1_6]
  rintro ⟨f, continuous, onto⟩
  let code : Bool → ℝ := fun bit => if bit then 1 else 0
  obtain ⟨x, zero⟩ := onto false
  obtain ⟨y, one⟩ := onto true
  have interval := intermediate (code ∘ f) ((continuous_of_discreteTopology (f := code)).comp continuous)
  have left : (0 : ℝ) ∈ range (code ∘ f) := ⟨x, by simp [code, zero]⟩
  have right : (1 : ℝ) ∈ range (code ∘ f) := ⟨y, by simp [code, one]⟩
  obtain ⟨z, impossible⟩ := interval.out left right (show (1/2 : ℝ) ∈ Icc 0 1 by norm_num)
  cases value : f z <;> norm_num [code, value] at impossible
abbrev RealIntermediateValueTest := @theorem_4_1_10

theorem theorem_4_1_11 {f : ℝ → ℝ} (continuous : ContinuousOn f (Icc (-1) 1))
    (selfMap : MapsTo f (Icc (-1) 1) (Icc (-1) 1)) :
    ∃ x ∈ Icc (-1 : ℝ) 1, f x = x := by
  have ordered : (-1 : ℝ) ≤ 1 := by norm_num
  obtain ⟨x, member, difference⟩ := theorem_4_1_9 (y := 0) ordered
    (continuous.sub continuousOn_id) (.inr ⟨sub_nonpos.mpr (selfMap (right_mem_Icc.mpr ordered)).2,
      sub_nonneg.mpr (selfMap (left_mem_Icc.mpr ordered)).1⟩)
  exact ⟨x, member, sub_eq_zero.mp difference⟩
abbrev UnitSegmentFixedPoint := @theorem_4_1_11

theorem p167_l31 {f : ℝ → ℝ} (continuous : ContinuousOn f (Icc (-1) 1))
    (left : -1 < f (-1)) (right : f 1 < 1) :
    ∃ x ∈ Ioo (-1 : ℝ) 1, f x = x := by
  have crosses : (0 : ℝ) ∈ Ioo (f 1 - 1) (f (-1) - (-1)) :=
    ⟨sub_neg.mpr right, sub_pos.mpr left⟩
  obtain ⟨x, inside, zero⟩ := intermediate_value_Ioo' (by norm_num : (-1 : ℝ) ≤ 1)
    (continuous.sub continuousOn_id) crosses
  exact ⟨x, inside, sub_eq_zero.mp zero⟩
abbrev InteriorFixedPointFromEndpointSigns := @p167_l31

theorem remark_4_1_12_i_half :
    ContinuousOn (fun t : ℝ => (t+1)/2) (Ico (-1) 1) ∧
      ∀ t ∈ Ico (-1 : ℝ) 1, (t+1)/2 ∈ Ico (-1 : ℝ) 1 ∧ (t+1)/2 ≠ t := by
  refine ⟨by fun_prop, ?_⟩
  rintro t ⟨lower, upper⟩
  exact ⟨⟨by linarith, by linarith⟩, by linarith⟩
abbrev HalfOpenFixedPointFailure := remark_4_1_12_i_half

theorem remark_4_1_12_i_ray :
    ContinuousOn (fun t : ℝ => t+1) (Ici (-1)) ∧
      ∀ t ∈ Ici (-1 : ℝ), t+1 ∈ Ici (-1 : ℝ) ∧ t+1 ≠ t := by
  refine ⟨by fun_prop, fun t lower => ?_⟩
  simp only [mem_Ici] at *
  exact ⟨by linarith, by linarith⟩
abbrev RayFixedPointFailure := remark_4_1_12_i_ray

end Vasudeva.MetricSpaces.Chapter04
