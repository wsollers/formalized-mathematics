import OSearcoid.MetricSpaces.Chapter10.Extensions
import OSearcoid.MetricSpaces.Chapter01.Norms
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Algebra.Module.TransferInstance

noncomputable section
namespace OSearcoid.MetricSpaces.Chapter10
open Chapter01 Set Function Metric UniformSpace
variable {X Y Z : Type*} [MetricSpace X] [MetricSpace Y] [MetricSpace Z]

def definition_10_12_1 (X Y : Type*) [MetricSpace X] [MetricSpace Y] : Prop :=
  CompleteSpace Y ∧ ∃ i : X → Y, Isometry i ∧ DenseRange i
abbrev IsCompletion := @definition_10_12_1

structure Profile (X : Type*) [MetricSpace X] where
  value : X → ℝ
  member : value ∈ pointFamily X ∪ p182_l03 X

def represent (x : X) : Profile X := ⟨PointFunction x,Or.inl ⟨x,rfl⟩⟩

theorem profileProperties (u : Profile X) : Pointlike u.value ∧ IsGLB (range u.value) 0 := by
  rcases u.member with actual | virtual
  · obtain ⟨valid,x,zero⟩ := (theorem_1_2_6 _).1.mp actual
    exact ⟨valid,profileLower valid (fun _ positive => ⟨x,zero.trans_lt positive⟩)⟩
  exact ⟨virtual.1,virtual.2.1⟩

theorem profileMetric (X : Type*) [MetricSpace X] :
    IsMetric (uniformGap (Profile.value (X := X))) := by
  rcases isEmpty_or_nonempty X with empty | inhabited
  · have impossible (u : Profile X) : False :=
      (smallValue (profileProperties u).2 zero_lt_one).elim (fun x _ => empty.false x)
    exact ⟨fun u => (impossible u).elim,fun u => (impossible u).elim,
      fun u => (impossible u).elim,fun u => (impossible u).elim⟩
  apply uniformMetric
  · rintro ⟨u,hu⟩ ⟨v,hv⟩ equal
    change u = v at equal
    subst v
    rfl
  exact fun u v => extensionBound ⟨u.value,(profileProperties u).1⟩ ⟨v.value,(profileProperties v).1⟩

instance : MetricSpace (Profile X) := (profileMetric X).toSpace

theorem p203_l12 [Nonempty X] :
    letI := (theorem_1_5_1 (X := X)).1.toSpace
    Isometry (fun u : Profile X => (⟨u.value,(profileProperties u).1⟩ : Extension X)) := by
  letI := (theorem_1_5_1 (X := X)).1.toSpace
  exact Isometry.of_dist_eq fun _ _ => rfl
abbrev CompletionProfilesEmbedInTheWholePointlikeSpace := @p203_l12

theorem p203_l27 (u : Profile X) (x : X) : dist u (represent x) = u.value x := by
  letI : Nonempty X := ⟨x⟩
  have valid := (profileProperties u).1
  change (⨆ a, |u.value a - dist x a|) = _
  apply le_antisymm
  · refine ciSup_le fun a => abs_le.mpr ?_
    constructor <;> linarith [(valid.2 a x).1,(valid.2 a x).2,dist_comm a x]
  have bound := le_ciSup (extensionBound ⟨u.value,valid⟩ (embedPoint x)) x
  change |u.value x - dist x x| ≤ ⨆ a, |u.value a - dist x a| at bound
  simpa only [dist_self,sub_zero,abs_of_nonneg (valid.1 x)] using bound
abbrev DistanceFromAProfileToAPointIsEvaluation := @p203_l27

theorem p181_l28 {u : X → ℝ} (virtual : definition_10_1_1 u) :
    ∃ v : Profile X, v ∉ range represent ∧ ∀ x, dist v (represent x) = u x := by
  refine ⟨⟨u,.inr virtual⟩,?_,fun x => p203_l27 _ x⟩
  rintro ⟨x,same⟩
  exact (p182_l04 virtual).2 ⟨x,congrArg Profile.value same⟩
abbrev MissingPointDistancesAreExactlyTheVirtualProfile := @p181_l28

theorem p203_l25 (X : Type*) [MetricSpace X] :
    Isometry (represent (X := X)) ∧ DenseRange (represent (X := X)) := by
  refine ⟨Isometry.of_dist_eq fun a b => p203_l27 (represent a) b,fun u =>
    Metric.mem_closure_iff.mpr fun ε positive => ?_⟩
  obtain ⟨x,small⟩ := smallValue (profileProperties u).2 positive
  exact ⟨_,mem_range_self x,(p203_l27 u x).trans_lt small⟩
abbrev ActualPointProfilesFormADenseIsometricCopy := p203_l25

theorem p203_l33 {α : Profile X → ℝ} (missing : definition_10_1_1 α) :
    definition_10_1_1 (α ∘ represent) := by
  have valid : Pointlike (α ∘ represent) := by
    refine ⟨fun x => missing.1.1 _,fun x y => ?_⟩
    rw [← (p203_l25 X).1.dist_eq x y]
    exact missing.1.2 _ _
  refine ⟨valid,profileLower valid ?_,fun ⟨x,zero⟩ => missing.2.2 ⟨represent x,zero⟩⟩
  intro ε positive
  obtain ⟨u,small⟩ := smallValue missing.2.1 (half_pos positive)
  obtain ⟨_,⟨x,rfl⟩,near⟩ := Metric.mem_closure_iff.mp ((p203_l25 X).2 u) _ (half_pos positive)
  exact ⟨x,by change α (represent x) < ε
              linarith [(missing.1.2 (represent x) u).1,dist_comm u (represent x)]⟩
abbrev VirtualProfileOnTheCompletionRestrictsToAVirtualProfile := @p203_l33

theorem p203_l38 {α : Profile X → ℝ} (missing : definition_10_1_1 α) :
    let v : Profile X := ⟨α ∘ represent,Or.inr (p203_l33 missing)⟩
    (∀ x, α v ≤ 2 * dist v (represent x)) ∧ α v = 0 := by
  let v : Profile X := ⟨α ∘ represent,Or.inr (p203_l33 missing)⟩
  have estimate (x : X) : α v ≤ 2 * dist v (represent x) := by
    have exactDistance : dist v (represent x) = α (represent x) := p203_l27 v x
    linarith [(missing.1.2 v (represent x)).1]
  refine ⟨estimate,le_antisymm ?_ (missing.1.1 v)⟩
  by_contra! positive
  obtain ⟨_,⟨x,rfl⟩,near⟩ := Metric.mem_closure_iff.mp ((p203_l25 X).2 v) _ (half_pos positive)
  linarith [estimate x]
abbrev TheRestrictedProfileWouldRealizeTheMissingZero := @p203_l38

theorem theorem_10_12_2 (X : Type*) [MetricSpace X] :
    definition_10_12_1 X (Profile X) := by
  refine ⟨(theorem_10_2_1_i _).mpr (eq_empty_iff_forall_notMem.mpr fun α missing =>
    missing.2.2 ⟨_,(p203_l38 missing).2⟩),represent,p203_l25 X⟩
abbrev ActualAndVirtualProfilesWithSupremumDistanceCompleteTheSpace := theorem_10_12_2

def tagProfile : X ⊕ (p182_l03 X) → Profile X
  | .inl x => represent x
  | .inr u => ⟨u.val,Or.inr u.property⟩

theorem tagBijection : Bijective (tagProfile (X := X)) := by
  constructor
  · rintro (x|u) (y|v) same
    · exact congrArg Sum.inl ((p203_l25 X).1.injective same)
    · exact ((p182_l04 v.property).2 ⟨x,congrArg Profile.value same⟩).elim
    · exact ((p182_l04 u.property).2 ⟨y,congrArg Profile.value same.symm⟩).elim
    exact congrArg Sum.inr (Subtype.ext (congrArg Profile.value same))
  rintro ⟨u,actual|missing⟩
  · obtain ⟨x,rfl⟩ := actual
    exact ⟨.inl x,rfl⟩
  exact ⟨.inr ⟨u,missing⟩,rfl⟩

abbrev taggedMetric (X : Type*) [MetricSpace X] : MetricSpace (X ⊕ (p182_l03 X)) :=
  MetricSpace.induced tagProfile tagBijection.1 inferInstance

theorem note_10_12_3 (X : Type*) [MetricSpace X] :
    letI := taggedMetric X
    letI := (taggedMetric X).toUniformSpace
    letI := (taggedMetric X).toUniformSpace.toTopologicalSpace
    CompleteSpace (X ⊕ (p182_l03 X)) ∧
      Isometry (Sum.inl : X → X ⊕ (p182_l03 X)) ∧ DenseRange (Sum.inl : X → X ⊕ (p182_l03 X)) := by
  letI := taggedMetric X
  letI := (taggedMetric X).toUniformSpace
  letI := (taggedMetric X).toUniformSpace.toTopologicalSpace
  let identify : (X ⊕ (p182_l03 X)) ≃ᵢ Profile X :=
    { toEquiv := Equiv.ofBijective tagProfile tagBijection
      isometry_toFun := MetricSpace.isometry_induced tagProfile tagBijection.1 }
  refine ⟨identify.completeSpace_iff.mpr (theorem_10_12_2 X).1,
    fun x y => (p203_l25 X).1 x y,fun u => Metric.mem_closure_iff.mpr fun ε positive => ?_⟩
  obtain ⟨_,⟨x,rfl⟩,near⟩ := Metric.mem_closure_iff.mp ((p203_l25 X).2 (identify u)) ε positive
  exact ⟨_,mem_range_self x,near⟩
abbrev AdjoiningOnlyTheMissingProfilesByADisjointSum := note_10_12_3

theorem example_10_12_4 {S : Set X} (dense : Dense S) {f : S → Y} (uniform : UniformContinuous f) :
    letI := taggedMetric Y
    letI := (taggedMetric Y).toUniformSpace
    ∃ g : X → Y ⊕ (p182_l03 Y), UniformContinuous g ∧ ∀ s : S, g s.val = Sum.inl (f s) := by
  letI := taggedMetric Y
  letI := (taggedMetric Y).toUniformSpace
  letI := (note_10_12_3 Y).1
  exact extendAlong isometry_subtype_coe dense.denseRange_val
    ((note_10_12_3 Y).2.1.uniformContinuous.comp uniform)
abbrev UniformExtensionIntoTheCompletedCodomain := @example_10_12_4

theorem theorem_10_12_5 [CompleteSpace Y] [CompleteSpace Z] {i : X → Y} {j : X → Z}
    (first : Isometry i) (firstDense : DenseRange i) (second : Isometry j) (secondDense : DenseRange j) :
    ∃ e : Y ≃ᵢ Z, (∀ x, e (i x) = j x) ∧ e '' range i = range j := by
  obtain ⟨g,regular,agrees⟩ := extendAlong first firstDense second.uniformContinuous
  have copy := denseIsometry first firstDense second regular.continuous agrees
  have covers : range j ⊆ range g := by
    rintro _ ⟨x,rfl⟩
    exact ⟨i x,agrees x⟩
  have onto : Surjective g := fun z => closure_minimal covers
    copy.isClosedEmbedding.isClosed_range (secondDense z)
  let e : Y ≃ᵢ Z := { toEquiv := Equiv.ofBijective g ⟨copy.injective,onto⟩, isometry_toFun := copy }
  exact ⟨e,agrees,by rw [← range_comp,show (e ∘ i) = j from funext agrees]⟩
abbrev CompletionsAreIsometricOverTheOriginalSpace := @theorem_10_12_5

theorem exercise_10_15 (K : Type*) [NormedField K] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace K E] [CompleteSpace Y] {i : E → Y} (copy : Isometry i) (dense : DenseRange i) :
    ∃ group : AddCommGroup Y, ∃ scalars : Module K Y, ∃ length : Y → ℝ,
      IsNorm K length ∧ (∀ x y, dist x y = length (x-y)) ∧ (∀ x, length (i x) = ‖x‖) ∧
      (∀ x y, i (x+y) = i x + i y) ∧ (∀ (c : K) x, i (c • x) = c • i x) := by
  obtain ⟨e,agrees,_⟩ := theorem_10_12_5 copy dense
    (Completion.coe_isometry (α := E)) Completion.denseRange_coe
  letI := e.toEquiv.addCommGroup
  letI := Equiv.module K e.toEquiv
  let linear : Y ≃ₗ[K] Completion E := Equiv.linearEquiv K e.toEquiv
  have send (x : E) : linear (i x) = (x : Completion E) := agrees x
  refine ⟨inferInstance,inferInstance,fun x => ‖linear x‖,?_,?_,?_,?_,?_⟩
  · exact ⟨fun x => norm_nonneg _,fun x => by simp,fun c x => by rw [map_smul,norm_smul],
      fun x y => by rw [map_add]; exact norm_add_le _ _⟩
  · intro x y
    change dist x y = ‖linear (x - y)‖
    rw [map_sub,← dist_eq_norm]
    exact (e.isometry.dist_eq x y).symm
  · intro x
    change ‖linear (i x)‖ = ‖x‖
    rw [send,Completion.norm_coe]
  · intro x y; apply linear.injective; rw [map_add,send,send,send,Completion.coe_add]
  intro c x
  apply linear.injective
  rw [map_smul,send,send,Completion.coe_smul]
abbrev EveryMetricCompletionInheritsAnExtendingLinearNorm := @exercise_10_15

end OSearcoid.MetricSpaces.Chapter10
