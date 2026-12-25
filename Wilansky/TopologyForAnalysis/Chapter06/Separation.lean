import Wilansky.TopologyForAnalysis.Chapter06.Continuity
import Wilansky.TopologyForAnalysis.Chapter06.RealTests
import Wilansky.TopologyForAnalysis.Chapter06.StripsAndChains
import Wilansky.TopologyForAnalysis.Chapter04.Hereditary

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter06
open Set Topology TopologicalSpace Function Chapter04
universe u
variable {X : Type u} {I : Type*} (family : I → TopologicalSpace X)

theorem theorem_6_7_1_t0 [Nonempty I] (each : ∀ i, @T0Space X (family i)) :
    @T0Space X (SupTopology family) := by
  letI := SupTopology family
  exact problem_4_1_4_a (iInf_le family (Classical.arbitrary I)) (each _)
abbrev SupPreservesKolmogorov := @theorem_6_7_1_t0
theorem theorem_6_7_1_t1 [Nonempty I] (each : ∀ i, @T1Space X (family i)) :
    @T1Space X (SupTopology family) :=
  t1Space_antitone (iInf_le family (Classical.arbitrary I)) (each _)
abbrev SupPreservesClosedPoints := @theorem_6_7_1_t1
theorem theorem_6_7_1_t2 [Nonempty I] (each : ∀ i, @T2Space X (family i)) :
    @T2Space X (SupTopology family) :=
  t2Space_antitone (iInf_le family (Classical.arbitrary I)) (each _)
abbrev SupPreservesHausdorff := @theorem_6_7_1_t2
theorem theorem_6_7_1_regular (each : ∀ i, @RegularSpace X (family i)) :
    @RegularSpace X (SupTopology family) := regularSpace_iInf each
abbrev SupPreservesRegularity := @theorem_6_7_1_regular
theorem theorem_6_7_1_t3 [Nonempty I] (each : ∀ i, @T3Space X (family i)) :
    @T3Space X (SupTopology family) :=
  @T3Space.mk X (SupTopology family)
    (theorem_6_7_1_t0 family (fun i => (each i).toT0Space))
    (theorem_6_7_1_regular family (fun i => (each i).toRegularSpace))
abbrev SupPreservesTThree := @theorem_6_7_1_t3
theorem theorem_6_7_1_cr (each : ∀ i, @CompletelyRegularSpace X (family i)) :
    @CompletelyRegularSpace X (SupTopology family) := completelyRegularSpace_iInf each
abbrev SupPreservesCompleteRegularity := @theorem_6_7_1_cr
theorem theorem_6_7_1_t35 [Nonempty I] (each : ∀ i, @T35Space X (family i)) :
    @T35Space X (SupTopology family) :=
  @T35Space.mk X (SupTopology family)
    (theorem_6_7_1_t0 family (fun i => (each i).toT0Space))
    (theorem_6_7_1_cr family (fun i => (each i).toCompletelyRegularSpace))
abbrev SupPreservesTychonoff := @theorem_6_7_1_t35

variable {A : I → Type*} [spaces : ∀ i, TopologicalSpace (A i)] (tests : ∀ i, X → A i)
theorem p134_l17 : ¬ @T0Space (ℝ × ℝ) vertical := by
  intro distinguished
  have sep := p115_l04 (Z := fun _ : Unit => ℝ) (fun _ => Prod.fst : Unit → ℝ × ℝ → ℝ)
    (by rw [p114_l42]; exact distinguished)
  obtain ⟨_,apart⟩ := sep (show ((0,0) : ℝ × ℝ) ≠ (0,1) by simp)
  exact apart rfl
abbrev VerticalStripsNotKolmogorov := p134_l17
theorem theorem_6_7_2_a [∀ i, RegularSpace (A i)] : @RegularSpace X (WeakFamily tests) :=
  regularSpace_iInf fun i => regularSpace_induced (tests i)
abbrev RegularWeakTopology := @theorem_6_7_2_a
theorem theorem_6_7_2_b [∀ i, CompletelyRegularSpace (A i)] :
    @CompletelyRegularSpace X (WeakFamily tests) :=
  completelyRegularSpace_iInf fun i => completelyRegularSpace_induced inferInstance (tests i)
abbrev CompletelyRegularWeakTopology := @theorem_6_7_2_b
theorem theorem_6_7_3_t2 [∀ i, T2Space (A i)] : T2Space (∀ i, A i) := inferInstance
abbrev ProductHausdorff := @theorem_6_7_3_t2
theorem theorem_6_7_3_regular [∀ i, RegularSpace (A i)] : RegularSpace (∀ i, A i) :=
  inferInstance
abbrev ProductRegular := @theorem_6_7_3_regular
theorem theorem_6_7_3_t3 [∀ i, T3Space (A i)] : T3Space (∀ i, A i) :=
  inferInstance
abbrev ProductTThree := @theorem_6_7_3_t3
theorem theorem_6_7_3_cr [∀ i, CompletelyRegularSpace (A i)] :
    CompletelyRegularSpace (∀ i, A i) :=
  theorem_6_7_2_b (A := A) (fun i => eval i)
abbrev ProductCompletelyRegular := @theorem_6_7_3_cr
theorem theorem_6_7_3_t35 [∀ i, T35Space (A i)] : T35Space (∀ i, A i) :=
  inferInstance
abbrev ProductTychonoff := @theorem_6_7_3_t35
theorem problem_6_7_1_a [∀ i, T0Space (A i)] : T0Space (∀ i, A i) := inferInstance
abbrev ProductKolmogorov := @problem_6_7_1_a
theorem problem_6_7_1_b [∀ i, T1Space (A i)] : T1Space (∀ i, A i) := inferInstance
abbrev ProductClosedPoints := @problem_6_7_1_b

theorem p131_l37 : (∃ f : ℝ → ℝ, Injective f ∧
    Continuous[rationalExtension,inferInstance] f) ∧
    ¬ ∃ g : ℝ → I → Icc (0:ℝ) 1, @IsEmbedding _ _ rationalExtension inferInstance g := by
  refine ⟨⟨id,injective_id,continuous_id_of_le inf_le_left⟩,?_⟩
  rintro ⟨g,embedding⟩
  apply p111_l42.2
  rw [embedding.isInducing.eq_induced]
  exact regularSpace_induced g
abbrev ContinuousSeparationInsufficientForEmbedding := @p131_l37
theorem problem_6_7_114 (i : I) :
    letI : TopologicalSpace X := SupTopology family
    letI : TopologicalSpace (I → X) := @Pi.topologicalSpace I (fun _ => X) family
    ∃ e : X ≃ₜ range (fun x : X => fun _ : I => x), ∀ v, e.symm v = v.val i := by
  let diagonalMap : X → I → X := fun x _ => x
  have induced : @IsInducing X (I → X) (SupTopology family)
      (@Pi.topologicalSpace I (fun _ => X) family) diagonalMap := by
    have identityFamily : (fun i => induced (id : X → X) (family i)) = family :=
      funext fun i => @induced_id X (family i)
    have diagonal := @inducing_iInf_to_pi I (fun _ => X) family X (fun _ => id)
    rw [identityFamily] at diagonal
    exact diagonal
  letI := SupTopology family
  letI : TopologicalSpace (I → X) := @Pi.topologicalSpace I (fun _ => X) family
  have embedding : @IsEmbedding X (I → X) (SupTopology family)
      (@Pi.topologicalSpace I (fun _ => X) family) diagonalMap :=
    ⟨induced,fun _ _ same => congrFun same i⟩
  refine ⟨embedding.toHomeomorph,?_⟩
  rintro ⟨_,x,rfl⟩
  exact embedding.toHomeomorph.symm_apply_apply x
abbrev SupAsProductDiagonal := @problem_6_7_114

def problem_6_7_115_def (P : Chapter04.SpaceProperty.{u}) :=
  ∀ (I : Type u) [Nonempty I] (A : I → Type u) [∀ i, TopologicalSpace (A i)],
    (∀ i, P (A i)) → P (∀ i, A i)
abbrev Productive := problem_6_7_115_def
def p138_l56 (P : Chapter04.SpaceProperty.{u}) :=
  ∀ (I : Type u) [Nonempty I] (X : Type u) (t : I → TopologicalSpace X),
    (∀ i, @P X (t i)) → @P X (SupTopology t)
abbrev SupStable := p138_l56
theorem problem_6_7_115 (P : Chapter04.SpaceProperty.{u}) (invariant : Chapter05.TopologicalInvariant P)
    (product : Productive P) (hereditary : Hereditary P) : SupStable P := by
  intro I inhabited X t each
  letI := SupTopology t
  let productTopology := @Pi.topologicalSpace I (fun _ => X) t
  have whole : @P (I → X) productTopology := @product I inhabited (fun _ => X) t each
  letI : TopologicalSpace (I → X) := productTopology
  obtain ⟨e,_⟩ := problem_6_7_114 t (Classical.choice inhabited)
  exact invariant e.symm (hereditary _ whole _)
abbrev ProductiveHereditaryImpliesSupStable := problem_6_7_115

end Wilansky.TopologyForAnalysis.Chapter06
