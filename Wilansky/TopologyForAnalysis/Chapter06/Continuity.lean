import Wilansky.TopologyForAnalysis.Chapter06.Quotients
import Wilansky.TopologyForAnalysis.Chapter04.Continuity
import Wilansky.TopologyForAnalysis.Chapter05.Connectedness
import Mathlib.Topology.Connected.Basic

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter06
open Set Function Topology Filter TopologicalSpace
universe u
variable {X Y Z : Type u} {I : Type*} [source : TopologicalSpace X]
  [target : TopologicalSpace Y] [TopologicalSpace Z] {A : I → Type*}
  [spaces : ∀ i, TopologicalSpace (A i)]
theorem theorem_6_6_1_i (relation : Setoid X) (f : ClassSpace relation → Y) :
    Continuous f ↔ Continuous (f ∘ ClassProjection relation) :=
  theorem_6_5_4 (p125_l13 relation) f
abbrev ContinuityOutOfClassSpace := @theorem_6_6_1_i
theorem theorem_6_6_1_ii (family : I → TopologicalSpace Y) (f : X → Y) :
    Continuous[source,SupTopology family] f ↔ ∀ i, Continuous[source,family i] f :=
  continuous_iInf_rng
abbrev ContinuityIntoSup := @theorem_6_6_1_ii
theorem p130_l11 (g : Y → Z) (f : X → Y) :
    Continuous[source,WeakBy g] f ↔ Continuous (g ∘ f) := continuous_induced_rng
abbrev ContinuityIntoOneWeakTopology := @p130_l11
theorem theorem_6_6_1_iii (tests : ∀ i, Y → A i) (f : X → Y) :
    Continuous[source,WeakFamily tests] f ↔ ∀ i, Continuous (tests i ∘ f) :=
  continuous_iInf_rng.trans (forall_congr' fun _ => continuous_induced_rng)
abbrev ContinuityIntoWeakFamily := @theorem_6_6_1_iii
theorem theorem_6_6_1_iv (f : X → ∀ i, A i) :
    Continuous f ↔ ∀ i, Continuous (eval i ∘ f) := continuous_pi_iff
abbrev ContinuityIntoProduct := @theorem_6_6_1_iv

def example_6_6_1_def (f : X × Y → Z) (x : X) (y : Y) :=
  Continuous (fun a => f (a,y)) ∧ Continuous (fun b => f (x,b))
abbrev SeparateContinuity := @example_6_6_1_def
abbrev p130_l26 (f : X × Y → Z) := Continuous f
abbrev JointContinuity := @p130_l26
def ratio (p : ℝ × ℝ) := p.1*p.2 / (p.1^2+p.2^2)
theorem example_6_6_1_a : ∀ x y, SeparateContinuity ratio x y := by
  have one (y : ℝ) : Continuous (fun x => ratio (x,y)) := by
    by_cases zero : y = 0
    · simp [ratio,zero,continuous_const]
    change Continuous (fun x : ℝ => x*y / (x^2+y^2))
    have constantSquare : Continuous (fun _ : ℝ => y^2) := continuous_const
    exact (continuous_id.mul continuous_const).div
      ((continuous_id.pow 2).add constantSquare) (fun x => by positivity)
  intro x y
  refine ⟨one y,?_⟩
  simpa only [ratio,mul_comm x,add_comm (x^2)] using one x
abbrev RatioSeparatelyContinuous := example_6_6_1_a
theorem example_6_6_1_b : ¬ ContinuousAt ratio (0,0) := by
  intro regular
  have inherited : ContinuousAt (fun t : ℝ => ratio (t,t)) 0 :=
    regular.comp (f := fun t : ℝ => (t,t)) (x := 0) (continuous_id.prodMk continuous_id).continuousAt
  have diagonal : (fun t => ratio (t,t)) =ᶠ[𝓝[≠] (0:ℝ)] (fun _ => (1:ℝ)/2) := by
    filter_upwards [self_mem_nhdsWithin] with t off
    have diff : t ≠ 0 := off
    unfold ratio
    dsimp
    field_simp
    ring
  have wrong : ratio (0,0) = (1:ℝ)/2 :=
    tendsto_nhds_unique (Tendsto.congr' diagonal inherited.continuousWithinAt) tendsto_const_nhds
  norm_num [ratio] at wrong
abbrev RatioFailsJointContinuity := example_6_6_1_b
theorem example_6_6_1_c (f : X × Y → Z) : Continuous f ↔
    ∀ (D : Type u) [Preorder D] [IsDirectedOrder D] [Nonempty D]
      (a : D → X) (b : D → Y) (x : X) (y : Y),
      Tendsto a atTop (𝓝 x) → Tendsto b atTop (𝓝 y) →
      Tendsto (fun i => f (a i,b i)) atTop (𝓝 (f (x,y))) := by
  constructor
  · intro regular D _ _ _ a b x y left right
    exact (regular.tendsto _).comp (left.prodMk_nhds right)
  intro preserves
  apply continuous_iff_continuousAt.mpr
  rintro ⟨x,y⟩
  have criteria := Chapter04.theorem_4_2_2 (f := f) (x := (x,y))
  apply (criteria.1.trans criteria.2).mpr
  intro D _ _ _ pair limit
  exact preserves D (Prod.fst ∘ pair) (Prod.snd ∘ pair) x y limit.fst_nhds limit.snd_nhds
abbrev JointContinuityByPairedNets := @example_6_6_1_c
theorem example_6_6_2 (M : Type*) [PseudoMetricSpace M] :
    Continuous (fun p : M × M => dist p.1 p.2) := continuous_fst.dist continuous_snd
abbrev SemimetricJointlyContinuous := example_6_6_2
structure example_6_6_3_def (X : Type*) where
  basePoint : X
abbrev PointedCarrier := example_6_6_3_def
def p130_l54 (points : ∀ i, PointedCarrier (A i)) : PointedCarrier (∀ i, A i) :=
  ⟨fun i => (points i).basePoint⟩
abbrev ProductBasePoint := @p130_l54
abbrev p130_l56 [DecidableEq I] (base : ∀ i, A i) (i : I) := update base i
abbrev Axis := @p130_l56
theorem p130_l57 [DecidableEq I] (base : ∀ i, A i) (i : I) :
    LeftInverse (eval i) (Axis base i) := fun _ => update_self ..
abbrev ProjectionRecoversAxis := @p130_l57
theorem example_6_6_3 [DecidableEq I] (base : ∀ i, A i) (i : I) :
    IsEmbedding (Axis base i) :=
  IsEmbedding.of_leftInverse (p130_l57 base i) (continuous_apply i)
    (continuous_const.update i continuous_id)
abbrev AxisEmbedding := @example_6_6_3
theorem theorem_6_6_2 (tests : ∀ i, X → A i) (distinct : SeparatingTests tests) :
    @IsEmbedding _ _ (WeakFamily tests) Pi.topologicalSpace (fun x i => tests i x) := by
  letI := WeakFamily tests
  refine ⟨inducing_iInf_to_pi tests,fun x y same => ?_⟩
  by_contra different
  obtain ⟨i,apart⟩ := distinct different
  exact apart (congrFun same i)
abbrev WeakFamilyEvaluationEmbedding := @theorem_6_6_2
theorem theorem_6_6_3 [∀ i, PreconnectedSpace (A i)] : PreconnectedSpace (∀ i, A i) :=
  inferInstance
abbrev ProductPreconnected := @theorem_6_6_3
theorem p131_l49 [Finite I] [∀ i, PreconnectedSpace (A i)] :
    PreconnectedSpace (∀ i, A i) := theorem_6_6_3
abbrev FiniteProductPreconnected := @p131_l49
theorem problem_6_6_1 [DecidableEq I] [∀ i, T1Space (A i)] (base : ∀ i, A i) (i : I) :
    IsClosedEmbedding (Axis base i) := isClosedEmbedding_update base i
abbrev AxisClosedEmbedding := @problem_6_6_1
theorem problem_6_6_2 :
    ¬ IsClosed[@instTopologicalSpaceProd ℝ ℝ inferInstance ⊤] {p | p.2 = 0} := by
  intro closed
  have singleton : IsClosed[⊤] ({0} : Set ℝ) :=
    (@problem_6_5_4 (ℝ × ℝ) ℝ (@instTopologicalSpaceProd ℝ ℝ inferInstance ⊤) ⊤ Prod.snd
      (@isQuotientMap_snd ℝ ℝ inferInstance ⊤ inferInstance) {0}).mpr closed
  have opened := @IsClosed.isOpen_compl ℝ ⊤ {0} singleton
  rcases (isOpen_top_iff _).mp opened with empty | full
  · have member : (1:ℝ) ∈ ({0}ᶜ : Set ℝ) := one_ne_zero
    rw [empty] at member
    exact member
  exact (show (0:ℝ) ∈ ({0}ᶜ : Set ℝ) by rw [full]; trivial) rfl
abbrev NonclosedIndiscreteAxis := problem_6_6_2
theorem problem_6_6_3 (base : ∀ i, A i) (i : I) :
    ∃ S : Set (∀ i, A i), Chapter04.Retract S ∧ Nonempty (S ≃ₜ A i) := by
  classical
  exact Chapter04.problem_4_2_32.mpr ⟨eval i,Axis base i,continuous_apply i,
    (example_6_6_3 base i).continuous,p130_l57 base i⟩
abbrev FactorRetract := @problem_6_6_3
theorem problem_6_6_4 {f : X × Y → Z} (joint : JointContinuity f) (x : X) (y : Y) :
    SeparateContinuity f x y :=
  ⟨joint.comp (continuous_id.prodMk continuous_const),joint.comp (continuous_const.prodMk continuous_id)⟩
abbrev JointImpliesSeparate := @problem_6_6_4
theorem problem_6_6_201 (t : TopologicalSpace (∀ i, A i))
    (test : ∀ u : TopologicalSpace (∀ i, A i), Continuous[u,t] id ↔
      ∀ i, Continuous[u,spaces i] (eval i : (∀ i, A i) → A i)) :
    t = Pi.topologicalSpace := by
  apply le_antisymm
  · exact le_iInf fun i => continuous_iff_le_induced.mp ((test t).mp continuous_id i)
  exact continuous_id_iff_le.mp ((test Pi.topologicalSpace).mpr (fun i => continuous_apply i))
abbrev ProductDeterminedByCoordinateTests := @problem_6_6_201

end Wilansky.TopologyForAnalysis.Chapter06
