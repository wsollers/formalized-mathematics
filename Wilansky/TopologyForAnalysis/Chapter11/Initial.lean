import Wilansky.TopologyForAnalysis.Chapter11.Extension
import Wilansky.TopologyForAnalysis.Chapter06.RealTests
import Mathlib.Topology.UniformSpace.OfCompactT2
import Mathlib.Topology.UniformSpace.Pi

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter11
open Set Filter Topology UniformSpace Chapter03
open scoped Uniformity SetRel
variable {ι X Y : Type*} {Z : ι → Type*} [structures : ∀ i, UniformSpace (Z i)]

def p240_l14 (family : ι → UniformSpace X) := ⨅ i, family i
abbrev SupUniformity := @p240_l14 -- 240:3-15
theorem p240_l15 (family : ι → UniformSpace X) (U : SetRel X X) :
    U ∈ 𝓤[SupUniformity family] ↔
      ∃ I : Set ι, I.Finite ∧ ∃ V : I → SetRel X X,
        (∀ i : I, V i ∈ 𝓤[family i.val]) ∧ U = ⋂ i, V i := by
  rw [SupUniformity,p240_l14,iInf_uniformity,Filter.mem_iInf]
abbrev ExactFiniteIntersectionDescription := @p240_l15 -- 240:5-15 Filter.mem_iInf

theorem theorem_11_4_1 (family : ι → UniformSpace X) :
    (SupUniformity family).toTopologicalSpace = ⨅ i, (family i).toTopologicalSpace :=
  toTopologicalSpace_iInf
abbrev SupUniformityTopology := @theorem_11_4_1 -- 240:16-30 =UniformSpace.toTopologicalSpace_iInf
theorem theorem_11_4_2_a (family : ι → UniformSpace X) {B : Set (Set X)} (base : IsFilterBase B) :
    @p233_l09 X (SupUniformity family) B base ↔ ∀ i, @p233_l09 X (family i) B base := by
  haveI := baseProper base
  simp only [p233_l16,SupUniformity,p240_l14,cauchy_iInf_uniformSpace']
abbrev CauchyBaseInSup := @theorem_11_4_2_a -- 240:31-47 cauchy_iInf_uniformSpace'
theorem theorem_11_4_2_b (family : ι → UniformSpace X)
    {A : Type*} [Preorder A] [Nonempty A] [IsDirectedOrder A] (net : A → X) :
    @p237_l35 X (SupUniformity family) A _ net ↔ ∀ i, @p237_l35 X (family i) A _ net := by
  simp only [problem_11_3_14]
  exact cauchy_iInf_uniformSpace' (u := family) (l := map net atTop)
abbrev CauchyNetInSup := @theorem_11_4_2_b -- 240:37-39 cauchy_iInf_uniformSpace'

abbrev p240_l51 [u : UniformSpace Y] (f : X → Y) := u.comap f
abbrev WeakUniformity := @p240_l51 -- 240:48-59 =UniformSpace.comap
private theorem weakUniformity_id [u : UniformSpace X] : WeakUniformity (id : X → X) = u :=
  congrFun uniformSpace_comap_id u
theorem p240_l54 [UniformSpace Y] (f : X → Y) :
    𝓤[WeakUniformity f].HasBasis (fun V : SetRel Y Y => V ∈ 𝓤 Y ∧ V.IsSymm)
      (fun V => Prod.map f f ⁻¹' V) :=
  UniformSpace.hasBasis_symmetric.comap _
abbrev SymmetricPullbackBasis := @p240_l54 -- 240:53-59 UniformSpace.hasBasis_symmetric
theorem p240_l60 [v : UniformSpace Y] (f : X → Y) : UniformContinuous[WeakUniformity f,v] f :=
  uniformContinuous_comap
abbrev UniformForOwnWeakStructure := @p240_l60 -- 240:60-241:8 =uniformContinuous_comap
theorem p241_l08 [u : UniformSpace X] [UniformSpace Y] (f : X → Y) :
    UniformContinuous f ↔ u ≤ WeakUniformity f := uniformContinuous_iff_le_comap
abbrev SingleTestMinimality := @p241_l08 -- 241:8-11 =uniformContinuous_iff_le_comap

def p241_l14 (tests : ∀ i, X → Z i) := ⨅ i, WeakUniformity (tests i)
abbrev WeakUniformFamily := @p241_l14 -- 241:12-16
theorem theorem_11_4_3 (tests : ∀ i, X → Z i) :
    (WeakUniformFamily tests).toTopologicalSpace = Chapter06.WeakFamily tests :=
  toTopologicalSpace_iInf
abbrev InitialUniformityTopology := @theorem_11_4_3 -- 241:17-31 UniformSpace.toTopologicalSpace_iInf
theorem theorem_11_4_4 (Z : ι → Type*) [∀ i, UniformSpace (Z i)] :
    Pi.uniformSpace Z = WeakUniformFamily (fun i (point : ∀ j, Z j) => point i) :=
  Pi.uniformSpace_eq Z
abbrev ProductUniformityIsInitial := @theorem_11_4_4 -- 241:33-36 =Pi.uniformSpace_eq
theorem p241_l37 (Z : ι → Type*) [∀ i, UniformSpace (Z i)] :
    (Pi.uniformSpace Z).toTopologicalSpace = Pi.topologicalSpace := rfl
abbrev ProductUniformTopology := @p241_l37 -- 241:37-38 Pi.uniformSpace

def example_11_4_4_a (X : Type*) [TopologicalSpace X] :=
  WeakUniformFamily (Z := fun _ : C(X,ℝ) => ℝ) (fun f => (f : X → ℝ))
abbrev RealUniformity := example_11_4_4_a -- 243:58-244:6
theorem example_11_4_4_b [t : TopologicalSpace X] [CompletelyRegularSpace X] :
    (RealUniformity X).toTopologicalSpace = t :=
  (theorem_11_4_3 (Z := fun _ : C(X,ℝ) => ℝ) (fun f => (f : X → ℝ))).trans
    ((Chapter06.theorem_6_7_4 X).mp inferInstance).symm
abbrev RealUniformityCompatible := @example_11_4_4_b -- 244:3-7
theorem theorem_11_4_5 [t : TopologicalSpace X] [CompletelyRegularSpace X] :
    ∃ u : UniformSpace X, u.toTopologicalSpace = t :=
  ⟨RealUniformity X,example_11_4_4_b⟩
abbrev CompletelyRegularUniformizable := @theorem_11_4_5 -- 242:6-11
theorem theorem_11_4_6 [t : TopologicalSpace X] [CompactSpace X] [RegularSpace X] :
    ∃! u : UniformSpace X, u.toTopologicalSpace = t := by
  refine ⟨uniformSpaceOfCompactR1,rfl,fun u same => ?_⟩
  exact (corollary_11_2_2 (u := uniformSpaceOfCompactR1) (v := u) same.symm).symm
abbrev CompactRegularUniformizationUnique := @theorem_11_4_6 -- 242:19-24 uniformSpaceOfCompactR1

section
variable [u : UniformSpace X]
theorem theorem_11_4_7_i (family : ι → UniformSpace Y) (f : X → Y) :
    UniformContinuous[u,SupUniformity family] f ↔ ∀ i, UniformContinuous[u,family i] f :=
  uniformContinuous_iInf_rng
abbrev UniformIntoSup := @theorem_11_4_7_i -- 243:27-30 =uniformContinuous_iInf_rng
theorem theorem_11_4_7_ii (tests : ∀ i, Y → Z i) (f : X → Y) :
    UniformContinuous[u,WeakUniformFamily tests] f ↔ ∀ i, UniformContinuous (tests i ∘ f) := by
  rw [WeakUniformFamily,p241_l14,uniformContinuous_iInf_rng]
  refine forall_congr' fun i => ?_
  letI : UniformSpace Y := WeakUniformity (tests i)
  exact ⟨fun uniform => (p240_l60 (tests i)).comp uniform,uniformContinuous_comap'⟩
abbrev UniformIntoWeakFamily := @theorem_11_4_7_ii -- 243:31-33 uniformContinuous_comap'
theorem theorem_11_4_7_iii (f : X → ∀ i, Z i) :
    UniformContinuous f ↔ ∀ i, UniformContinuous (fun x => f x i) := uniformContinuous_pi
abbrev UniformIntoProduct := @theorem_11_4_7_iii -- 243:34-36 =uniformContinuous_pi
theorem problem_11_4_1 (family : ι → UniformSpace X) (includes : ∀ i, u ≤ family i) :
    u ≤ SupUniformity family := le_iInf includes
abbrev SupUniformityMinimal := @problem_11_4_1 -- 244:31-33 le_iInf
theorem problem_11_4_4 (tests : ∀ i, X → Z i) :
    u ≤ WeakUniformFamily tests ↔ ∀ i, UniformContinuous (tests i) := by
  simp only [WeakUniformFamily,p241_l14,le_iInf_iff,p241_l08]
abbrev InitialUniformityMinimal := @problem_11_4_4 -- 244:39-40
theorem problem_11_4_6 (i : ι) : UniformContinuous (fun point : ∀ j, Z j => point i) :=
  Pi.uniformContinuous_proj Z i
abbrev UniformProjections := @problem_11_4_6 -- 245:13 =Pi.uniformContinuous_proj
theorem problem_11_4_7 [∀ i, CompleteSpace (Z i)] : CompleteSpace (∀ i, Z i) := inferInstance
abbrev CompleteUniformProduct := @problem_11_4_7 -- 245:14-18 =Pi.complete
theorem problem_11_4_8 (family : ι → UniformSpace X) {B : Set (Set X)} (base : IsFilterBase B) :
    @p233_l09 X (SupUniformity family) B base ↔ ∀ i, @p233_l09 X (family i) B base :=
  theorem_11_4_2_a family base
abbrev ComponentwiseBaseTest := @problem_11_4_8 -- 245:19-21

variable [v : UniformSpace Y]
theorem problem_11_4_9_a (f : X → Y) :
    EquivalentUniformities (u ⊓ WeakUniformity f) u ↔ Continuous f := by
  unfold EquivalentUniformities p223_l47
  rw [toTopologicalSpace_inf,inf_eq_left,continuous_iff_le_induced]
  rfl
abbrev GraphTopologyCriterion := @problem_11_4_9_a -- 245:22-25 continuous_iff_le_induced
theorem problem_11_4_9_b (f : X → Y) : u ⊓ WeakUniformity f = u ↔ UniformContinuous f := by
  rw [inf_eq_left,p241_l08]
abbrev GraphUniformityCriterion := @problem_11_4_9_b -- 245:25-26
theorem problem_11_4_10 [CompleteSpace X] {f : X → Y} (regular : Continuous f) :
    @CompleteSpace X (u ⊓ WeakUniformity f) :=
  corollary_11_3_1_a inf_le_left ((problem_11_4_9_a _).mpr regular).symm
abbrev ContinuousGraphComplete := @problem_11_4_10 -- 245:27-28

private theorem completeViaGraph [CompleteSpace X] [CompleteSpace Y] {A : Type*}
    (source : A → X) (target : A → Y)
    (closed : IsClosed (range fun a => (source a,target a))) :
    @CompleteSpace A (WeakUniformity source ⊓ WeakUniformity target) := by
  letI : UniformSpace A := WeakUniformity source ⊓ WeakUniformity target
  have embedded : IsUniformInducing (fun a => (source a,target a)) := by
    constructor
    rw [uniformity_prod,Filter.comap_inf,Filter.comap_comap,Filter.comap_comap]
    rfl
  exact (completeSpace_iff_isComplete_range embedded).mpr closed.isComplete
theorem problem_11_4_12_a [CompleteSpace X] [CompleteSpace Y] (f : X → Y)
    (closed : IsClosed (range fun x => (x,f x))) : @CompleteSpace X (u ⊓ WeakUniformity f) := by
  have graph := completeViaGraph id f closed
  rw [weakUniformity_id] at graph
  exact graph
abbrev ClosedGraphUniformCompleteness := @problem_11_4_12_a -- 245:35-36 completeSpace_iff_isComplete_range
theorem problem_11_4_101 [CompleteSpace X] [CompleteSpace Y] {S : Set X} (f : S → Y)
    (closed : IsClosed (range fun s : S => (s.val,f s))) :
    @CompleteSpace S ((inferInstance : UniformSpace S) ⊓ WeakUniformity f) :=
  completeViaGraph Subtype.val f closed
abbrev CompletePartialClosedGraph := @problem_11_4_101 -- 245:39-45
end

theorem problem_11_4_13 :
    let initial := WeakUniformity (id : ℝ → ℝ)
    ∃ u : UniformSpace ℝ, EquivalentUniformities initial u ∧ initial < u := by
  dsimp only
  refine ⟨CompressedDistance.toUniformSpace,?_⟩
  rw [weakUniformity_id]
  exact ⟨example_11_1_2_topology.symm,example_11_1_2_strict⟩
abbrev InitialNeedNotBeCoarsestCompatible := problem_11_4_13 -- 245:37-38
theorem problem_11_4_112 (S : Set ℝ) : RealUniformity S ≤ (inferInstance : UniformSpace S) :=
  iInf_le (fun f : C(S,ℝ) => WeakUniformity (f : S → ℝ)) ⟨Subtype.val,continuous_subtype_val⟩
abbrev RealTestsDominateSubspaceDistance := problem_11_4_112 -- 246:37-38
theorem problem_11_4_113 : RealUniformity ℝ < (inferInstance : UniformSpace ℝ) := by
  apply lt_of_le_not_ge
  · have finer := iInf_le (fun f : C(ℝ,ℝ) => WeakUniformity (f : ℝ → ℝ)) (ContinuousMap.id ℝ)
    change RealUniformity ℝ ≤ UniformSpace.comap (id : ℝ → ℝ) _ at finer
    simpa only [uniformSpace_comap_id,id_eq] using finer
  · intro coarse
    exact problem_11_2_4_b ((problem_11_4_4 (Z := fun _ : C(ℝ,ℝ) => ℝ)
      (fun f => (f : ℝ → ℝ))).mp coarse ⟨fun x => x^2,continuous_id.pow 2⟩)
abbrev RealTestsStrictlyFinerThanEuclidean := problem_11_4_113 -- 246:39-40

end Wilansky.TopologyForAnalysis.Chapter11
