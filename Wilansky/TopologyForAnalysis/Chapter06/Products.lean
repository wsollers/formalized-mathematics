import Wilansky.TopologyForAnalysis.Chapter06.WeakTopologies
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.GDelta.Basic
import Mathlib.Data.Fintype.BigOperators

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter06
open Set Function Filter Topology TopologicalSpace
variable {I D X Y : Type*} {A : I → Type*}

abbrev p116_l29 (X Y : Type*) := X × Y
abbrev PairCarrier := p116_l29
abbrev p116_l51 (A : I → Type*) := ∀ i, A i
abbrev CartesianFamily := @p116_l51
abbrev p117_l06 (I X : Type*) := I → X
abbrev PowerCarrier := p117_l06
abbrev p117_l12 (i : I) : CartesianFamily A → A i := eval i
abbrev CoordinateProjection := @p117_l12

theorem p117_l13 [∀ i, Nonempty (A i)] (i : I) :
    Surjective (eval i : (∀ i, A i) → A i) := by
  classical
  intro value
  exact ⟨update (fun j => Classical.choice (inferInstance : Nonempty (A j))) i value,
    update_self ..⟩
abbrev ProjectionOntoFactor := @p117_l13

theorem p117_l18 (x y : ℝ) : (![x,y] : Fin 2 → ℝ) 0 = x ∧ (![x,y] : Fin 2 → ℝ) 1 = y :=
  ⟨rfl,rfl⟩
abbrev PlaneProjectionCoordinates := p117_l18

variable [spaces : ∀ i, TopologicalSpace (A i)]
theorem p117_l23 (A : I → Type*) [∀ i, TopologicalSpace (A i)] :
    (inferInstance : TopologicalSpace (∀ i, A i)) = WeakFamily (Z := A) (fun i => eval i) :=
  rfl
abbrev ProductIsWeakByProjections := @p117_l23

theorem theorem_6_4_1_net (F : Filter D) (net : D → ∀ i, A i) (point : ∀ i, A i) :
    Tendsto net F (𝓝 point) ↔ ∀ i, Tendsto (fun d => net d i) F (𝓝 (point i)) :=
  tendsto_pi_nhds
abbrev CoordinatewiseLimits := @theorem_6_4_1_net
theorem theorem_6_4_1_filter (F : Filter (∀ i, A i)) (point : ∀ i, A i) :
    F ≤ 𝓝 point ↔ ∀ i, map (eval i) F ≤ 𝓝 (point i) :=
  theorem_6_3_1_filter (Z := A) (fun i => eval i) F point
abbrev CoordinatewiseFilterLimits := @theorem_6_4_1_filter
theorem example_6_4_1 [TopologicalSpace X] (F : Filter D) (net : D → I → X) (f : I → X) :
    Tendsto net F (𝓝 f) ↔ ∀ x, Tendsto (net · x) F (𝓝 (f x)) := tendsto_pi_nhds
abbrev PointwiseFunctionLimits := @example_6_4_1
theorem p117_l53 (candidate : TopologicalSpace (∀ i, A i)) :
    candidate ≤ Pi.topologicalSpace ↔ ∀ i, Continuous[candidate,spaces i] (eval i) :=
  problem_6_3_2 (Z := A) (fun i => eval i) candidate
abbrev ProductCoarsestForProjections := @p117_l53
theorem theorem_6_4_2_a [Countable I] [∀ i, PseudoMetrizableSpace (A i)] :
    PseudoMetrizableSpace (∀ i, A i) := by
  letI := fun i => pseudoMetrizableSpaceUniformity (A i)
  haveI := fun i => pseudoMetrizableSpaceUniformity_countably_generated (A i)
  infer_instance
abbrev CountableProductPseudometrization := @theorem_6_4_2_a
theorem theorem_6_4_2_b [Countable I] [∀ i, MetrizableSpace (A i)] :
    MetrizableSpace (∀ i, A i) := by
  haveI : PseudoMetrizableSpace (∀ i, A i) := theorem_6_4_2_a
  infer_instance
abbrev CountableProductMetrization := @theorem_6_4_2_b
theorem p118_l03 (A : I → Type*) : SeparatingTests (Z := A) (fun i => eval i) := by
  intro x y different
  by_contra! same
  exact different (funext same)
abbrev ProjectionsSeparatePoints := @p118_l03

abbrev example_6_4_2 (sides : ∀ i, Set (A i)) := (univ : Set I).pi sides
abbrev Box := @example_6_4_2
theorem p118_l12 (sides : ∀ i, Set (A i)) (inhabited : ∀ i, (sides i).Nonempty) :
    (Box sides).Nonempty := ⟨fun i => (inhabited i).choose,fun i _ => (inhabited i).choose_spec⟩
abbrev BoxNonempty := @p118_l12
theorem p118_l15 : IsClosed (Icc (1 : ℝ) 2 ×ˢ Icc (5 : ℝ) 7) :=
  isClosed_Icc.prod isClosed_Icc
abbrev ClosedRectangle := p118_l15
theorem p118_l16 : Icc (1 : ℝ) 2 ×ˢ ({5,7} : Set ℝ) =
    Icc 1 2 ×ˢ {5} ∪ Icc 1 2 ×ˢ {7} := by ext; simp; tauto
abbrev TwoHorizontalSegments := p118_l16
theorem example_6_4_2_i (sides : ∀ i, Set (A i)) (inhabited : ∀ i, (sides i).Nonempty)
    (i : I) : eval i '' Box sides = sides i :=
  eval_image_pi (mem_univ i) (p118_l12 sides inhabited)
abbrev ProjectBoxOntoSide := @example_6_4_2_i
theorem example_6_4_2_ii (sides : ∀ i, Set (A i)) :
    Box sides = ⋂ i, eval i ⁻¹' sides i := by ext; simp [Box,example_6_4_2,Set.mem_pi,eval]
abbrev BoxAsIntersectionOfCylinders := @example_6_4_2_ii

def finiteBoxes (A : I → Type*) [∀ i, TopologicalSpace (A i)] :=
  {B | ∃ sides : ∀ i, Set (A i), (∀ i, IsOpen (sides i) ∧ (sides i).Nonempty) ∧
    {i | sides i ≠ univ}.Finite ∧ B = Box sides}

theorem theorem_6_4_3 (A : I → Type*) [∀ i, TopologicalSpace (A i)] :
    IsTopologicalBasis (finiteBoxes A) := by
  classical
  apply isTopologicalBasis_of_isOpen_of_nhds
  · rintro _ ⟨sides,opened,finite,rfl⟩
    have same : Box sides = {i | sides i ≠ univ}.pi sides := by
      ext x
      refine ⟨fun member i _ => member i trivial,fun member i _ => ?_⟩
      by_cases whole : sides i = univ
      · rw [whole]; trivial
      exact member i whole
    rw [same]
    exact isOpen_set_pi finite fun i _ => (opened i).1
  intro x U member opened
  obtain ⟨_,⟨sides,indices,openSides,rfl⟩,contains,inside⟩ :=
    (isTopologicalBasis_pi (X := A) fun _ => isTopologicalBasis_opens).mem_nhds_iff.mp
      (opened.mem_nhds member)
  let B (i : I) := if i ∈ indices then sides i else univ
  have full (i : I) (absent : i ∉ indices) : B i = univ := if_neg absent
  have inBox : x ∈ Box B := by
    intro i _
    by_cases present : i ∈ indices
    · simpa only [B,if_pos present] using contains i present
    rw [full i present]; trivial
  refine ⟨Box B,⟨B,fun i => ⟨?_,x i,inBox i trivial⟩,indices.finite_toSet.subset
    (fun i ne => Classical.byContradiction fun absent => ne (full i absent)),rfl⟩,inBox,?_⟩
  · by_cases present : i ∈ indices
    · rw [show B i = sides i from if_pos present]; exact openSides i present
    rw [full i present]; exact isOpen_univ
  intro y hy
  apply inside
  intro i present
  simpa only [B,if_pos (show i ∈ indices from present)] using hy i trivial
abbrev FiniteSupportBoxBasis := @theorem_6_4_3

theorem example_6_4_3 [Finite I] :
    IsTopologicalBasis {B | ∃ sides : ∀ i, Set (A i),
      (∀ i, IsOpen (sides i) ∧ (sides i).Nonempty) ∧ B = Box sides} := by
  simpa only [finiteBoxes,Set.toFinite,true_and] using theorem_6_4_3 A
abbrev FiniteProductOpenBoxBasis := @example_6_4_3

def example_6_4_4 (A : I → Type*) [∀ i, TopologicalSpace (A i)] :=
  generateFrom {B | ∃ sides : ∀ i, Set (A i), (∀ i, IsOpen (sides i)) ∧ B = Box sides}
abbrev BoxTopology := @example_6_4_4
theorem p118_l50 (A : I → Type*) [∀ i, TopologicalSpace (A i)] :
    BoxTopology A ≤ Pi.topologicalSpace := by
  rw [(theorem_6_4_3 A).eq_generateFrom]
  apply generateFrom_anti
  rintro _ ⟨sides,opened,_,rfl⟩
  exact ⟨sides,fun i => (opened i).1,rfl⟩
abbrev BoxRefinesProduct := @p118_l50

theorem p119_l36 {U : Set (∀ i, A i)} {x : ∀ i, A i} (near : U ∈ 𝓝 x) :
    ∃ support : Set I, support.Finite ∧ ∀ y : ∀ i, A i, (∀ i ∈ support, y i = x i) → y ∈ U := by
  obtain ⟨_,⟨sides,_,finite,rfl⟩,contains,inside⟩ := (theorem_6_4_3 A).mem_nhds_iff.mp near
  refine ⟨_,finite,fun y same => inside fun i _ => ?_⟩
  by_cases whole : sides i = univ
  · rw [whole]; trivial
  rw [same i whole]
  exact contains i trivial
abbrev FiniteCoordinatesForceMembership := @p119_l36

theorem p119_l37_counterexample :
    ∃ G : Set (ℕ → Bool), IsClopen G ∧ G.Nonempty ∧
      (∀ i, eval i '' G = univ) ∧ G ≠ univ := by
  let G := {x : ℕ → Bool | x 0 = x 1}
  have coordinates : Continuous (fun x : ℕ → Bool => (x 0, x 1)) :=
    (continuous_apply 0).prodMk (continuous_apply 1)
  have opened : IsOpen G := continuous_def.mp coordinates (diagonal Bool) (isOpen_discrete _)
  refine ⟨G,⟨isClosed_eq (continuous_apply 0) (continuous_apply 1),opened⟩,⟨fun _ => false,rfl⟩,
    fun i => eq_univ_of_forall fun b => ⟨fun _ => b,rfl,rfl⟩,fun full => ?_⟩
  have impossible : (fun n : ℕ => decide (n = 0)) ∈ G := by rw [full]; trivial
  simp [G] at impossible
abbrev FullProjectionsDoNotDetermineCylinder := p119_l37_counterexample

theorem p119_l39 [DecidableEq I] {U : Set (∀ i, A i)} {x : ∀ i, A i} (near : U ∈ 𝓝 x) :
    ∃ S : Set I, S.Finite ∧ ∀ i ∉ S, ∀ value : A i, update x i value ∈ U := by
  obtain ⟨S,finite,inside⟩ := p119_l36 near
  refine ⟨S,finite,fun i outside value => inside _ (fun j listed => ?_)⟩
  exact update_of_ne (show j ≠ i by rintro rfl; exact outside listed) _ _
abbrev AllButFinitelyManyAxesLieInside := @p119_l39

theorem theorem_6_4_4 {U : Set (∀ i, A i)} (opened : IsOpen U) (inhabited : U.Nonempty) :
    {i | eval i '' U ≠ univ}.Finite := by
  classical
  obtain ⟨x,member⟩ := inhabited
  obtain ⟨indices,finite,inside⟩ := p119_l36 (opened.mem_nhds member)
  apply finite.subset
  intro i exceptional
  by_contra absent
  apply exceptional
  apply eq_univ_of_forall
  exact fun value => ⟨update x i value,inside _ (fun j included => update_of_ne
    (show j ≠ i from fun same => absent (same ▸ included)) _ _),update_self ..⟩
abbrev OpenProjectsOntoCofinitelyManyFactors := @theorem_6_4_4

theorem theorem_6_4_5 (i : I) :
    Continuous (eval i : (∀ i, A i) → A i) ∧ IsOpenMap (eval i : (∀ i, A i) → A i) :=
  ⟨continuous_apply _,isOpenMap_eval _⟩
abbrev ProjectionContinuousAndOpen := @theorem_6_4_5
theorem theorem_6_4_6 {sides : ∀ i, Set (A i)} (closed : ∀ i, IsClosed (sides i)) :
    IsClosed (Box sides) := isClosed_set_pi fun i _ => closed i
abbrev ClosedBox := @theorem_6_4_6
theorem theorem_6_4_7 [TopologicalSpace X] [TopologicalSpace Y] (S : Set X) (T : Set Y) :
    closure S ×ˢ closure T = closure (S ×ˢ T) := closure_prod_eq.symm
abbrev ClosureOfRectangle := @theorem_6_4_7

theorem problem_6_4_1 (X I : Type*) [Fintype X] [Fintype I] [DecidableEq I] :
    Fintype.card (I → X) = Fintype.card X ^ Fintype.card I := Fintype.card_fun
abbrev CountFinitePowers := @problem_6_4_1
theorem problem_6_4_2 {t t' : TopologicalSpace X} {u u' : TopologicalSpace Y}
    (left : t ≤ t') (right : u ≤ u') :
    @instTopologicalSpaceProd X Y t u ≤ @instTopologicalSpaceProd X Y t' u' :=
  TopologicalSpace.prod_mono left right
abbrev ProductMonotone := @problem_6_4_2
theorem problem_6_4_3 (X : Type*) : Bijective (fun f : X → Bool => {x | f x = true}) := by
  classical
  constructor
  · intro f g same
    funext x
    have test : f x = true ↔ g x = true := Set.ext_iff.mp same x
    cases ef : f x <;> cases eg : g x <;> simp_all
  exact fun S => ⟨fun x => decide (x ∈ S),by ext; simp⟩
abbrev BinaryFunctionsClassifySubsets := problem_6_4_3

theorem problem_6_4_109 (x : ∀ i, A i) {U : Set (∀ i, A i)}
    (opened : IsOpen U) (inhabited : U.Nonempty) :
    ∃ y ∈ U, {i | y i ≠ x i}.Finite := by
  classical
  obtain ⟨z,member⟩ := inhabited
  obtain ⟨indices,inside⟩ := exists_finset_piecewise_mem_of_mem_nhds (opened.mem_nhds member) x
  refine ⟨_,inside,indices.finite_toSet.subset ?_⟩
  intro i exceptional
  by_contra absent
  exact exceptional (by simp [Finset.piecewise,show i ∉ indices from absent])
abbrev FiniteChangesReachEveryOpen := @problem_6_4_109
theorem problem_6_4_110 : MetrizableSpace (ℕ → ℂ) ∧
    ∀ (u : ℕ → ℕ → ℂ) (x : ℕ → ℂ), Tendsto u atTop (𝓝 x) ↔
      ∀ k, Tendsto (u · k) atTop (𝓝 (x k)) :=
  ⟨inferInstance,fun _ _ => tendsto_pi_nhds⟩
abbrev ComplexSequenceProductMetric := problem_6_4_110
theorem problem_6_4_111 [Countable I] {sides : ∀ i, Set (A i)}
    (opened : ∀ i, IsOpen (sides i)) : IsGδ (Box sides) := by
  rw [example_6_4_2_ii]
  exact IsGδ.iInter fun i => ((opened i).preimage (continuous_apply i)).isGδ
abbrev CountableOpenSidedBoxIsGDelta := @problem_6_4_111
theorem problem_6_4_112 [TopologicalSpace X] [TopologicalSpace Y] {F : Set (X × Y)}
    (closed : IsClosed F) (compact : IsCompact (Prod.fst '' F)) : IsClosed (Prod.snd '' F) := by
  let K := Prod.fst '' F
  haveI : CompactSpace K := isCompact_iff_compactSpace.mp compact
  let includePair : K × Y → X × Y := fun p => (p.1.val,p.2)
  have equality : Prod.snd '' F = Prod.snd '' (includePair ⁻¹' F) := by
    ext y
    constructor
    · rintro ⟨p,member,rfl⟩
      exact ⟨(⟨p.1,p,member,rfl⟩,p.2),member,rfl⟩
    rintro ⟨p,member,rfl⟩
    exact ⟨includePair p,member,rfl⟩
  rw [equality]
  exact isClosedMap_snd_of_compactSpace _ (closed.preimage (by unfold includePair; fun_prop))
abbrev CompactFirstProjectionClosesSecond := @problem_6_4_112

end Wilansky.TopologyForAnalysis.Chapter06
