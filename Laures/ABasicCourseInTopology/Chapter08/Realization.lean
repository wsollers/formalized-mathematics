import Laures.ABasicCourseInTopology.Chapter08.Fullness
import Laures.ABasicCourseInTopology.Chapter07.Subdivision
import Mathlib.Analysis.Convex.Contractible

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter08
open CategoryTheory Set Topology
open scoped unitInterval
universe u
variable {B : Type u} [TopologicalSpace B] {a b c : B}

def Inside (U : Set B) (p : Path a b) := ∀ t, p t ∈ U
def Flat (U : Set B) := ∀ {x y : B} (p q : Path x y), Inside U p → Inside U q → p.Homotopic q

def definition_8_4_4 (B : Type u) [TopologicalSpace B] :=
  ∀ b : B, ∃ U : Set B, b ∈ U ∧ IsOpen U ∧ IsPathConnected U ∧
    ∀ {x : B} (p : Path x x), Inside U p → p.Homotopic (Path.refl x)
abbrev Semilocal := definition_8_4_4

lemma Inside.trans {U : Set B} {p : Path a b} {q : Path b c}
    (pathInside : Inside U p) (secondPathInside : Inside U q) : Inside U (p.trans q) := by
  intro t
  have inRange : (p.trans q) t ∈ range (p.trans q) := mem_range_self t
  rw [Path.trans_range] at inRange
  rcases inRange with ⟨s,onFirstPath⟩|⟨s,onSecondPath⟩
  · exact onFirstPath ▸ pathInside s
  · exact onSecondPath ▸ secondPathInside s

theorem p179_l08 : Semilocal B ↔
    ∀ b : B, ∃ U : Set B, b ∈ U ∧ IsOpen U ∧ IsPathConnected U ∧ Flat U := by
  constructor
  · intro localCondition b
    obtain ⟨U,baseInDomain,openDomain,pathConnected,localCriterion⟩ := localCondition b
    refine ⟨U,baseInDomain,openDomain,pathConnected,fun {x y} p q pathInside secondPathInside => ?_⟩
    have trivialDifference := localCriterion (p.trans q.symm) (pathInside.trans (fun s => secondPathInside (unitInterval.symm s)))
    apply (FundamentalGroupoid.fromPath_eq_iff_homotopic p q).mp
    apply (cancel_mono (FundamentalGroupoid.fromPath (.mk q.symm))).mp
    exact Path.Homotopic.Quotient.eq.mpr (trivialDifference.trans (Path.Homotopic.trans_symm q).symm)
  · intro localCondition b
    obtain ⟨U,baseInDomain,openDomain,pathConnected,localCriterion⟩ := localCondition b
    exact ⟨U,baseInDomain,openDomain,pathConnected,fun {x} p pathInside =>
      localCriterion p (Path.refl x) pathInside (fun _ => by simpa using pathInside 0)⟩
abbrev PathIndependentCharts := @p179_l08

theorem example_8_4_5 (simplyConnectedNeighborhoods : ∀ b : B, ∃ U : Set B, b ∈ U ∧ IsOpen U ∧ IsSimplyConnected U) :
    Semilocal B := by
  apply p179_l08.mpr
  intro b
  obtain ⟨U,baseInDomain,openDomain,simplyConnectedDomain⟩ := simplyConnectedNeighborhoods b
  letI := simplyConnectedDomain.simplyConnectedSpace
  refine ⟨U,baseInDomain,openDomain,simplyConnectedDomain.isPathConnected,fun {x y} p q pathInside secondPathInside => ?_⟩
  have startInDomain : x ∈ U := by simpa using pathInside 0
  have endInDomain : y ∈ U := by simpa using pathInside 1
  let restrictPath (a : Path x y) (pathInDomain : Inside U a) : Path (⟨x,startInDomain⟩ : U) ⟨y,endInDomain⟩ :=
    ⟨⟨fun t => ⟨a t,pathInDomain t⟩,a.continuous.subtype_mk _⟩,Subtype.ext a.source,Subtype.ext a.target⟩
  exact (SimplyConnectedSpace.paths_homotopic (restrictPath p pathInside) (restrictPath q secondPathInside)).map
    (⟨Subtype.val,continuous_subtype_val⟩ : C(U,B))
abbrev SimplyConnectedOpenCover := @example_8_4_5

theorem p179_l12 (charts : ∀ x : B, ∃ n : ℕ,
    ∃ chart : OpenPartialHomeomorph B (Chapter02.Rn n), x ∈ chart.source) : Semilocal B := by
  apply example_8_4_5
  intro x
  obtain ⟨n,chart,inChart⟩ := charts x
  obtain ⟨radius,positive,ballInside⟩ :=
    Metric.isOpen_iff.mp chart.open_target (chart x) (chart.map_source inChart)
  let ball := Metric.ball (chart x) radius
  let patch := (Subtype.val : chart.target → Chapter02.Rn n) ⁻¹' ball
  let inverse := chart.symm.source.restrict chart.symm
  have embedding : IsOpenEmbedding inverse := chart.symm.isOpenEmbedding_restrict
  have centerInBall : chart x ∈ ball := Metric.mem_ball_self positive
  refine ⟨inverse '' patch,⟨⟨chart x,chart.map_source inChart⟩,centerInBall,chart.left_inv inChart⟩,
    embedding.isOpenMap _ (Metric.isOpen_ball.preimage continuous_subtype_val),?_⟩
  apply embedding.toIsEmbedding.isSimplyConnected_image.mpr
  apply IsEmbedding.subtypeVal.isSimplyConnected_image.mp
  have inRange : ball ⊆ Set.range (Subtype.val : chart.target → Chapter02.Rn n) := by
    rw [Subtype.range_val]
    exact ballInside
  rw [show Subtype.val '' patch = ball from Set.image_preimage_eq_of_subset inRange]
  letI : ContractibleSpace ↥ball := (convex_ball (chart x) radius).contractibleSpace
    ⟨chart x,centerInBall⟩
  exact inferInstanceAs (SimplyConnectedSpace ↥ball)
abbrev LocallyEuclideanSemilocal := @p179_l12

variable (system : LocalSystem.{u,u} B)
abbrev SystemFiber (x : B) := system.obj ⟨x⟩
abbrev transportPath (p : Path a b) : SystemFiber system a → SystemFiber system b :=
  system.map (⟦p⟧ : FundamentalGroupoid.mk a ⟶ FundamentalGroupoid.mk b)

lemma transportConstant (x : SystemFiber system a) : transportPath system (Path.refl a) x = x :=
  ConcreteCategory.congr_hom (system.map_id ⟨a⟩) x

lemma transportConcatenation (p : Path a b) (q : Path b c) (x : SystemFiber system a) :
    transportPath system (p.trans q) x = transportPath system q (transportPath system p x) :=
  ConcreteCategory.congr_hom (system.map_comp (X := ⟨a⟩) (Y := ⟨b⟩) (Z := ⟨c⟩) ⟦p⟧ ⟦q⟧) x

lemma transportHomotopic {p q : Path a b} (homotopic : p.Homotopic q) : transportPath system p = transportPath system q :=
  congrArg (fun e : FundamentalGroupoid.mk a ⟶ FundamentalGroupoid.mk b =>
    (system.map e : SystemFiber system a → SystemFiber system b)) (Path.Homotopic.Quotient.eq.mpr homotopic)

structure Total where
  base : B
  value : SystemFiber system base

abbrev p179_l25 : Total system → B := Total.base
abbrev SumProjection := @p179_l25

-- A neighbourhood of a germ must contain all its continuations in a small base open.
instance p180_l11 : TopologicalSpace (Total system) where
  IsOpen W := ∀ z ∈ W, ∃ U : Set B, IsOpen U ∧ z.base ∈ U ∧
    ∀ {y} (p : Path z.base y), Inside U p → (⟨y,transportPath system p z.value⟩ : Total system) ∈ W
  isOpen_univ := fun _ _ => ⟨univ,isOpen_univ,trivial,fun _ _ => trivial⟩
  isOpen_inter _ _ openLeft openRight z inIntersection := by
    obtain ⟨U,openFirst,firstMem,continueFirst⟩ := openLeft z inIntersection.1
    obtain ⟨V,openSecond,secondMem,continueSecond⟩ := openRight z inIntersection.2
    exact ⟨U ∩ V,openFirst.inter openSecond,⟨firstMem,secondMem⟩,fun p pathInside =>
      ⟨continueFirst p (fun t => (pathInside t).1),continueSecond p (fun t => (pathInside t).2)⟩⟩
  isOpen_sUnion _ openFamily z inUnion := by
    obtain ⟨W,inFamily,containsPoint⟩ := mem_sUnion.mp inUnion
    obtain ⟨U,openPatch,baseInPatch,continueInSet⟩ := openFamily W inFamily z containsPoint
    exact ⟨U,openPatch,baseInPatch,fun p pathInside =>
      mem_sUnion.mpr ⟨W,inFamily,continueInSet p pathInside⟩⟩
abbrev ContinuationTopology := @p180_l11

theorem p180_l14 : Continuous (p179_l25 system) := by
  refine continuous_def.mpr fun U openDomain z projectsInside => ⟨U,openDomain,projectsInside,?_⟩
  intro y p pathInside
  change y ∈ U
  simpa using pathInside 1
abbrev ContinuousProjection := @p180_l14

variable {U : Set B} (pathConnected : IsPathConnected U) (startInDomain : a ∈ U)
def branch (pathConnected : IsPathConnected U) (startInDomain : a ∈ U) (x : SystemFiber system a) (v : U) : Total system :=
  ⟨v.val,transportPath system (pathConnected.joinedIn a startInDomain _ v.property).somePath x⟩

lemma continueBranch (pathIndependent : Flat U) (x : SystemFiber system a) (v : U) {y : B} (p : Path v.val y)
    (pathInside : Inside U p) (endInDomain : y ∈ U) :
    branch system pathConnected startInDomain x ⟨y,endInDomain⟩ = ⟨y,transportPath system p (branch system pathConnected startInDomain x v).value⟩ := by
  let toIntermediate := pathConnected.joinedIn a startInDomain _ v.property
  let toEndpoint := pathConnected.joinedIn a startInDomain y endInDomain
  have insideFirst : Inside U toIntermediate.somePath := toIntermediate.somePath_mem
  unfold branch
  dsimp only
  rw [transportHomotopic system (pathIndependent toEndpoint.somePath _ toEndpoint.somePath_mem (insideFirst.trans pathInside)),transportConcatenation]

def p180_l06 [LocallyPathConnectedSpace B] (pathConnected : IsPathConnected U) (startInDomain : a ∈ U)
    (openDomain : IsOpen U) (pathIndependent : Flat U) :
    Sheets (p179_l25 system) U (SystemFiber system a) where
  branch := branch system pathConnected startInDomain
  continuousBranch x := by
    apply continuous_def.mpr
    intro W openTotal
    rw [isOpen_iff_mem_nhds]
    intro v branchInOpen
    obtain ⟨V,openPatch,pointInPatch,continueInOpen⟩ := openTotal _ branchInOpen
    obtain ⟨D,⟨smallerNeighborhood,connectedPatch⟩,contained⟩ := (path_connected_basis v.val).mem_iff.mp
      ((openDomain.inter openPatch).mem_nhds ⟨v.property,pointInPatch⟩)
    filter_upwards [continuous_subtype_val.continuousAt.preimage_mem_nhds smallerNeighborhood] with w nearby
    obtain ⟨p,pathInside⟩ := connectedPatch.joinedIn _ (mem_of_mem_nhds smallerNeighborhood) _ nearby
    change branch system pathConnected startInDomain x w ∈ W
    rw [continueBranch system pathConnected startInDomain pathIndependent x v p (fun s => (contained (pathInside s)).1) w.property]
    exact continueInOpen p (fun t => (contained (pathInside t)).2)
  openBranch x := by
    intro V openPatch
    rintro _ ⟨v,startInPatch,rfl⟩
    refine ⟨Subtype.val '' V,openDomain.isOpenMap_subtype_val _ openPatch,⟨v,startInPatch,rfl⟩,?_⟩
    intro y p pathInside
    have endpointInImage : y ∈ Subtype.val '' V := by simpa using pathInside 1
    obtain ⟨w,endInPatch,rfl⟩ := endpointInImage
    exact ⟨w,endInPatch,continueBranch system pathConnected startInDomain pathIndependent x v p
      (fun t => by obtain ⟨lift,_,projects⟩ := pathInside t; exact projects ▸ lift.property) w.property⟩
  over _ _ := rfl
  unique := by
    rintro ⟨y,z⟩ v (overBase : y = v.val)
    subst y
    let p := (pathConnected.joinedIn a startInDomain _ v.property).somePath
    have transportBijection : Function.Bijective (transportPath system p) :=
      (isIso_iff_bijective _).mp (system.map_isIso (X := ⟨a⟩) (Y := ⟨v.val⟩) ⟦p⟧)
    obtain ⟨x,preimageEquation⟩ := transportBijection.2 z
    refine ⟨x,congrArg (Total.mk v.val) preimageEquation,fun y sameBranch => ?_⟩
    change Total.mk v.val (transportPath system p y) = Total.mk v.val z at sameBranch
    have sameTransport : transportPath system p y = z := by cases sameBranch; rfl
    exact transportBijection.1 (sameTransport.trans preimageEquation.symm)
abbrev TransportCharts := @p180_l06

variable [LocallyPathConnectedSpace B]
def p180_l15 (semilocal : Semilocal B) : Cover.{u,u} B where
  total := Total system
  p := p179_l25 system
  covering b := by
    obtain ⟨V,baseInDomain,openDomain,pathConnected,pathIndependent⟩ := p179_l08.mp semilocal b
    exact (p180_l06 system pathConnected baseInDomain openDomain pathIndependent).even openDomain (p180_l14 system) baseInDomain
abbrev RealizedCover := @p180_l15

def p180_l17 (b : B) : SystemFiber system b ≃ Fiber (p179_l25 system) b where
  toFun x := ⟨⟨b,x⟩,rfl⟩
  invFun := by rintro ⟨⟨c,x⟩,overBase⟩; change c = b at overBase; subst c; exact x
  left_inv _ := rfl
  right_inv := by rintro ⟨⟨c,x⟩,overBase⟩; change c = b at overBase; subst c; rfl
abbrev SummandFiber := @p180_l17

end Laures.ABasicCourseInTopology.Chapter08
