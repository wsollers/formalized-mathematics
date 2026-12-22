import Copson.MetricSpaces.Chapter07.EquivalentMetrics
import Copson.MetricSpaces.Chapter06.Products
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Topology.Connected.LocallyPathConnected

noncomputable section
open Set Metric
namespace Copson.MetricSpaces.Chapter07

theorem p098_l22 {a b : ℝ} (ordered : a ≤ b) {f : ℝ → ℝ} (regular : ContinuousOn f (Icc a b)) :
    ∃ low ∈ Icc a b, ∃ high ∈ Icc a b, f '' Icc a b = Icc (f low) (f high) := by
  obtain ⟨low, left, minimum⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr ordered) regular
  obtain ⟨high, right, maximum⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr ordered) regular
  refine ⟨low, left, high, right, Subset.antisymm ?_
    ((isPreconnected_Icc.image f regular).Icc_subset (mem_image_of_mem _ left)
      (mem_image_of_mem _ right))⟩
  rintro _ ⟨x, member, rfl⟩
  exact ⟨minimum member, maximum member⟩
abbrev ClosedIntervalImageByExtremeValues := @p098_l22

theorem p098_l26 (a b : ℝ) : IsPreconnected (Icc a b) ∧ IsCompact (Icc a b) :=
  ⟨isPreconnected_Icc, isCompact_Icc⟩
abbrev RealSegmentConnectedAndCompact := p098_l26

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]

theorem p098_l31 {f : X → Y} {A : Set X} (regular : Continuous f)
    (connected : IsPreconnected A) : IsPreconnected (f '' A) :=
  connected.image f regular.continuousOn
abbrev ConnectedDirectImage := @p098_l31

theorem p098_l34 (f : X → Y) (A : Set X) (regular : Continuous f) :
    ∃ restricted : A → f '' A, Continuous restricted ∧ Function.Surjective restricted ∧
      ∀ x, (restricted x).val = f x := by
  refine ⟨fun x => ⟨f x, x, x.property, rfl⟩, (regular.comp continuous_subtype_val).subtype_mk _,
    ?_, fun _ => rfl⟩
  rintro ⟨_, x, member, rfl⟩
  exact ⟨⟨x, member⟩, rfl⟩
abbrev ContinuousRestrictionOntoImage := @p098_l34

theorem p099_l02 [PreconnectedSpace X] {f : X → Y} (regular : Continuous f)
    (onto : Function.Surjective f) {V : Set Y} (clopen : IsClopen V) (inhabited : V.Nonempty) :
    IsClopen (f ⁻¹' V) ∧ f ⁻¹' V = univ ∧ V = univ := by
  have pulled := clopen.preimage regular
  have full := pulled.eq_univ (p096_l10 onto inhabited)
  refine ⟨pulled, full, eq_univ_of_forall fun y => ?_⟩
  obtain ⟨x, rfl⟩ := onto y
  exact (show x ∈ f ⁻¹' V by rw [full]; trivial)
abbrev ClopenPullbackAndSurjectivity := @p099_l02

theorem p099_l17 (a : X) (b : Y) :
    Isometry (fun x : X => (x, b)) ∧ Isometry (fun y : Y => (a, y)) ∧
    range (fun x : X => (x, b)) = univ ×ˢ {b} ∧ range (fun y : Y => (a, y)) = {a} ×ˢ univ := by
  refine ⟨isometry_iff_dist_eq.mpr (fun x y => by simp [Prod.dist_eq, dist_nonneg]),
    isometry_iff_dist_eq.mpr (fun x y => by simp [Prod.dist_eq, dist_nonneg]), ?_, ?_⟩ <;>
    ext ⟨x,y⟩ <;> simp [eq_comm]
abbrev IsometricCoordinateSlices := @p099_l17

variable [PreconnectedSpace X] [PreconnectedSpace Y]

theorem p099_l12 (X Y : Type*) [MetricSpace X] [MetricSpace Y]
    [PreconnectedSpace X] [PreconnectedSpace Y] : PreconnectedSpace (X × Y) := inferInstance
abbrev MaximumProductConnected := p099_l12

theorem p099_l23 (a : X) (b : Y) : IsPreconnected (univ ×ˢ ({b} : Set Y) : Set (X × Y)) ∧
    IsPreconnected (({a} : Set X) ×ˢ univ : Set (X × Y)) :=
  ⟨isPreconnected_univ.prod isPreconnected_singleton,
    isPreconnected_singleton.prod isPreconnected_univ⟩
abbrev BothSlicesConnected := @p099_l23

theorem p099_l26 (a b : X × Y) :
    let cross : Set (X × Y) := (univ ×ˢ {b.2}) ∪ ({a.1} ×ˢ univ)
    IsPreconnected cross ∧ a ∈ cross ∧ b ∈ cross := by
  obtain ⟨horizontal, vertical⟩ := p099_l23 a.1 b.2
  exact ⟨IsPreconnected.union (a.1, b.2) ⟨trivial, rfl⟩ ⟨rfl, trivial⟩ horizontal vertical,
    Or.inr ⟨rfl, trivial⟩, Or.inl ⟨trivial, rfl⟩⟩
abbrev ConnectedCrossThroughPair := @p099_l26

theorem p099_l30 (a : X × Y) : connectedComponent a = univ :=
  eq_univ_of_forall fun b => (p099_l26 a b).1.subset_connectedComponent
    (p099_l26 a b).2.1 (p099_l26 a b).2.2
abbrev ProductComponentFull := @p099_l30

theorem p099_l34 (X Y : Type*) [MetricSpace X] [MetricSpace Y]
    [PreconnectedSpace X] [PreconnectedSpace Y] :
    PreconnectedSpace (WithLp 1 (X × Y)) ∧ PreconnectedSpace (WithLp 2 (X × Y)) := by
  constructor <;> apply preconnectedSpace_iff_univ.mpr
  · simpa using isPreconnected_range (WithLp.homeomorphProd 1 X Y).symm.continuous
  · simpa using isPreconnected_range (WithLp.homeomorphProd 2 X Y).symm.continuous
abbrev SumAndQuadraticProductsConnected := p099_l34

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {U : Set E}

theorem p100_l08 (x y : ℝ) (a z : ℂ) (r : ℝ) :
    (Complex.mk x y : ℂ) = x + y * Complex.I ∧
      dist z a = ‖z - a‖ ∧ (z ∈ ball a r ↔ ‖z - a‖ < r) :=
  ⟨Complex.mk_eq_add_mul_I x y, dist_eq_norm _ _, by rw [mem_ball, dist_eq_norm]⟩
abbrev PlaneCoordinatesAndDiscs := p100_l08

def p100_l11 (U : Set E) :=
  Relation.ReflTransGen (fun x y => segment ℝ x y ⊆ U)
abbrev PolygonalJoin := @p100_l11

def p100_l14 (U : Set E) (a : E) := {x ∈ U | p100_l11 U a x}
abbrev ReachableBySegments := @p100_l14

theorem p100_l18 (a : E) : Disjoint (p100_l14 U a) (U \ p100_l14 U a) ∧
    p100_l14 U a ∪ (U \ p100_l14 U a) = U :=
  ⟨disjoint_left.mpr fun _ inside outside => outside.2 inside,
    by ext x; simp [p100_l14]; tauto⟩
abbrev PolygonalPartition := @p100_l18

theorem p100_l19 (opened : IsOpen U) (a : E) : IsOpen (p100_l14 U a) := by
  apply Metric.isOpen_iff.mpr
  intro x reached
  obtain ⟨r, positive, inside⟩ := Metric.isOpen_iff.mp opened x reached.1
  exact ⟨r, positive, fun y near => ⟨inside near, reached.2.tail
    (((convex_ball x r).segment_subset (mem_ball_self positive) near).trans inside)⟩⟩
abbrev ReachableRegionOpen := @p100_l19

theorem p100_l25 (opened : IsOpen U) (a : E) : IsOpen (U \ p100_l14 U a) := by
  apply Metric.isOpen_iff.mpr
  intro x outside
  obtain ⟨r, positive, inside⟩ := Metric.isOpen_iff.mp opened x outside.1
  exact ⟨r, positive, fun y near => ⟨inside near, fun reached =>
    outside.2 ⟨outside.1, reached.2.tail
      (((convex_ball x r).segment_subset near (mem_ball_self positive)).trans inside)⟩⟩⟩
abbrev UnreachableRegionOpen := @p100_l25

theorem p100_l31 (opened : IsOpen U) (connected : IsPreconnected U) (a : E) (member : a ∈ U) :
    p100_l14 U a = U := by
  obtain ⟨apart, cover⟩ := p100_l18 (U := U) a
  rcases connected.subset_or_subset (p100_l19 opened a) (p100_l25 opened a) apart cover.ge with
    reached | missed
  · exact Subset.antisymm (fun _ inside => inside.1) reached
  · exact ((missed member).2 ⟨member, .refl⟩).elim
abbrev EveryPointReachable := @p100_l31

theorem p101_l02 {V W : Set E} {x y : E} (path : p100_l11 U x y) (initial : x ∈ V)
    (final : y ∉ V) (cover : U ⊆ V ∪ W) :
    ∃ a ∈ V, ∃ b ∈ W, segment ℝ a b ⊆ U := by
  induction path with
  | refl => exact (final initial).elim
  | @tail z y previous link crossing =>
    by_cases inside : z ∈ V
    · exact ⟨z, inside, y, (cover (link (right_mem_segment ℝ z y))).resolve_left final, link⟩
    · exact crossing inside
abbrev ChainCrossesPartition := @p101_l02

def p101_l07 (x y : E) (t : ℝ) := (1 - t) • x + t • y
abbrev SegmentParametrization := @p101_l07

theorem p101_l08 (x y : E) :
    Continuous (p101_l07 x y) ∧ p101_l07 x y '' Ioo 0 1 = openSegment ℝ x y ∧
      p101_l07 x y '' Icc 0 1 = segment ℝ x y ∧ closure (openSegment ℝ x y) = segment ℝ x y :=
  ⟨by unfold p101_l07; fun_prop, (openSegment_eq_image ℝ x y).symm,
    (segment_eq_image ℝ x y).symm, closure_openSegment (𝕜 := ℝ) x y⟩
abbrev ParametrizeBothSegments := @p101_l08

theorem p101_l11 (x y : E) {V W : Set E} (left : IsOpen V) (right : IsOpen W)
    (apart : Disjoint V W) (cover : segment ℝ x y ⊆ V ∪ W) :
    let first := Ioo 0 1 ∩ p101_l07 x y ⁻¹' V
    let second := Ioo 0 1 ∩ p101_l07 x y ⁻¹' W
    IsOpen first ∧ IsOpen second ∧ first ∪ second = Ioo 0 1 ∧
      Disjoint first second ∧ (first = ∅ ∨ second = ∅) := by
  intro first second
  have regular := (p101_l08 x y).1
  have opened : IsOpen first := isOpen_Ioo.inter (left.preimage regular)
  have also : IsOpen second := isOpen_Ioo.inter (right.preimage regular)
  have disjoint : Disjoint first second :=
    disjoint_left.mpr fun _ a b => disjoint_left.mp apart a.2 b.2
  have full : first ∪ second = Ioo 0 1 := by
    refine Subset.antisymm (union_subset inter_subset_left inter_subset_left) ?_
    intro t member
    have onLink : p101_l07 x y t ∈ segment ℝ x y := by
      rw [← (p101_l08 x y).2.2.1]
      exact mem_image_of_mem _ (Ioo_subset_Icc_self member)
    exact (cover onLink).elim (fun h => Or.inl ⟨member, h⟩) (fun h => Or.inr ⟨member, h⟩)
  refine ⟨opened, also, full, disjoint, ?_⟩
  rcases isPreconnected_Ioo.subset_or_subset opened also disjoint full.ge with all | all
  · exact Or.inr (eq_empty_of_forall_notMem fun _ inside =>
      disjoint_left.mp disjoint (all inside.1) inside)
  · exact Or.inl (eq_empty_of_forall_notMem fun _ inside =>
      disjoint_left.mp disjoint inside (all inside.1))
abbrev OpenParameterPartition := @p101_l11

theorem p101_l20 (x y : E) {V : Set E} (opened : IsOpen V)
    (endpoint : x ∈ V ∨ y ∈ V) : (Ioo 0 1 ∩ p101_l07 x y ⁻¹' V).Nonempty := by
  have meets : (closure (openSegment ℝ x y) ∩ V).Nonempty := by
    rw [(p101_l08 x y).2.2.2]
    exact endpoint.elim (fun h => ⟨x, left_mem_segment _ _ _, h⟩)
      (fun h => ⟨y, right_mem_segment _ _ _, h⟩)
  obtain ⟨_, adherent, member⟩ := meets
  obtain ⟨_, inside, onLink⟩ := _root_.mem_closure_iff.mp adherent V opened member
  rw [← (p101_l08 x y).2.1] at onLink
  obtain ⟨t, interval, rfl⟩ := onLink
  exact ⟨t, interval, inside⟩
abbrev OpenEndpointRegionMeetsInteriorParameters := @p101_l20

private lemma polygonCriterion (opened : IsOpen U) : IsPreconnected U ↔
    ∀ a ∈ U, ∀ b ∈ U, p100_l11 U a b := by
  refine ⟨fun connected a member b inside =>
    (show b ∈ p100_l14 U a by rwa [p100_l31 opened connected a member]).2, ?_⟩
  intro joined
  apply isPreconnected_of_forall_pair
  intro a member b inside
  have path := joined a member b inside
  clear inside
  induction path with
  | refl => exact ⟨{a}, singleton_subset_iff.mpr member, rfl, rfl, isPreconnected_singleton⟩
  | @tail z y _ link previous =>
    obtain ⟨part, subset, start, finish, connected⟩ := previous
    exact ⟨part ∪ segment ℝ z y, union_subset subset link, Or.inl start,
      Or.inr (right_mem_segment _ _ _), connected.union' ⟨z, finish, left_mem_segment _ _ _⟩
      (convex_segment z y).isPreconnected⟩

theorem p100_l05 {U : Set ℂ} (opened : IsOpen U) (inhabited : U.Nonempty) :
    IsConnected U ↔ ∀ a ∈ U, ∀ b ∈ U, p100_l11 U a b :=
  ⟨fun connected => (polygonCriterion opened).mp connected.2,
    fun joined => ⟨inhabited, (polygonCriterion opened).mpr joined⟩⟩
abbrev PlanePolygonalCriterion := @p100_l05

theorem p101_l26 {n : ℕ} {U : Set (EuclideanSpace ℝ (Fin n))} (opened : IsOpen U)
    (inhabited : U.Nonempty) : IsConnected U ↔ ∀ a ∈ U, ∀ b ∈ U, p100_l11 U a b :=
  ⟨fun connected => (polygonCriterion opened).mp connected.2,
    fun joined => ⟨inhabited, (polygonCriterion opened).mpr joined⟩⟩
abbrev FiniteEuclideanPolygonalCriterion := @p101_l26

def p101_l32 (trace : Set ℂ) :=
  ∃ a b : ℝ, a ≤ b ∧ ∃ f : ℝ → ℂ, ContinuousOn f (Icc a b) ∧ f '' Icc a b = trace
abbrev ArcAsIntervalImage := p101_l32

theorem p101_l29 {U : Set ℂ} (opened : IsOpen U) (inhabited : U.Nonempty) :
    IsConnected U ↔ ∀ x ∈ U, ∀ y ∈ U, ∃ trace ⊆ U, x ∈ trace ∧ y ∈ trace ∧ p101_l32 trace := by
  constructor
  · intro connected x left y right
    obtain ⟨path, inside⟩ := (opened.isConnected_iff_isPathConnected.mp connected).joinedIn x left y right
    refine ⟨range path, ?_, ⟨0, path.source⟩, ⟨1, path.target⟩, 0, 1, zero_le_one,
      path.extend, path.continuous_extend.continuousOn, ?_⟩
    · rintro _ ⟨t, rfl⟩
      exact inside t
    · exact path.image_extend_of_subset Subset.rfl
  · intro arcs
    refine ⟨inhabited, isPreconnected_of_forall_pair ?_⟩
    intro x left y right
    obtain ⟨_, subset, start, finish, a, b, _, f, regular, rfl⟩ := arcs x left y right
    exact ⟨_, subset, start, finish, isPreconnected_Icc.image f regular⟩
abbrev PlaneArcCriterion := @p101_l29

end Copson.MetricSpaces.Chapter07
