import OSearcoid.MetricSpaces.Chapter11.Paths
import OSearcoid.MetricSpaces.Chapter11.Unions
import OSearcoid.MetricSpaces.Chapter04.Discrete
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.Convex

noncomputable section
namespace OSearcoid.MetricSpaces.Chapter11

open Set Metric Relation

section Linear
variable {E : Type*} [AddCommGroup E] [Module ℝ E] {S : Set E} {x y : E}

def definition_11_9_1_connection (S : Set E) (x y : E) (n : ℕ) (vertices : ℕ → E) :=
  vertices 0 = x ∧ vertices n = y ∧ (∀ i ≤ n, vertices i ∈ S) ∧
    ∀ i < n, segment ℝ (vertices i) (vertices (i+1)) ⊆ S
abbrev PolygonalConnection {E : Type*} [AddCommGroup E] [Module ℝ E] :=
  @definition_11_9_1_connection E _ _

def definition_11_9_1 (S : Set E) :=
  ∀ x ∈ S, ∀ y ∈ S, ∃ n vertices, PolygonalConnection S x y n vertices
abbrev PolygonallyConnected {E : Type*} [AddCommGroup E] [Module ℝ E] :=
  @definition_11_9_1 E _ _

abbrev Reach (S : Set E) := ReflTransGen (fun x y => segment ℝ x y ⊆ S)

theorem reachIff (start : x ∈ S) :
    Reach S x y ↔ ∃ n vertices, PolygonalConnection S x y n vertices := by
  constructor
  · intro route
    unfold Reach at route
    induction route with
    | refl => exact ⟨0, fun _ => x, rfl, rfl, fun _ _ => start, fun _ impossible => by omega⟩
    | @tail u v _ edge previous =>
      obtain ⟨n, c, first, last, inside, links⟩ := previous
      let append (i : ℕ) := if i ≤ n then c i else v
      refine ⟨n+1, append, by simp [append, first], by simp [append], ?_, ?_⟩
      · intro i _
        unfold append
        split
        · exact inside i ‹_›
        exact edge (right_mem_segment ℝ u v)
      intro i less
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ less) with before | rfl
      · simpa [append, before.le, Nat.succ_le_of_lt before] using links i before
      simpa [append, last] using edge
  rintro ⟨n, c, first, last, _, links⟩
  have partialRoute (i : ℕ) (hi : i ≤ n) : Reach S x (c i) := by
    induction i with
    | zero => rw [first]
    | succ i previous =>
      exact .tail (previous (by omega)) (links i (by omega))
  rw [← last]
  exact partialRoute n le_rfl

theorem convexRoute (convex : Convex ℝ S) (first : x ∈ S) (last : y ∈ S) :
    ∃ vertices, PolygonalConnection S x y 1 vertices := by
  refine ⟨fun i => if i = 0 then x else y, rfl, rfl, ?_, ?_⟩
  · intro i _
    change (if i = 0 then x else y) ∈ S
    split <;> assumption
  intro i less
  have zero : i = 0 := by omega
  subst i; exact convex.segment_subset first last

theorem example_11_9_2_convex (convex : Convex ℝ S) :
    PolygonallyConnected S ∧ ∀ x ∈ S, ∀ y ∈ S, ∃ c, PolygonalConnection S x y 1 c :=
  ⟨fun _ hx _ hy => ⟨1, convexRoute convex hx hy⟩, fun _ hx _ hy => convexRoute convex hx hy⟩
abbrev AConvexSetNeedsOnlyOneSegmentPerPair := @example_11_9_2_convex

theorem trappedVertex (blocked : ∀ z, segment ℝ x z ⊆ S → z = x)
    (route : Reach S x y) : y = x := by
  unfold Reach at route
  induction route with
  | refl => rfl
  | tail _ edge equal => exact blocked _ (equal ▸ edge)

private theorem polygonalUnion {family : Set (Set E)} (chain : Chained family)
    (convex : ∀ C ∈ family, Convex ℝ C) : PolygonallyConnected (⋃₀ family) := by
  intro x first y last
  apply (reachIff first).mp
  obtain ⟨A, hA, inA⟩ := mem_sUnion.mp first
  obtain ⟨B, hB, inB⟩ := mem_sUnion.mp last
  have propagate (C : family) : ∀ z ∈ C.val, Reach (⋃₀ family) x z := by
    have overlaps := chain ⟨A, hA⟩ C
    induction overlaps with
    | refl =>
      exact fun _ hz => .single (((convex A hA).segment_subset inA hz).trans
        (subset_sUnion_of_mem hA))
    | @tail U V _ common previous =>
      obtain ⟨w, left, right⟩ := common
      exact fun _ hz => .tail (previous w left)
        (((convex _ V.property).segment_subset right hz).trans (subset_sUnion_of_mem V.property))
  exact propagate ⟨B, hB⟩ y inB

end Linear

section Normed
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {S : Set E}

theorem exercise_11_10 {family : Set (Set E)} (chain : Chained family)
    (convex : ∀ C ∈ family, Convex ℝ C) : PolygonallyConnected (⋃₀ family) :=
  polygonalUnion chain convex
abbrev OverlapChainsOfConvexSetsHavePolygonallyConnectedUnion := @exercise_11_10

private theorem interpolateEdges (vertices : ℕ → E) (start : vertices 0 ∈ S) (n : ℕ)
    (links : ∀ i < n, segment ℝ (vertices i) (vertices (i+1)) ⊆ S) :
    ∃ f : ℝ → E, Continuous f ∧ (∀ t, f t ∈ S) ∧ f 0 = vertices 0 ∧ f n = vertices n ∧
      ∀ i < n, ∀ u : unitInterval, f (i + u.val) = Path.segment (vertices i) (vertices (i+1)) u := by
  induction n with
  | zero =>
    exact ⟨fun _ => vertices 0, continuous_const, fun _ => start, rfl, rfl,
      fun i less => (Nat.not_lt_zero i less).elim⟩
  | succ n previous =>
    obtain ⟨f, regular, inside, first, last, pieces⟩ :=
      previous fun i less => links i (Nat.lt_succ_of_lt less)
    let edge := Path.segment (vertices n) (vertices (n+1))
    let next (t : ℝ) := edge.extend (t-n)
    have smoothJoin : next n = f n := by
      unfold next
      rw [sub_self, edge.extend_zero, last]
    refine ⟨fun t => if t ≤ (n : ℝ) then f t else next t,
      continuous_if_le continuous_id' continuous_const regular.continuousOn
        (edge.continuous_extend.comp (continuous_id'.sub continuous_const)).continuousOn
        (fun t equal => by change t = (n : ℝ) at equal; subst t; exact smoothJoin.symm),
      ?_, by simp [first], ?_, ?_⟩
    · intro t
      change (if t ≤ (n : ℝ) then f t else next t) ∈ S
      split
      · exact inside t
      apply links n (Nat.lt_succ_self _)
      rw [← Path.range_segment, ← Path.extend_range]
      exact mem_range_self (t - n)
    · simp [next, edge, Path.extend_one]
    intro i less u
    change (if (i : ℝ) + u.val ≤ n then f (i + u.val) else next (i + u.val)) = _
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ less) with before | atEnd
    · have bound : (i : ℝ) + 1 ≤ n := by exact_mod_cast (Nat.succ_le_of_lt before)
      rw [if_pos (show (i : ℝ) + u.val ≤ n by linarith [u.property.2])]
      exact pieces i before u
    subst i
    have value : next ((n : ℝ) + u.val) = edge u := by
      unfold next
      rw [add_sub_cancel_left, edge.extend_extends']
    split
    · rename_i low
      have zero : (n : ℝ) + u.val = n := by linarith [u.property.1]
      rw [zero] at value ⊢
      exact smoothJoin.symm.trans value
    exact value

theorem p218_l51 {x y : E} {n : ℕ} {vertices : ℕ → E}
    (polygon : PolygonalConnection S x y n vertices) :
    ∃ f : C(unitInterval, E), f 0 = x ∧ f 1 = y ∧ range f ⊆ S ∧
      ∀ i < n, ∀ u : unitInterval, ∀ t : unitInterval,
        t.val = ((i : ℝ) + u.val) / n →
        f t = (1 - u.val) • vertices i + u.val • vertices (i+1) := by
  obtain ⟨first, last, inside, links⟩ := polygon
  obtain ⟨f, regular, stays, atZero, atEnd, pieces⟩ :=
    interpolateEdges vertices (inside 0 (Nat.zero_le _)) n links
  refine ⟨⟨fun t => f (t.val * n), regular.comp (continuous_subtype_val.mul continuous_const)⟩,
    ?_, ?_, range_subset_iff.mpr fun _ => stays _, ?_⟩
  · change f ((0 : ℝ) * n) = x
    rw [zero_mul, atZero, first]
  · change f ((1 : ℝ) * n) = y
    rw [one_mul, atEnd, last]
  intro i less u t time
  have positive : 0 < (n : ℝ) := by exact_mod_cast (Nat.zero_le i).trans_lt less
  change f (t.val * n) = _
  rw [time, div_mul_cancel₀ _ positive.ne', pieces i less u, Path.segment_apply,
    AffineMap.lineMap_apply_module]
abbrev EqualTimeStepsInterpolateEveryEdgeOfAPolygonalConnection := @p218_l51

theorem theorem_11_9_3 (polygonal : PolygonallyConnected S) :
    Pathwise S ∧ IsPreconnected S := by
  have paths : Pathwise S := by
    intro x hx y hy
    have route := (reachIff hx).mpr (polygonal x hx y hy)
    unfold Reach at route
    clear hy
    induction route with
    | refl => exact .refl hx
    | tail _ edge previous => exact previous.trans (.of_segment_subset edge)
  exact ⟨paths, isPreconnected_iff_preconnectedSpace.mpr
    (theorem_11_8_4 ((pathwiseSubtype S).mp paths))⟩
abbrev PolygonalConnectionsGivePathsAndConnectedness := @theorem_11_9_3

theorem p219_l08 :
    PolygonallyConnected (univ : Set ℝ) ∧
      ¬ @PathwiseConnected ℝ (Chapter01.example_1_1_7 ℝ).toSpace := by
  refine ⟨(example_11_9_2_convex convex_univ).1, ?_⟩
  letI := (Chapter01.example_1_1_7 ℝ).toSpace
  intro paths
  have allClopen := (Chapter04.example_4_3_6 ℝ).2.2
  rcases (theorem_11_1_1_ii ℝ).mp (theorem_11_8_4 paths) {0} (allClopen {0}) with empty | full
  · exact (singleton_nonempty (0 : ℝ)).ne_empty empty
  have member : (1 : ℝ) ∈ ({0} : Set ℝ) := by rw [full]; exact trivial
  exact one_ne_zero member
abbrev ADiscreteMetricCanDestroyPathsWithoutAffectingPolygonalConnections := p219_l08

def reachablePart (S : Set E) (x : E) := {y | y ∈ S ∧ Reach S x y}

theorem p219_l22 (opened : IsOpen S) {x u : E} (reached : u ∈ reachablePart S x) :
    ∃ r > 0, ∀ w ∈ ball u r, segment ℝ u w ⊆ S ∧ w ∈ reachablePart S x := by
  obtain ⟨r, positive, inside⟩ := Metric.isOpen_iff.mp opened u reached.1
  refine ⟨r, positive, fun w near => ?_⟩
  have link := ((convex_ball u r).segment_subset (mem_ball_self positive) near).trans inside
  exact ⟨link, inside near, .tail reached.2 link⟩
abbrev EveryNearbyPointAddsOnePermittedSegment := @p219_l22

theorem p219_l36 (opened : IsOpen S) (x : E) : IsOpen (reachablePart S x) := by
  apply Metric.isOpen_iff.mpr
  intro u reached
  obtain ⟨r, positive, extendsRoute⟩ := p219_l22 opened reached
  exact ⟨r, positive, fun w near => (extendsRoute w near).2⟩
abbrev ThePolygonallyReachablePartIsOpen := @p219_l36

theorem p219_l37 (opened : IsOpen S) (x : E) : IsOpen (S \ reachablePart S x) := by
  apply Metric.isOpen_iff.mpr
  intro p outside
  obtain ⟨r, positive, inside⟩ := Metric.isOpen_iff.mp opened p outside.1
  exact ⟨r, positive, fun _ near => ⟨inside near, fun reached =>
    outside.2 ⟨outside.1, .tail reached.2
      (((convex_ball p r).segment_subset near (mem_ball_self positive)).trans inside)⟩⟩⟩
abbrev UnreachablePointsAlsoFormAnOpenPart := @p219_l37

theorem theorem_11_9_4 (opened : IsOpen S) (connected : IsPreconnected S) :
    PolygonallyConnected S ∧ Pathwise S := by
  have polygonal : PolygonallyConnected S := by
    intro x hx y hy
    apply (reachIff hx).mp
    have cover : S ⊆ reachablePart S x ∪ (S \ reachablePart S x) :=
      fun _ member => or_iff_not_imp_left.mpr fun missed => ⟨member, missed⟩
    have separate : Disjoint (reachablePart S x) (S \ reachablePart S x) :=
      disjoint_left.mpr fun _ reached other => other.2 reached
    rcases connected.subset_or_subset (p219_l36 opened x) (p219_l37 opened x)
        separate cover with all | none
    · exact (all hy).2
    exact ((none hx).2 ⟨hx, .refl⟩).elim
  exact ⟨polygonal, (theorem_11_9_3 polygonal).1⟩
abbrev OpenConnectedNormedSubsetsArePolygonallyAndPathwiseConnected := @theorem_11_9_4

theorem p219_l11 (opened : IsOpen S) :
    (IsPreconnected S ↔ PolygonallyConnected S) ∧ (IsPreconnected S ↔ Pathwise S) :=
  ⟨⟨fun h => (theorem_11_9_4 opened h).1, fun h => (theorem_11_9_3 h).2⟩,
    ⟨fun h => (theorem_11_9_4 opened h).2, fun h => isPreconnected_iff_preconnectedSpace.mpr
      (theorem_11_8_4 ((pathwiseSubtype S).mp h))⟩⟩
abbrev TheThreeConnectednessTestsAgreeOnOpenNormedSubsets := @p219_l11

theorem p219_l13 {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (opened : IsOpen S) (connected : IsPreconnected S) {f : E → F}
    (zero : ∀ x ∈ S, HasFDerivAt f (0 : E →L[ℝ] F) x) :
    ∀ x ∈ S, ∀ y ∈ S, f x = f y :=
  fun _ hx _ hy => opened.is_const_of_fderiv_eq_zero connected
    (fun x hx => (zero x hx).differentiableAt.differentiableWithinAt)
    (fun x hx => (zero x hx).fderiv) hx hy
abbrev VanishingDerivativeOnAnOpenConnectedDomainForcesConstancy := @p219_l13

end Normed
end OSearcoid.MetricSpaces.Chapter11
