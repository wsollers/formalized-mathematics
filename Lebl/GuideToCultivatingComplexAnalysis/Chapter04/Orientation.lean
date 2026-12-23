import Lebl.GuideToCultivatingComplexAnalysis.Chapter04.Charts

noncomputable section
namespace Lebl.GuideToCultivatingComplexAnalysis.Chapter04
open Set Bornology Chapter03
open scoped Classical Topology
variable {U S D C : Set ℂ} {p : ℂ}

private lemma closedTrace (curve : JordanTrace S) : IsClosed S := by
  obtain ⟨γ, a, b, loop, rfl⟩ := curve
  exact (isCompact_Icc.image_of_continuousOn (p052_l28 loop.1.1)).isClosed

private lemma componentAt {F : Set ℂ} (region : D ∈ openRegions F) (point : p ∈ D) :
    D = connectedComponentIn F p := by
  obtain ⟨x, _, rfl⟩ := region
  exact connectedComponentIn_eq point

private lemma regionSub {F : Set ℂ} (region : D ∈ openRegions F) : D ⊆ F := by
  obtain ⟨x, _, rfl⟩ := region
  exact connectedComponentIn_subset _ _

private lemma adjacentOutside (domain : PiecewiseBoundary U)
    (first : D ∈ openRegions (closure U)ᶜ) (second : C ∈ openRegions (closure U)ᶜ)
    (point : p ∈ frontier U) (left : p ∈ frontier D) (right : p ∈ frontier C) : D = C := by
  obtain ⟨W, openW, here, _, connected⟩ := adjacentSide domain point
  obtain ⟨z, near, outside⟩ := mem_closure_iff_nhds.mp (domain.2.2.2 point) _ (openW.mem_nhds here)
  exact (componentAt first (sideWithin first connected openW here left ⟨near, outside⟩)).trans
    (componentAt second (sideWithin second connected openW here right ⟨near, outside⟩)).symm

private lemma outsideTouches (domain : PiecewiseBoundary U) (connected : IsConnected U)
    (region : D ∈ openRegions (closure U)ᶜ) :
    ∃ p ∈ frontier U, p ∈ frontier D := by
  obtain ⟨x, hx, rfl⟩ := region
  obtain ⟨y, hy⟩ := connected.nonempty
  have proper : connectedComponentIn (closure U)ᶜ x ≠ univ := fun eq =>
    connectedComponentIn_subset _ _ (show y ∈ connectedComponentIn (closure U)ᶜ x by
      rw [eq]; trivial) (subset_closure hy)
  obtain ⟨p, hp⟩ := nonempty_frontier_iff.mpr
    ⟨⟨x, mem_connectedComponentIn hx⟩, proper⟩
  refine ⟨p, ⟨componentFrontier isClosed_closure hx hp, ?_⟩, hp⟩
  intro inside
  obtain ⟨z, inU, outside⟩ := mem_closure_iff_nhds.mp hp.1 _
    (domain.2.1.mem_nhds (interior_subset inside))
  exact connectedComponentIn_subset _ _ outside (subset_closure inU)

-- The side of S opposite the connected domain is a whole component
-- of the complement of its closure. Its frontier recovers S.
private lemma oppositeComponent (curve : JordanTrace S) (boundary : S ⊆ frontier U)
    (side : D ∈ openRegions Sᶜ) (apart : Disjoint D U) :
    D ∈ openRegions (closure U)ᶜ ∧ frontier D = S := by
  have closed := closedTrace curve
  obtain ⟨γ, a, b, loop, rfl⟩ := curve
  obtain ⟨x, hx, rfl⟩ := side
  have whole : connectedComponentIn (γ '' Icc a b)ᶜ x ⊆ (closure U)ᶜ := by
    intro z hz there
    obtain ⟨y, inside, inU⟩ := mem_closure_iff_nhds.mp there _
      (closed.isOpen_compl.connectedComponentIn.mem_nhds hz)
    exact disjoint_left.mp apart inside inU
  have connected : IsConnected (γ '' Icc a b) :=
    (isConnected_Icc (Pieces.lt loop.1.1).le).image _ (p052_l28 loop.1.1)
  have contains := whole (mem_connectedComponentIn hx)
  refine ⟨⟨x, contains, Subset.antisymm ?_ ?_⟩, p119_l31 closed connected (loopTwoSided loop) hx⟩
  · exact isPreconnected_connectedComponentIn.subset_connectedComponentIn
      (mem_connectedComponentIn contains) ((connectedComponentIn_subset _ _).trans
        (compl_subset_compl.mpr (boundary.trans frontier_subset_closure)))
  · exact isPreconnected_connectedComponentIn.subset_connectedComponentIn
      (mem_connectedComponentIn hx) whole

structure OrientedLoop (U S : Set ℂ) (w : ℤ × Track univ) (D : Set ℂ) : Prop where
  simple : SimpleLoop w.2.curve w.2.start w.2.stop
  traceEq : w.2.trace = S
  once : w.1 = 1 ∨ w.1 = -1
  outside : D ∈ openRegions (closure U)ᶜ
  boundary : frontier D = S
  position : ∀ z ∈ U, if IsBounded D then JordanExterior S (connectedComponentIn Sᶜ z)
    else JordanInterior S (connectedComponentIn Sᶜ z)
  index : ∀ z ∉ S, Winding [w] z =
    (if IsBounded D then 0 else 1) - (if z ∈ D then 1 else 0)

private lemma chooseOrientation (domain : PiecewiseBoundary U) (connected : IsConnected U)
    (curve : JordanTrace S) (boundary : S ⊆ frontier U) :
    ∃ w D, OrientedLoop U S w D := by
  obtain ⟨γ, a, b, loop, eq⟩ := curve
  subst S
  let K := γ '' Icc a b
  have avoids : U ⊆ Kᶜ := fun _ h k => (boundary k).2 (domain.2.1.interior_eq.symm ▸ h)
  obtain ⟨inner, outer, ⟨⟨x, hx, innerEq⟩, bounded⟩,
    ⟨⟨y, hy, outerEq⟩, unbounded⟩, distinct, cover, unit, zero⟩ := theorem_4_7_3 loop
  have left : inner ∈ openRegions Kᶜ := ⟨x, hx, innerEq.symm⟩
  have right : outer ∈ openRegions Kᶜ := ⟨y, hy, outerEq.symm⟩
  have separate : Disjoint inner outer := disjoint_left.mpr fun _ hi ho =>
    distinct ((componentAt left hi).trans (componentAt right ho).symm)
  have split (z) (hz : z ∉ K) : z ∈ inner ∨ z ∈ outer := by
    have here : z ∈ connectedComponentIn Kᶜ z := mem_connectedComponentIn hz
    exact (cover z hz).imp (fun e => e.subset here) (fun e => e.subset here)
  let track : Track univ := ⟨a, b, γ, loop.1.1, fun _ _ => trivial⟩
  have signed : ∃ n : ℤ, (n = 1 ∨ n = -1) ∧
      ∀ z ∈ inner, Winding [(n,track)] z = 1 := by
    rcases unit with positive | negative
    · exact ⟨1, .inl rfl, positive⟩
    · refine ⟨-1, .inr rfl, fun z hz => ?_⟩
      have one := negative z hz
      simp [Winding, definition_4_1_1, Along, p058_l90, loopChain, track] at one ⊢
      rw [one, neg_neg]
  obtain ⟨n, once, positive⟩ := signed
  have vanishes (z) (hz : z ∈ outer) : Winding [(n,track)] z = 0 := by
    rcases once with rfl | rfl
    · exact zero z hz
    · simpa [Winding, definition_4_1_1, Along, p058_l90, loopChain, track] using zero z hz
  obtain ⟨u, hu⟩ := connected.nonempty
  have near := connected.isPreconnected.subset_connectedComponentIn hu avoids
  rcases cover u (avoids hu) with inInner | inOuter
  · rw [inInner] at near
    obtain ⟨outside, frontierEq⟩ := oppositeComponent ⟨γ, a, b, loop, rfl⟩ boundary right
      (separate.symm.mono_right near)
    refine ⟨(n,track), outer, loop, rfl, once, outside, frontierEq, ?_, ?_⟩
    · intro z hz
      rw [if_neg unbounded, ← componentAt left (near hz)]
      exact ⟨⟨x, hx, innerEq⟩, bounded⟩
    intro z hz
    rw [if_neg unbounded]
    rcases split z hz with inside | exterior
    · rw [positive z inside, if_neg (disjoint_left.mp separate inside), sub_zero]
    · rw [vanishes z exterior, if_pos exterior, sub_self]
  · rw [inOuter] at near
    obtain ⟨outside, frontierEq⟩ := oppositeComponent ⟨γ, a, b, loop, rfl⟩ boundary left
      (separate.mono_right near)
    have reverse : -n = 1 ∨ -n = -1 := by omega
    refine ⟨(-n,track), inner, loop, rfl, reverse, outside, frontierEq, ?_, ?_⟩
    · intro z hz
      rw [if_pos bounded, ← componentAt right (near hz)]
      exact ⟨⟨y, hy, outerEq⟩, unbounded⟩
    intro z hz
    have sign : Winding [(-n,track)] z = -Winding [(n,track)] z := by
      simp [Winding, definition_4_1_1, Along, p058_l90]
    rw [sign, if_pos bounded]
    rcases split z hz with inside | exterior
    · rw [positive z inside, if_pos inside, zero_sub]
    · rw [vanishes z exterior, if_neg (disjoint_left.mp separate.symm exterior), sub_zero, neg_zero]

variable {B : Finset (Set ℂ)} {w : Set ℂ → ℤ × Track univ} {other : Set ℂ → Set ℂ}

private lemma exteriorLoop (domain : PiecewiseBoundary U) (connected : IsConnected U)
    (boundary : frontier U = ⋃ S ∈ B, S)
    (assigned : ∀ S ∈ B, OrientedLoop U S (w S) (other S))
    (region : C ∈ openRegions (closure U)ᶜ) : ∃ S ∈ B, other S = C := by
  obtain ⟨p, onBoundary, touches⟩ := outsideTouches domain connected region
  obtain ⟨S, member, onS⟩ := mem_iUnion₂.mp (boundary.subset onBoundary)
  have chosen := assigned S member
  exact ⟨S, member, adjacentOutside domain chosen.outside region onBoundary
    (chosen.boundary.symm.subset onS) touches⟩

private lemma uniqueOutside {S T : Set ℂ} (first : OrientedLoop U S (w S) (other S))
    (second : OrientedLoop U T (w T) (other T)) (hs : p ∈ other S) (ht : p ∈ other T) :
    S = T := by
  have eq := (componentAt first.outside hs).trans (componentAt second.outside ht).symm
  rw [← first.boundary, ← second.boundary, eq]

def boundaryChain (B : Finset (Set ℂ)) (w : Set ℂ → ℤ × Track univ) := B.toList.map w

lemma boundarySum (B : Finset (Set ℂ)) (w : Set ℂ → ℤ × Track univ) (z : ℂ) :
    Winding (boundaryChain B w) z = ∑ S ∈ B, Winding [w S] z := by
  simp only [boundaryChain, Winding, definition_4_1_1, Along, p058_l90,
    List.map_map, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    Function.comp_def]
  rw [← List.sum_toFinset _ B.nodup_toList, Finset.toList_toFinset, Finset.mul_sum]

theorem p120_l17 (domain : PiecewiseBoundary U) (connected : IsConnected U)
    (loops : ∀ S ∈ B, JordanTrace S) (boundary : frontier U = ⋃ S ∈ B, S) :
    ∃ (w : Set ℂ → ℤ × Track univ) (other : Set ℂ → Set ℂ), ∃ outer ∈ B,
      (∀ S ∈ B, OrientedLoop U S (w S) (other S)) ∧
      (∀ S ∈ B, IsBounded (other S) ↔ S ≠ outer) ∧
      (∀ z ∈ U, Winding (boundaryChain B w) z = 1) := by
  obtain ⟨V, ⟨⟨x, hx, eq⟩, unbounded⟩, unique⟩ := p095_l68 domain.1.isCompact_closure
  have region : V ∈ openRegions (closure U)ᶜ := ⟨x, hx, eq.symm⟩
  have onBoundary (S) (member : S ∈ B) : S ⊆ frontier U :=
    fun _ h => boundary.symm.subset (mem_iUnion₂.mpr ⟨S, member, h⟩)
  obtain ⟨p, edge, _⟩ := outsideTouches domain connected region
  obtain ⟨T, hT, _⟩ := mem_iUnion₂.mp (boundary.subset edge)
  obtain ⟨base, _, _⟩ := chooseOrientation domain connected (loops T hT) (onBoundary T hT)
  have chooseLoop (S : Set ℂ) : ∃ w D, S ∈ B → OrientedLoop U S w D := by
    by_cases member : S ∈ B
    · obtain ⟨term, D, oriented⟩ := chooseOrientation domain connected (loops S member)
        (onBoundary S member)
      exact ⟨term, D, fun _ => oriented⟩
    exact ⟨base, ∅, fun h => (member h).elim⟩
  choose w other assigned using chooseLoop
  obtain ⟨outer, member, exterior⟩ := exteriorLoop domain connected boundary assigned region
  have holes (S) (hs : S ∈ B) : IsBounded (other S) ↔ S ≠ outer := by
    constructor
    · rintro bounded rfl
      exact unbounded (exterior ▸ bounded)
    · intro different
      by_contra alsoExterior
      obtain ⟨y, hy, hy'⟩ := (assigned S hs).outside
      have same := unique (other S) ⟨⟨y, hy, hy'.symm⟩, alsoExterior⟩
      exact different ((assigned S hs).boundary.symm.trans
        ((congrArg frontier (same.trans exterior.symm)).trans (assigned outer member).boundary))
  refine ⟨w, other, outer, member, assigned, holes, ?_⟩
  intro z inside
  have index (S) (hs : S ∈ B) : Winding [w S] z = if S = outer then 1 else 0 := by
    have oriented := assigned S hs
    have avoids : z ∉ S := fun hit =>
      (onBoundary S hs hit).2 (domain.2.1.interior_eq.symm ▸ inside)
    have notOutside : z ∉ other S := fun hit =>
      regionSub oriented.outside hit (subset_closure inside)
    rw [oriented.index z avoids, if_neg notOutside, sub_zero, holes S hs]
    simp
  rw [boundarySum, Finset.sum_congr rfl index]
  simp [member]

abbrev OuterBoundaryIndex := @p120_l17

theorem p121_l03 (domain : PiecewiseBoundary U) (connected : IsConnected U)
    (boundary : frontier U = ⋃ S ∈ B, S)
    (assigned : ∀ S ∈ B, OrientedLoop U S (w S) (other S))
    {outer : Set ℂ} (member : outer ∈ B)
    (holes : ∀ S ∈ B, IsBounded (other S) ↔ S ≠ outer)
    {z : ℂ} (outside : z ∉ closure U) :
    (z ∉ other outer → ∃! S ∈ B, S ≠ outer ∧ z ∈ other S) ∧
      Winding (boundaryChain B w) z = 0 := by
  have region : connectedComponentIn (closure U)ᶜ z ∈ openRegions (closure U)ᶜ :=
    ⟨z, outside, rfl⟩
  obtain ⟨T, hT, eq⟩ := exteriorLoop domain connected boundary assigned region
  have here : z ∈ other T := eq.symm.subset (mem_connectedComponentIn outside)
  have unique (S) (hs : S ∈ B) (hit : z ∈ other S) : S = T :=
    uniqueOutside (assigned S hs) (assigned T hT) hit here
  constructor
  · intro inside
    exact ⟨T, ⟨hT, fun same => inside (same ▸ here), here⟩, fun S h => unique S h.1 h.2.2⟩
  have index (S) (hs : S ∈ B) : Winding [w S] z =
      (if S = outer then 1 else 0) - (if S = T then 1 else 0) := by
    have oriented := assigned S hs
    have avoids : z ∉ S := fun hit => outside (frontier_subset_closure
      (boundary.symm.subset (mem_iUnion₂.mpr ⟨S, hs, hit⟩)))
    have iffHit : z ∈ other S ↔ S = T := ⟨unique S hs, fun same => same.symm ▸ here⟩
    rw [oriented.index z avoids, holes S hs, iffHit]
    by_cases isOuter : S = outer <;> by_cases same : S = T <;> simp [isOuter, same]
  rw [boundarySum, Finset.sum_congr rfl index, Finset.sum_sub_distrib]
  simp [member, hT]

abbrev UniqueHoleCancellation := @p121_l03

private lemma frontierSub (domain : PiecewiseBoundary U) (region : C ∈ openRegions U) :
    frontier C ⊆ frontier U := by
  obtain ⟨x, hx, rfl⟩ := region
  have avoid := componentFrontier domain.2.1.isClosed_compl (show x ∉ Uᶜ from not_not.mpr hx)
  rw [compl_compl] at avoid
  exact fun _ h => ⟨closure_mono (connectedComponentIn_subset _ _) h.1,
    fun inside => avoid h (interior_subset inside)⟩

-- Assign each loop to its unique adjacent component before orienting it.
private lemma componentLoops (domain : PiecewiseBoundary U) (loops : ∀ S ∈ B, JordanTrace S)
    (boundary : frontier U = ⋃ S ∈ B, S) :
    ∃ owner : Set ℂ → Set ℂ, (∀ S ∈ B, owner S ∈ openRegions U) ∧
      ∀ C ∈ openRegions U, frontier C = ⋃ S ∈ B.filter (fun S => owner S = C), S := by
  have adjacent (S) (hS : S ∈ B) := (p120_l10 domain).1 S (loops S hS)
    (fun _ hit => boundary.symm.subset (mem_iUnion₂.mpr ⟨S, hS, hit⟩))
  have select (S : Set ℂ) : ∃ C, S ∈ B → C ∈ openRegions U ∧ S ⊆ frontier C := by
    by_cases member : S ∈ B
    · obtain ⟨C, hc, _⟩ := adjacent S member
      exact ⟨C, fun _ => hc⟩
    exact ⟨∅, fun h => (member h).elim⟩
  choose owner assigned using select
  refine ⟨owner, fun S hS => (assigned S hS).1, ?_⟩
  intro C region
  ext p
  constructor
  · intro hp
    have sub := frontierSub domain region
    obtain ⟨S, member, hit⟩ := mem_iUnion₂.mp (boundary.subset (sub hp))
    have eq := (adjacentRegion domain (sub hp)).unique
      ⟨(assigned S member).1, (assigned S member).2 hit⟩ ⟨region, hp⟩
    exact mem_iUnion₂.mpr ⟨S, Finset.mem_filter.mpr ⟨member, eq⟩, hit⟩
  · intro hp
    obtain ⟨S, hS, hit⟩ := mem_iUnion₂.mp hp
    obtain ⟨member, rfl⟩ := Finset.mem_filter.mp hS
    exact (assigned S member).2 hit

def SingleLoop (S : Set ℂ) (term : ℤ × Track univ) :=
  SimpleLoop term.2.curve term.2.start term.2.stop ∧ term.2.trace = S ∧
    (term.1 = 1 ∨ term.1 = -1)

private lemma orientComponents (domain : PiecewiseBoundary U)
    (loops : ∀ S ∈ B, JordanTrace S) (owner : Set ℂ → Set ℂ)
    (boundary : ∀ C ∈ openRegions U, frontier C = ⋃ S ∈ B.filter (fun S => owner S = C), S)
    (C : Set ℂ) :
    ∃ terms : Set ℂ → ℤ × Track univ, C ∈ openRegions U →
      (∀ S ∈ B.filter (fun S => owner S = C), SingleLoop S (terms S)) ∧
      ∀ z ∉ frontier U, Winding (boundaryChain (B.filter (fun S => owner S = C)) terms) z =
        if z ∈ C then 1 else 0 := by
  by_cases region : C ∈ openRegions U
  · have piecewise := (p120_l10 domain).2.2 C region
    have connected : IsConnected C := by
      obtain ⟨x, hx, rfl⟩ := region
      exact ⟨⟨x, mem_connectedComponentIn hx⟩, isPreconnected_connectedComponentIn⟩
    obtain ⟨terms, other, outer, member, assigned, holes, inside⟩ :=
      p120_l17 piecewise connected (fun S hs => loops S (Finset.mem_filter.mp hs).1)
        (boundary C region)
    refine ⟨terms, fun _ => ⟨fun S hs => ⟨(assigned S hs).simple, (assigned S hs).traceEq,
      (assigned S hs).once⟩, ?_⟩⟩
    intro z away
    split
    · exact inside z ‹z ∈ C›
    · rename_i outside
      have notOn : z ∉ frontier C := fun hit => away (frontierSub domain region hit)
      exact (p121_l03 piecewise connected (boundary C region) assigned member holes
        (z := z) (fun h => notOn ⟨h, fun i => outside (interior_subset i)⟩)).2
  · exact ⟨fun _ => (1, circleTrack (p := 0) zero_lt_one (subset_univ _)),
      fun h => (region h).elim⟩

theorem orientGivenLoops (domain : PiecewiseBoundary U) (loops : ∀ S ∈ B, JordanTrace S)
    (boundary : frontier U = ⋃ S ∈ B, S) :
    ∃ w : Set ℂ → ℤ × Track univ, (∀ S ∈ B, SingleLoop S (w S)) ∧
      OrientedBoundary U (boundaryChain B w) := by
  obtain ⟨owner, assigned, frame⟩ := componentLoops domain loops boundary
  choose terms oriented using orientComponents domain loops owner frame
  let w := fun S => terms (owner S) S
  have once (S) (hs : S ∈ B) : SingleLoop S (w S) :=
    (oriented (owner S) (assigned S hs)).1 S (Finset.mem_filter.mpr ⟨hs, rfl⟩)
  have cycle : Cycle (boundaryChain B w) := by
    refine ⟨_, fun _ _ => rfl, ?_⟩
    intro term hterm
    obtain ⟨S, hs, rfl⟩ := List.mem_map.mp hterm
    exact (once S (Finset.mem_toList.mp hs)).1.1.2
  have traceEq : trace (boundaryChain B w) = frontier U := by
    rw [boundary]
    ext z
    constructor
    · intro hit
      obtain ⟨term, hterm, onTerm⟩ := mem_iUnion₂.mp hit
      obtain ⟨S, hs, rfl⟩ := List.mem_map.mp hterm
      have member := Finset.mem_toList.mp hs
      exact mem_iUnion₂.mpr ⟨S, member, (once S member).2.1.subset onTerm⟩
    · intro hit
      obtain ⟨S, hs, onS⟩ := mem_iUnion₂.mp hit
      exact mem_iUnion₂.mpr ⟨w S, List.mem_map.mpr ⟨S, Finset.mem_toList.mpr hs, rfl⟩,
        (once S hs).2.1.symm.subset onS⟩
  let regions := (p120_l10 domain).2.1.toFinset
  have inRegions {C} : C ∈ regions ↔ C ∈ openRegions U := by simp [regions]
  have included (S) (hs : S ∈ B) : owner S ∈ regions :=
    inRegions.mpr (assigned S hs)
  have total (z) (away : z ∉ frontier U) :
      Winding (boundaryChain B w) z = ∑ C ∈ regions, if z ∈ C then 1 else 0 := by
    rw [boundarySum, ← Finset.sum_fiberwise_of_maps_to included]
    apply Finset.sum_congr rfl
    intro C hc
    rw [← (oriented C (inRegions.mp hc)).2 z away, boundarySum]
    apply Finset.sum_congr rfl
    intro S hs
    simp only [w, (Finset.mem_filter.mp hs).2]
  refine ⟨w, once, cycle, traceEq, ?_, ?_⟩
  · intro z hz
    have away : z ∉ frontier U := fun h => h.2 (domain.2.1.interior_eq.symm ▸ hz)
    rw [total z away, Finset.sum_eq_single (connectedComponentIn U z)]
    · exact if_pos (mem_connectedComponentIn hz)
    · intro C hc different
      exact if_neg fun hit => different (componentAt (inRegions.mp hc) hit)
    · intro absent
      exact (absent (inRegions.mpr ⟨z, hz, rfl⟩)).elim
  · intro z hz
    rw [total z (fun h => hz h.1)]
    exact Finset.sum_eq_zero fun C hc =>
      if_neg fun hit => hz (subset_closure (regionSub (inRegions.mp hc) hit))

theorem proposition_4_7_4 (domain : PiecewiseBoundary U) :
    ∃ (B : Finset (Set ℂ)) (w : Set ℂ → ℤ × Track univ),
      (∀ S ∈ B, SingleLoop S (w S)) ∧
      (∀ S ∈ B, ∀ T ∈ B, S ≠ T → Disjoint S T) ∧
      frontier U = (⋃ S ∈ B, S) ∧ OrientedBoundary U (boundaryChain B w) := by
  obtain ⟨B, loops, apart, boundary⟩ := domain.2.2.1
  obtain ⟨w, once, oriented⟩ := orientGivenLoops domain loops boundary
  exact ⟨B, w, once, apart, boundary, oriented⟩

abbrev OrientPiecewiseBoundary := @proposition_4_7_4

end Lebl.GuideToCultivatingComplexAnalysis.Chapter04
