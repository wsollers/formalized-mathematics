import Kinsey.TopologyOfSurfaces.Chapter05.MeshClasses
import Kinsey.TopologyOfSurfaces.Chapter05.PolygonClasses
import Kinsey.TopologyOfSurfaces.Chapter05.Refinements
import Mathlib.Algebra.Field.ZMod

/-! The Euler characteristic and the existence of consistent directions do not depend on the
triangulation of a closed connected surface. Both are read off the standard polygon to which the
surface is homeomorphic. -/

namespace Kinsey.TopologyOfSurfaces.Chapter05
open Chapter04 Chapter04.Words EdgeValues Differences Module

variable {T : Fin m → Corners n}

private instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
private instance : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

/-- The triangles of a closed connected surface know the characteristic and the kind of its
standard polygon. -/
theorem mesh_type (up : ∀ i, Rising (T i)) (root : Fin m)
    (h : ClosedSurfaceIncidence fun i => corners (T i)) {a : Normal} (ha : a.holes = 0)
    (e : Space T ≃ₜ Pasted [a.word]) :
    (meshEuler fun i => corners (T i)) = a.chi ∧ (Directed T ↔ a.twisted = false) := by
  have hc : PreconnectedSpace (Space T) := by
    have : ConnectedSpace (Pasted [a.word]) := one_connected _
    exact e.symm.surjective.denseRange.preconnectedSpace e.symm.continuous
  have two : ((2 : ZMod 3)) ≠ 0 := by decide
  have c2 := mesh_classes (K := ZMod 2) up root h hc
  have c3 := mesh_classes (K := ZMod 3) up root h hc
  rw [mod_two up h (space_linked h hc) root,(invariant (K := ZMod 2) e).finrank_eq] at c2
  rw [(invariant (K := ZMod 3) e).finrank_eq] at c3
  have d := directed_rank (K := ZMod 3) two up h (space_linked h hc) root
  obtain ⟨t,g,l,pos⟩ := a
  change l = 0 at ha
  subst l
  cases t with
  | true =>
    have hg : 0 < g := pos rfl
    change (finrank (ZMod 2) (Differences.Classes (Pasted [CrosscapWord g]) (ZMod 2)) : ℤ) = _ at c2
    change (finrank (ZMod 3) (Differences.Classes (Pasted [CrosscapWord g]) (ZMod 3)) : ℤ) = _ at c3
    rw [crosscap_two hg] at c2
    have b := crosscap_odd two hg
    have chi : (Normal.mk true g 0 pos).chi = 2 - g := by simp [Normal.chi]
    refine ⟨by rw [chi]; push_cast at c2; linarith,?_⟩
    simp only [Bool.true_eq_false,iff_false]
    intro hd
    rw [d.1 hd] at c3
    push_cast at c2 c3
    omega
  | false =>
    have chi : (Normal.mk false g 0 pos).chi = 2 - 2*g := by simp [Normal.chi]
    rw [chi]
    have r (p : ℕ) [Fact p.Prime] :
        finrank (ZMod p) (Differences.Classes (Pasted [(Normal.mk false g 0 pos).word]) (ZMod p)) = 2*g := by
      rcases Nat.eq_zero_or_pos g with rfl | hg
      · exact sphere_classes (ZMod p)
      · have : (Normal.mk false g 0 pos).word = HandleWord g := by
          simp [Normal.word,hg.ne']
        rw [this]
        exact handle_classes p hg
    rw [r 2] at c2
    rw [r 3] at c3
    push_cast at c2 c3
    refine ⟨by linarith,?_⟩
    simp only [iff_true]
    by_contra hd
    rw [d.2 hd] at c3
    push_cast at c3
    omega

/-- Every triangulated closed surface is listed by triangles with increasing corners. -/
lemma rising_labels {X : Type} [TopologicalSpace X] (T : Triangulation (Fin m) (Fin n) X)
    (h : TriangulatedSurface T) :
    ∃ S : Fin m → Corners n, (∀ i, Rising (S i)) ∧ T.labels = fun i => corners (S i) := by
  choose S up hS using fun i => rising_triple (h.1 i)
  exact ⟨S,up,funext hS⟩

lemma surface_root {X : Type} [TopologicalSpace X] [Nonempty X]
    (T : Triangulation (Fin m) (Fin n) X) : Nonempty (Fin m) := by
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  obtain ⟨i,_⟩ := Set.iUnion_eq_univ_iff.mp T.cover x
  exact ⟨i⟩

/-- The count of a triangulation is the characteristic of the standard polygon. -/
theorem triangulated_chi {X : Type} [TopologicalSpace X] [ConnectedSpace X]
    [T2Space X] (T : Triangulation (Fin m) (Fin n) X) (h : TriangulatedSurface T) {a : Normal}
    (ha : a.holes = 0) (e : X ≃ₜ Pasted [a.word]) : meshEuler T.labels = a.chi := by
  obtain ⟨S,up,hS⟩ := rising_labels T h
  obtain ⟨root⟩ := surface_root T
  obtain ⟨f⟩ := meshCoordinates T
  have k : ClosedSurfaceIncidence T.labels := h
  rw [hS] at f k ⊢
  exact (mesh_type up root k ha (f.symm.trans e)).1

/-- Theorem 5.13 for triangulations of closed surfaces: the count does not depend on the
triangulation. -/
theorem theorem_5_13_triangulated {X Y : Type} [TopologicalSpace X] [ConnectedSpace X] [T2Space X]
    [TopologicalSpace Y] [ConnectedSpace Y] [T2Space Y]
    (S : Triangulation (Fin m) (Fin n) X) (hS : TriangulatedSurface S)
    (T : Triangulation (Fin m') (Fin n') Y) (hT : TriangulatedSurface T) (e : X ≃ₜ Y) :
    meshEuler S.labels = meshEuler T.labels := by
  obtain ⟨a,ha,⟨f⟩⟩ := triangulated_normal T hT
  rw [triangulated_chi S hS ha (e.trans f),triangulated_chi T hT ha f]

/-- Theorem 5.14 for triangulated closed surfaces. They are homeomorphic exactly when the counts
agree and the triangles of both, or of neither, can be directed consistently. -/
theorem theorem_5_14_triangulated {X Y : Type} [TopologicalSpace X] [ConnectedSpace X] [T2Space X]
    [TopologicalSpace Y] [ConnectedSpace Y] [T2Space Y]
    (S : Triangulation (Fin m) (Fin n) X) (hS : TriangulatedSurface S)
    (T : Triangulation (Fin m') (Fin n') Y) (hT : TriangulatedSurface T)
    {s : Fin m → Corners n} (us : ∀ i, Rising (s i)) (es : S.labels = fun i => corners (s i))
    {t : Fin m' → Corners n'} (ut : ∀ i, Rising (t i)) (et : T.labels = fun i => corners (t i)) :
    Nonempty (X ≃ₜ Y) ↔
      meshEuler S.labels = meshEuler T.labels ∧ (Directed s ↔ Directed t) := by
  obtain ⟨a,ha,⟨e⟩⟩ := triangulated_normal S hS
  obtain ⟨b,hb,⟨f⟩⟩ := triangulated_normal T hT
  obtain ⟨i⟩ := surface_root S
  obtain ⟨j⟩ := surface_root T
  obtain ⟨g⟩ := meshCoordinates S
  obtain ⟨k⟩ := meshCoordinates T
  have iS : ClosedSurfaceIncidence S.labels := hS
  have iT : ClosedSurfaceIncidence T.labels := hT
  rw [es] at g iS ⊢
  rw [et] at k iT ⊢
  have p := mesh_type us i iS ha (g.symm.trans e)
  have q := mesh_type ut j iT hb (k.symm.trans f)
  have same : Nonempty (X ≃ₜ Y) ↔ a = b := by
    rw [← p096_l07 ha hb]
    exact ⟨fun ⟨u⟩ => ⟨(e.symm.trans u).trans f⟩,fun ⟨u⟩ => ⟨(e.trans u).trans f.symm⟩⟩
  rw [same,theorem_5_14_normal a b ha hb,p.1,q.1,p.2,q.2]
  refine and_congr_right fun _ => ?_
  cases a.twisted <;> cases b.twisted <;> simp

end Kinsey.TopologyOfSurfaces.Chapter05
