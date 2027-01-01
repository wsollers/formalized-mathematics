import Kinsey.TopologyOfSurfaces.Chapter05.Solids
import Kinsey.TopologyOfSurfaces.Chapter05.SolidTables
import Kinsey.TopologyOfSurfaces.Chapter05.PastedMaps
import Kinsey.TopologyOfSurfaces.Chapter07.SphereCovers

/-! The five Platonic solids exist and are the only regular polyhedra homeomorphic to a sphere. -/

namespace Kinsey.TopologyOfSurfaces.Chapter05
open Function Finset Chapter04 Chapter04.Words FlagTables

/-- The listed solid with `n` sides to a face and `m` faces at a vertex. -/
def platonic : ℕ → ℕ → List (List ℕ)
  | 3, 3 => tetrahedron
  | 4, 3 => cube
  | 3, 4 => octahedron
  | 3, 5 => icosahedron
  | 5, 3 => dodecahedron
  | _, _ => []

section Shells
variable (F : List (List ℕ)) (v e f n m : ℕ)

def edgeList : List ℕ := ((outline F).flatten.map Mark.label).dedup
def sideNames (j : ℕ) : List ℕ := ((outline F).getD j []).map Mark.label
def listedCorners (j : Fin f) : Finset (Fin v) := univ.filter fun a => a.val ∈ F.getD j.val []
def listedSides (j : Fin f) : Finset (Fin e) := univ.filter fun i => (edgeList F).getD i.val 0 ∈ sideNames F j
/-- Two corners of a face at the ends of one of its sides. -/
def nextCorner (j : Fin f) (a b : Fin v) : Prop := a ≠ b ∧ 20*min a.val b.val+max a.val b.val ∈ sideNames F j
/-- Two faces with a common side ending at `a`. -/
def nextFace (a : Fin v) (j k : Fin f) : Prop := j ≠ k ∧ ∃ i : Fin e, i ∈ listedSides F e f j ∧ i ∈ listedSides F e f k ∧
  ((edgeList F).getD i.val 0/20 = a.val ∨ (edgeList F).getD i.val 0%20 = a.val)

instance (j : Fin f) : DecidableRel (nextCorner F v f j) := fun _ _ => inferInstanceAs (Decidable (_ ∧ _))
instance (a : Fin v) : DecidableRel (nextFace F v e f a) := fun _ _ => inferInstanceAs (Decidable (_ ∧ _))

def ShellChecks : Prop :=
  (∀ i, (univ.filter fun j => i ∈ listedSides F e f j).card = 2) ∧
  (∀ j, (listedCorners F v f j).card = n ∧ (listedSides F e f j).card = n ∧
    ∀ a ∈ listedCorners F v f j, ((listedCorners F v f j).filter (nextCorner F v f j a)).card = 2) ∧
  ∀ a, (univ.filter fun j => a ∈ listedCorners F v f j).card = m ∧
    ∀ j ∈ univ.filter (fun j => a ∈ listedCorners F v f j),
      ((univ.filter fun j => a ∈ listedCorners F v f j).filter (nextFace F v e f a j)).card = 2

instance : Decidable (ShellChecks F v e f n m) := inferInstanceAs (Decidable (_ ∧ _))

lemma polygon_order {A : Type} {s : Finset A} (hs : s.Nonempty) (r : A → A → Prop) [DecidableRel r]
    (sym : ∀ a b, r a b → r b a) (irr : ∀ a, ¬ r a a) (h : ∀ a ∈ s, (s.filter (r a)).card = 2) :
    HasPolygonOrder s := by
  let G : SimpleGraph ↥s := { Adj x y := r x y, symm := ⟨fun x y => sym x y⟩, loopless := ⟨fun x => irr x⟩ }
  refine ⟨hs,G,fun x y => inferInstanceAs (Decidable (r x y)),fun x => ?_⟩
  rw [← SimpleGraph.card_neighborFinset_eq_degree,← h x x.2]
  refine card_bij (fun y _ => y.1) (fun y hy => ?_) (fun _ _ _ _ => Subtype.ext) fun y hy => ?_
  · exact mem_filter.mpr ⟨y.2,(SimpleGraph.mem_neighborFinset _ _ _).mp hy⟩
  · obtain ⟨h1,h2⟩ := mem_filter.mp hy
    exact ⟨⟨y,h1⟩,(SimpleGraph.mem_neighborFinset _ _ _).mpr h2,rfl⟩

/-- A listed solid that passes is a regular polyhedron in the sense of Definition 5.11. -/
theorem listed_shell {F : List (List ℕ)} {v e f n m : ℕ} (hn : 0 < n) (hm : 0 < m) (h : ShellChecks F v e f n m) :
    ∃ P : Shell (Fin v) (Fin e) (Fin f), RegularPolyhedron P n m ∧ P.corners = listedCorners F v f ∧
      P.sides = listedSides F e f := by
  obtain ⟨h1,h2,h3⟩ := h
  refine ⟨⟨listedCorners F v f,listedSides F e f,h1,fun j => (h2 j).1.trans (h2 j).2.1.symm,fun j => ?_,fun a => ?_⟩,
    ⟨fun j => (h2 j).2.1,fun a => (h3 a).1⟩,rfl,rfl⟩
  · refine polygon_order (card_pos.mp ((h2 j).1 ▸ hn)) (nextCorner F v f j) (fun a b k => ⟨k.1.symm,?_⟩)
      (fun _ k => k.1 rfl) (h2 j).2.2
    rw [min_comm,max_comm]
    exact k.2
  · exact polygon_order (card_pos.mp ((h3 a).1 ▸ hm)) (nextFace F v e f a)
      (fun _ _ ⟨k,i,p,q,r⟩ => ⟨k.symm,i,q,p,r⟩) (fun _ k => k.1 rfl) (h3 a).2

end Shells

lemma platonic_checks {n m v e f : ℕ} (h : (n,m,v,e,f) ∈ solidData) :
    Checks (platonic n m) n m ∧ Nonempty (Pasted (outline (platonic n m)) ≃ₜ Chapter01.Globe) ∧
      (outline (platonic n m)).length = f ∧ ShellChecks (platonic n m) v e f n m ∧
      ∃ T : Atlas, T.Sound n m ∧ T.size = 2*(f*n) := by
  simp only [solidData,mem_insert,mem_singleton,Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl⟩
  · exact ⟨tetrahedron_checks,tetrahedron_sphere,rfl,by decide +kernel,_,tetrahedron_sound,rfl⟩
  · exact ⟨cube_checks,cube_sphere,rfl,by decide +kernel,_,cube_sound,rfl⟩
  · exact ⟨octahedron_checks,octahedron_sphere,rfl,by decide +kernel,_,octahedron_sound,rfl⟩
  · exact ⟨icosahedron_checks,icosahedron_sphere,rfl,by decide +kernel,_,icosahedron_sound,rfl⟩
  · exact ⟨dodecahedron_checks,dodecahedron_sphere,rfl,by decide +kernel,_,dodecahedron_sound,rfl⟩

/-- Each of the five solids, with its faces listed by their vertices, is a regular polyhedron of
the stated kind, pastes to a sphere, and has the stated numbers of vertices, edges and faces. -/
theorem figure_5_23_geometry : ∀ p ∈ solidData,
    let (n,m,v,e,f) := p
    RegularPile (outline (platonic n m)) n m ∧ Nonempty (Pasted (outline (platonic n m)) ≃ₜ Chapter01.Globe) ∧
      (nooks (outline (platonic n m))).card = v ∧ (labels (outline (platonic n m))).card = e ∧
      (outline (platonic n m)).length = f ∧
      ∃ P : Shell (Fin v) (Fin e) (Fin f), RegularPolyhedron P n m ∧
        P.corners = listedCorners (platonic n m) v f ∧ P.sides = listedSides (platonic n m) e f := by
  rintro ⟨n,m,v,e,f⟩ hp
  change RegularPile _ n m ∧ _
  obtain ⟨c,⟨g⟩,l,s,_⟩ := platonic_checks hp
  obtain ⟨hn,hm,a,b,_⟩ := figure_5_23.2 _ hp
  have r := outline_regular (by omega) c g
  have sc := r.side_count
  have cc := r.corner_count
  rw [l] at sc cc
  refine ⟨r,⟨g⟩,?_,by omega,l,listed_shell (by omega) (by omega) s⟩
  exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < m) (by omega)
abbrev PlatonicSolidsAreSpheres := figure_5_23_geometry

/-- A regular polyhedron pasted from polygons with at least three sides, with at least three faces at
each vertex, that is homeomorphic to a sphere is one of the five solids: it has their numbers, and a
homeomorphism onto the solid carries each open face, edge and vertex onto one of the same kind. -/
theorem theorem_5_12 {W : List Word} {n m : ℕ} (hn : 3 ≤ n) (hm : 3 ≤ m) (h : RegularPile W n m)
    (e : Pasted W ≃ₜ Chapter01.Globe) :
    (n,m,(nooks W).card,(labels W).card,W.length) ∈ solidData ∧
    ∃ u : Pasted W ≃ₜ Pasted (outline (platonic n m)), ∀ a ∈ pile W, ∃ b ∈ pile (outline (platonic n m)),
      (pastedCells (outline (platonic n m))).dim b = (pastedCells W).dim a ∧
      u '' (pastedCells W).core a = (pastedCells (outline (platonic n m))).core b := by
  have n0 : 0 < n := by omega
  have ne : ∀ w ∈ W, w ≠ [] := fun w hw k => by
    have := h.sides w hw
    rw [k] at this
    exact n0.ne this
  have mem := p109_l03 hn hm h.side_count (h.corner_count.symm.trans h.side_count) (pasted_sphere h.some ne e)
  refine ⟨mem,?_⟩
  obtain ⟨c,⟨g⟩,l,_,T,hT,size⟩ := platonic_checks mem
  have r := outline_regular n0 c g
  haveI : ConnectedSpace Chapter01.Globe := Chapter07.sky_connected
  haveI : PreconnectedSpace (Pasted W) := e.symm.surjective.denseRange.preconnectedSpace e.symm.continuous
  haveI : PreconnectedSpace (Pasted (outline (platonic n m))) :=
    g.symm.surjective.denseRange.preconnectedSpace g.symm.continuous
  have base {W : List Word} (h : RegularPile W n m) : Nonempty (Spot W) := by
    obtain ⟨w,hw⟩ := List.exists_mem_of_ne_nil _ h.some
    exact ⟨⟨⟨⟨0,List.length_pos_of_mem hw⟩,⟨0,by rw [h.sides _ (W.get_mem _)]; exact n0⟩⟩,false⟩⟩
  obtain ⟨φ,hφ⟩ := Atlas.same hT n0 (by omega) h.flags r.flags (base h).some (base r).some
    (h.flag_count.trans size.symm) (r.flag_count.trans (by rw [l,size]))
  exact pasted_match hφ n0
abbrev OnlyFivePlatonicSolids := @theorem_5_12

end Kinsey.TopologyOfSurfaces.Chapter05
