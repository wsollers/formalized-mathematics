import Kinsey.TopologyOfSurfaces.Chapter09.GraphMaps

namespace Kinsey.TopologyOfSurfaces.Chapter09.GraphMaps
open Chapter01 Chapter01.Drawing.Point
open scoped unitInterval ContinuousMap
noncomputable section

/-- One node with `n` loops. -/
abbrev rose (n : ℕ) : Drawing := ⟨1,n,fun _ => 0⟩

/-- A spanning tree, climbing from every node to an earlier one, and a list of the remaining
strokes. -/
structure Tree (G : Drawing) (n : ℕ) where
  root : Fin G.vertices
  up : Fin G.vertices → Fin G.strokes × Bool
  ends : ∀ v, v ≠ root → G.attach (up v) = v
  lower : ∀ v, v ≠ root → G.attach ((up v).1,!(up v).2) < v
  index : Fin G.strokes → Option (Fin n)
  loops : Fin n → Fin G.strokes
  listed : ∀ j, index (loops j) = some j
  list : ∀ k j, index k = some j → loops j = k
  rest : ∀ k, index k = none → ∃ v, v ≠ root ∧ (up v).1 = k
  tree : ∀ v, v ≠ root → index (up v).1 = none

variable {G : Drawing} {n : ℕ}

/-- A stroke traversed towards the named end. -/
def toward : ∀ i : Fin G.strokes × Bool,
    Path.Homotopic.Quotient (node (G := G) (G.attach (i.1,!i.2))) (node (G.attach i))
  | (k,true) => Path.Homotopic.Quotient.mk (stroke k)
  | (k,false) => (Path.Homotopic.Quotient.mk (stroke k)).symm

namespace Tree
variable (T : Tree G n)

def climb (T : Tree G n) (v : Fin G.vertices) : Path.Homotopic.Quotient (node (G := G) T.root) (node v) :=
  if h : v = T.root then (Path.Homotopic.Quotient.refl _).cast rfl (by rw [h])
  else ((T.climb (G.attach ((T.up v).1,!(T.up v).2))).trans (toward (T.up v))).cast rfl
    (by rw [T.ends v h])
termination_by v
decreasing_by exact T.lower v h

lemma climb_step {k : Fin G.strokes} (h : T.index k = none) :
    (T.climb (G.attach (k,false))).trans (Path.Homotopic.Quotient.mk (stroke k)) = T.climb (G.attach (k,true)) := by
  obtain ⟨v,hv,rfl⟩ := T.rest k h
  have e := T.ends v hv
  have c : T.climb (G.attach (T.up v)) =
      (T.climb (G.attach ((T.up v).1,!(T.up v).2))).trans (toward (T.up v)) := by
    have : ∀ w, w = v → ∀ h : node (G := G) w = node (G.attach (T.up v)), T.climb w =
        ((T.climb (G.attach ((T.up v).1,!(T.up v).2))).trans (toward (T.up v))).cast rfl h := by
      rintro w rfl h
      rw [climb,dif_neg hv]
    exact (this _ e rfl).trans (Path.Homotopic.Quotient.cast_rfl_rfl _)
  generalize T.up v = i at c
  obtain ⟨k,(_|_)⟩ := i
  · rw [c]
    refine (Path.Homotopic.Quotient.trans_assoc _ _ _).trans ?_
    refine (congrArg (Path.Homotopic.Quotient.trans _)
      (Path.Homotopic.Quotient.symm_trans _)).trans ?_
    exact Path.Homotopic.Quotient.trans_refl _
  · exact c.symm

/-- Shrink the tree. -/
def shrink : C(G.Point,(rose n).Point) :=
  draw (fun _ => node 0) fun k => match T.index k with
    | some j => stroke (G := rose n) j
    | none => Path.refl _

def way (v : Fin G.vertices) : Path (node (G := G) T.root) (node v) := (T.climb v).out

lemma way_mk (v : Fin G.vertices) : Path.Homotopic.Quotient.mk (T.way v) = T.climb v := Quotient.out_eq _

/-- Run through the tree before and after each remaining stroke. -/
def grow : C((rose n).Point,G.Point) :=
  draw (G := rose n) (fun _ => node T.root) fun j =>
    ((T.way _).trans (stroke (T.loops j))).trans (T.way _).symm

lemma grow_stroke (j : Fin n) : (stroke (G := rose n) j).map T.grow.continuous =
    ((T.way _).trans (stroke (T.loops j))).trans (T.way _).symm :=
  draw_stroke (G := rose n) _ _ j

lemma shrink_some {k : Fin G.strokes} {j : Fin n} (h : T.index k = some j) :
    (stroke k).map T.shrink.continuous = stroke (G := rose n) j := by
  refine (draw_stroke _ _ k).trans ?_
  rw [h]

lemma shrink_none {k : Fin G.strokes} (h : T.index k = none) :
    (stroke k).map T.shrink.continuous = Path.refl _ := by
  refine (draw_stroke _ _ k).trans ?_
  rw [h]
  rfl

lemma shrink_toward {v : Fin G.vertices} (h : v ≠ T.root) :
    (toward (T.up v)).map T.shrink = Path.Homotopic.Quotient.refl (node 0) := by
  have e := T.shrink_none (T.tree v h)
  generalize T.up v = i at e
  obtain ⟨k,(_|_)⟩ := i
  · change (Path.Homotopic.Quotient.mk (stroke k).symm).map T.shrink = _
    rw [← Path.Homotopic.Quotient.mk_map]
    have : (stroke k).symm.map T.shrink.continuous = ((stroke k).map T.shrink.continuous).symm := rfl
    rw [this,e]
    rfl
  · change (Path.Homotopic.Quotient.mk (stroke k)).map T.shrink = _
    rw [← Path.Homotopic.Quotient.mk_map,e]
    rfl

lemma shrink_climb (v : Fin G.vertices) :
    (T.climb v).map T.shrink = Path.Homotopic.Quotient.refl (node 0) := by
  induction v using WellFoundedLT.induction with | ind v ih =>
  rw [climb]
  split_ifs with h
  · subst h; rfl
  · have a := ih _ (T.lower v h)
    have b := T.shrink_toward h
    have cast : ∀ (w : Fin G.vertices) (e : node (G := G) v = node w)
        (q : Path.Homotopic.Quotient (node (G := G) T.root) (node w)),
        q.map T.shrink = Path.Homotopic.Quotient.refl (node 0) →
        (q.cast rfl e).map T.shrink = Path.Homotopic.Quotient.refl (node 0) := by
      intro w e q hq
      cases e
      rw [Path.Homotopic.Quotient.cast_rfl_rfl]
      exact hq
    refine cast _ _ _ ?_
    have t : ∀ {x y z : G.Point} (p : Path.Homotopic.Quotient x y)
        (q : Path.Homotopic.Quotient y z), (p.trans q).map T.shrink =
          (p.map T.shrink).trans (q.map T.shrink) := by
      intro x y z p q
      induction p using Path.Homotopic.Quotient.ind with | mk p => ?_
      induction q using Path.Homotopic.Quotient.ind with | mk q => ?_
      simp only [← Path.Homotopic.Quotient.mk_trans,← Path.Homotopic.Quotient.mk_map,Path.map_trans]
    rw [t]
    refine (congrArg₂ Path.Homotopic.Quotient.trans a b).trans ?_
    exact Path.Homotopic.Quotient.refl_trans _

section
variable {X : Type*} [TopologicalSpace X] {x a b : X}

private lemma idle (p : Path x a) (s : Path a b) (q : Path x b)
    (h : (Path.Homotopic.Quotient.mk p).trans (Path.Homotopic.Quotient.mk s) =
      Path.Homotopic.Quotient.mk q) : ((Path.refl x).trans q).Homotopic (p.trans s) := by
  rw [← Path.Homotopic.Quotient.eq,Path.Homotopic.Quotient.mk_trans,
    Path.Homotopic.Quotient.mk_trans,h]
  exact Path.Homotopic.Quotient.refl_trans _

private lemma run (p : Path x a) (s : Path a b) (q : Path x b) :
    (((p.trans s).trans q.symm).trans q).Homotopic (p.trans s) := by
  rw [← Path.Homotopic.Quotient.eq]
  simp only [Path.Homotopic.Quotient.mk_trans,Path.Homotopic.Quotient.mk_symm,
    Path.Homotopic.Quotient.trans_assoc,Path.Homotopic.Quotient.symm_trans,
    Path.Homotopic.Quotient.trans_refl]

private lemma still (p s q : Path x x)
    (hp : Path.Homotopic.Quotient.mk p = Path.Homotopic.Quotient.refl x)
    (hq : Path.Homotopic.Quotient.mk q = Path.Homotopic.Quotient.refl x) :
    (((p.trans s).trans q.symm).trans (Path.refl x)).Homotopic ((Path.refl x).trans s) := by
  rw [← Path.Homotopic.Quotient.eq]
  simp only [Path.Homotopic.Quotient.mk_trans,Path.Homotopic.Quotient.mk_symm,hp,hq]
  rw [← Path.Homotopic.Quotient.mk_refl,← Path.Homotopic.Quotient.mk_symm,Path.refl_symm,
    Path.Homotopic.Quotient.mk_refl]
  simp only [Path.Homotopic.Quotient.trans_refl,Path.Homotopic.Quotient.refl_trans]

private lemma carry {Y : Type*} [TopologicalSpace Y] (f : C(X,Y)) (p : Path x a) (s : Path a b)
    (q : Path x b) : ((p.trans s).trans q.symm).map f.continuous =
      ((p.map f.continuous).trans (s.map f.continuous)).trans (q.map f.continuous).symm := by
  rw [Path.map_trans,Path.map_trans]; rfl

end

/-- A connected drawing is homotopy equivalent to a bouquet with one loop for each stroke
outside a spanning tree. -/
def equiv : G.Point ≃ₕ (rose n).Point where
  toFun := T.shrink
  invFun := T.grow
  left_inv := by
    refine homotopic (f := T.grow.comp T.shrink) (g := ContinuousMap.id _) T.way fun k => ?_
    rcases h : T.index k with _ | j
    · have q : ((stroke k).map T.shrink.continuous).map T.grow.continuous =
          Path.refl (node T.root) :=
        congrArg (fun p => p.map T.grow.continuous) (T.shrink_none h)
      exact (congrArg (fun p : Path (node (G := G) T.root) (node T.root) =>
        (p.trans (T.way _)).Homotopic ((T.way _).trans (stroke k))) q).mpr
          (idle _ _ _ (by rw [T.way_mk,T.way_mk]; exact T.climb_step h))
    · obtain rfl := T.list k j h
      have q := (congrArg (fun p => p.map T.grow.continuous) (T.shrink_some h)).trans
        (T.grow_stroke j)
      exact (congrArg (fun p : Path (node (G := G) T.root) (node T.root) =>
        (p.trans (T.way _)).Homotopic ((T.way _).trans (stroke (T.loops j)))) q).mpr (run _ _ _)
  right_inv := by
    refine homotopic (G := rose n) (f := T.shrink.comp T.grow) (g := ContinuousMap.id _)
      (fun v => (Path.refl (node 0)).cast rfl (by rw [Subsingleton.elim v 0]; rfl)) fun j => ?_
    have a (v) : Path.Homotopic.Quotient.mk ((T.way v).map T.shrink.continuous) =
        Path.Homotopic.Quotient.refl (node 0) := by
      rw [Path.Homotopic.Quotient.mk_map,T.way_mk,T.shrink_climb]
    have q := ((congrArg (fun p => p.map T.shrink.continuous) (T.grow_stroke j)).trans
      (carry T.shrink _ _ _)).trans (congrArg (fun p : Path (node (G := rose n) 0) (node 0) =>
        (Path.trans ((T.way _).map T.shrink.continuous) p).trans
          ((T.way _).map T.shrink.continuous).symm) (T.shrink_some (T.listed j)))
    exact (congrArg (fun p : Path (node (G := rose n) 0) (node 0) =>
      (p.trans (Path.refl _)).Homotopic ((Path.refl _).trans (stroke (G := rose n) j))) q).mpr
        (still _ _ _ (a _) (a _))

end Tree
end
end Kinsey.TopologyOfSurfaces.Chapter09.GraphMaps
