import Kinsey.TopologyOfSurfaces.Chapter05.EulerInvariant
import Kinsey.TopologyOfSurfaces.Chapter06.Betti

/-! The homology groups of a triangulated closed connected surface, from its triangles, edges and
vertices, and the surface that they determine. -/

namespace Kinsey.TopologyOfSurfaces.Chapter06
noncomputable section
open Chapter04 Chapter04.Words Chapter05 Chapter05.EdgeValues Module
open scoped Classical

/-- The boundary of a combination of triangles, one integer for each edge. -/
def trianglesToEdges (T : Fin m → Corners n) : (Fin m → ℤ) →ₗ[ℤ] (Edge T → ℤ) :=
  integral (fun x e => ∑ i, x i * along (T i) e.1.1 e.1.2) (by
    intro x y; funext e; simp [add_mul,Finset.sum_add_distrib])

/-- The boundary of a combination of edges: the far corner minus the near one. -/
def edgesToVertices (T : Fin m → Corners n) : (Edge T → ℤ) →ₗ[ℤ] (Vertex T → ℤ) :=
  integral (fun z v => ∑ e, z e * ((if e.1.2 = v.1 then 1 else 0) - if e.1.1 = v.1 then 1 else 0))
    (by intro x y; funext v; simp [add_mul,Finset.sum_add_distrib])

/-- One for the corner `v` and zero elsewhere. -/
private def spot {T : Fin m → Corners n} (v u : Vertex T) : ℤ := if u = v then 1 else 0

private lemma triangle_turn {T : Fin m → Corners n} (up : ∀ i, Rising (T i)) (v : Vertex T)
    (i : Fin m) : ∑ e : Edge T, along (T i) e.1.1 e.1.2 *
      ((if e.1.2 = v.1 then 1 else 0) - if e.1.1 = v.1 then 1 else 0) = 0 := by
  have h := congrFun (LinearMap.mem_ker.mp
    (slopes_closed (K := ℚ) up fun u => (spot v u : ℚ))) i
  have k : ∑ e : Edge T, (along (T i) e.1.1 e.1.2 : ℚ) * slopes T ℚ (fun u => (spot v u : ℚ)) e = 0 := h
  have e (e : Edge T) : slopes T ℚ (fun u => (spot v u : ℚ)) e =
      (((if e.1.2 = v.1 then 1 else 0) - if e.1.1 = v.1 then 1 else 0 : ℤ) : ℚ) := by
    change (spot v _ : ℚ) - (spot v _ : ℚ) = _
    simp only [spot,Subtype.ext_iff,Int.cast_sub]
  simp only [e] at k
  exact_mod_cast k

lemma triangle_closed {T : Fin m → Corners n} (up : ∀ i, Rising (T i)) (x : Fin m → ℤ) :
    edgesToVertices T (trianglesToEdges T x) = 0 := by
  funext v
  have go : ∑ e : Edge T, (∑ i, x i * along (T i) e.1.1 e.1.2) *
      ((if e.1.2 = v.1 then 1 else 0) - if e.1.1 = v.1 then 1 else 0) = 0 := by
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun i _ => ?_
    simp only [mul_assoc]
    rw [← Finset.mul_sum,triangle_turn up v i,mul_zero]
  exact go

/-- The three homology groups of a list of triangles. -/
abbrev Second (T : Fin m → Corners n) := Homology (trianglesToEdges T) (0 : Null →ₗ[ℤ] _)
abbrev First (T : Fin m → Corners n) := Homology (edgesToVertices T) (trianglesToEdges T)
abbrev Zeroth (T : Fin m → Corners n) := Homology (0 : (Vertex T → ℤ) →ₗ[ℤ] Null) (edgesToVertices T)

lemma euler_from_groups {T : Fin m → Corners n} (up : ∀ i, Rising (T i)) :
    (meshEuler fun i => corners (T i)) =
      (finrank ℤ (Zeroth T) : ℤ) - finrank ℤ (First T) + finrank ℤ (Second T) := by
  have a := p148_l13 (0 : (Vertex T → ℤ) →ₗ[ℤ] Null) (edgesToVertices T) fun _ => rfl
  have b := p148_l13 (edgesToVertices T) (trianglesToEdges T) (triangle_closed up)
  have c := p148_l13 (trianglesToEdges T) (0 : Null →ₗ[ℤ] _) fun _ => map_zero _
  have d := p148_l10 (edgesToVertices T)
  have e := p148_l10 (trianglesToEdges T)
  rw [LinearMap.ker_zero,finrank_top,finrank_fintype_fun_eq_card,Fintype.card_coe] at a
  rw [finrank_fintype_fun_eq_card,edge_count] at d
  rw [finrank_fintype_fun_eq_card,Fintype.card_fin] at e
  rw [LinearMap.range_zero,finrank_bot] at c
  change _ = finrank ℤ (Zeroth T) + _ at a
  change _ = finrank ℤ (First T) + _ at b
  change _ = finrank ℤ (Second T) + _ at c
  simp only [meshEuler,euler,Fintype.card_fin]
  omega

/-- The second group is not zero exactly when the triangles can be directed consistently. -/
lemma directed_second {T : Fin m → Corners n} (up : ∀ i, Rising (T i)) (root : Fin m)
    (h : ClosedSurfaceIncidence fun i => corners (T i)) (link : Linked T) :
    Directed T ↔ finrank ℤ (Second T) ≠ 0 := by
  have c := p148_l13 (trianglesToEdges T) (0 : Null →ₗ[ℤ] _) fun _ => map_zero _
  rw [LinearMap.range_zero,finrank_bot,add_zero] at c
  change _ = finrank ℤ (Second T) at c
  rw [← c]
  constructor
  · rintro ⟨s,unit,sum⟩ z
    have : Subsingleton (LinearMap.ker (trianglesToEdges T)) := finrank_zero_iff.mp z
    have hs : s ∈ LinearMap.ker (trianglesToEdges T) := by
      rw [LinearMap.mem_ker]; funext e; exact sum _ _
    have := congrFun (congrArg Subtype.val
      (Subsingleton.elim (⟨s,hs⟩ : LinearMap.ker (trianglesToEdges T)) 0)) root
    change s root = 0 at this
    rcases unit root with u | u <;> omega
  · intro ne
    by_contra hn
    have z := (directed_rank (K := ℚ) two_ne_zero up h link root).2 hn
    have sub : Subsingleton (Cancelling T ℚ) := finrank_zero_iff.mp z
    refine ne (finrank_zero_iff.mpr ⟨fun x y => Subtype.ext (funext fun i => ?_)⟩)
    have all (x : LinearMap.ker (trianglesToEdges T)) : x.1 i = 0 := by
      have hx : (fun i => (x.1 i : ℚ)) ∈ Cancelling T ℚ := by
        refine mem_cancelling.mpr fun e => ?_
        have := congrFun (LinearMap.mem_ker.mp x.2) e
        change ∑ i, x.1 i * along (T i) e.1.1 e.1.2 = 0 at this
        exact_mod_cast this
      have : (x.1 i : ℚ) = 0 := congrFun (congrArg Subtype.val
        (Subsingleton.elim (⟨_,hx⟩ : Cancelling T ℚ) 0)) i
      exact_mod_cast this
    rw [all x,all y]

/-- The homology groups of a triangulated closed connected surface name its standard polygon. -/
theorem polygon_from_groups {X : Type} [TopologicalSpace X] [ConnectedSpace X] [T2Space X]
    (S : Triangulation (Fin m) (Fin n) X) (hS : TriangulatedSurface S)
    {s : Fin m → Corners n} (us : ∀ i, Rising (s i)) (es : S.labels = fun i => corners (s i))
    (a : Normal) (ha : a.holes = 0) :
    Nonempty (X ≃ₜ Pasted [a.word]) ↔
      a.chi = (finrank ℤ (Zeroth s) : ℤ) - finrank ℤ (First s) + finrank ℤ (Second s) ∧
      (a.twisted = false ↔ finrank ℤ (Second s) ≠ 0) := by
  obtain ⟨b,hb,⟨e⟩⟩ := triangulated_normal S hS
  obtain ⟨i⟩ := surface_root S
  obtain ⟨g⟩ := meshCoordinates S
  have iS : ClosedSurfaceIncidence S.labels := hS
  have hc : PreconnectedSpace (MeshSpace S.labels) :=
    g.surjective.denseRange.preconnectedSpace g.continuous
  rw [es] at g iS hc
  have p := mesh_type us i iS hb (g.symm.trans e)
  have q := directed_second us i iS (space_linked iS hc)
  have same : Nonempty (X ≃ₜ Pasted [a.word]) ↔ b = a := by
    rw [← p096_l07 hb ha]
    exact ⟨fun ⟨u⟩ => ⟨e.symm.trans u⟩,fun ⟨u⟩ => ⟨e.trans u⟩⟩
  rw [same,theorem_5_14_normal b a hb ha,← euler_from_groups us,← q,p.1,p.2]
  refine and_congr eq_comm ?_
  cases a.twisted <;> cases b.twisted <;> simp

/-- A complex known to be a closed connected surface is identified by its homology groups: two
such surfaces with isomorphic groups are homeomorphic. -/
theorem homology_names_surface {X Y : Type} [TopologicalSpace X] [ConnectedSpace X] [T2Space X]
    [TopologicalSpace Y] [ConnectedSpace Y] [T2Space Y]
    (S : Triangulation (Fin m) (Fin n) X) (hS : TriangulatedSurface S)
    (T : Triangulation (Fin m') (Fin n') Y) (hT : TriangulatedSurface T)
    {s : Fin m → Corners n} (us : ∀ i, Rising (s i)) (es : S.labels = fun i => corners (s i))
    {t : Fin m' → Corners n'} (ut : ∀ i, Rising (t i)) (et : T.labels = fun i => corners (t i))
    (h0 : Nonempty (Zeroth s ≃ₗ[ℤ] Zeroth t)) (h1 : Nonempty (First s ≃ₗ[ℤ] First t))
    (h2 : Nonempty (Second s ≃ₗ[ℤ] Second t)) : Nonempty (X ≃ₜ Y) := by
  obtain ⟨⟨e0⟩,⟨e1⟩,⟨e2⟩⟩ := And.intro h0 (And.intro h1 h2)
  obtain ⟨a,ha,⟨e⟩⟩ := triangulated_normal S hS
  have p := (polygon_from_groups S hS us es a ha).mp ⟨e⟩
  rw [e0.finrank_eq,e1.finrank_eq,e2.finrank_eq] at p
  obtain ⟨f⟩ := (polygon_from_groups T hT ut et a ha).mpr p
  exact ⟨e.trans f.symm⟩

end
end Kinsey.TopologyOfSurfaces.Chapter06
