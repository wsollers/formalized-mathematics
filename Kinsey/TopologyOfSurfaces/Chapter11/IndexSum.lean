import Kinsey.TopologyOfSurfaces.Chapter11.SimplexIndex
import Kinsey.TopologyOfSurfaces.Chapter11.FieldFree
import Kinsey.TopologyOfSurfaces.Chapter05.EulerAnywhere
import Kinsey.TopologyOfSurfaces.Chapter05.SurfaceClassification
import Kinsey.TopologyOfSurfaces.Chapter04.SurfaceTriangulation

/-! The index theorem on compact smooth surfaces. A triangulation carries a
field whose zeros are the centers of its simplices, with indices that add up
to the Euler count. Any other field has the same index sum. -/

namespace Kinsey.TopologyOfSurfaces.Chapter11
open Chapter04 Chapter05 Counting Flowing Set
noncomputable section

variable {N : ℕ} {M : Set (Chapter02.Point N)} [CompactSpace M] (h : SmoothSubmanifold 2 M)

/-- A tangent field with one zero in each simplex of a triangulation. -/
theorem simplex_field {I V : Type} [Finite I] [Fintype V] [DecidableEq V] (T : Triangulation I V M) :
    ∃ w : M → Chapter02.Point N, TangentVectorField h w ∧
      (∀ p, w p = 0 ↔ ∃ t, ∃ ht : Simplex T.labels t, center T ht = p) ∧
      ∀ t, ∀ ht : Simplex T.labels t, site h w (center T ht) = (-1)^(t.card-1) := by
  obtain ⟨d,hd,near⟩ := toward_zero h
  obtain ⟨s,hs,small⟩ := flow_near T hd
  have z (p) : toward (flow T hs.le) p = 0 ↔ ∃ t, ∃ ht : Simplex T.labels t, center T ht = p :=
    (near _ small p).trans (fixed T hs p)
  have fin : {p | toward (flow T hs.le) p = 0}.Finite := by
    refine (finite_range fun t : {t // Simplex T.labels t} => center T t.2).subset fun p hp => ?_
    obtain ⟨t,ht,e⟩ := (z p).mp hp
    exact ⟨⟨t,ht⟩,e⟩
  exact ⟨_,toward_tangent h (flow_cont T hs.le),z,fun t ht =>
    simplex_index T h hs fin (closed_incidence T h.1) ht⟩

lemma simplex_total {I V : Type} [Finite I] [Fintype V] [DecidableEq V] (T : Triangulation I V M)
    {w : M → Chapter02.Point N} (hw : TangentVectorField h w)
    (z : ∀ p, w p = 0 ↔ ∃ t, ∃ ht : Simplex T.labels t, center T ht = p)
    (ix : ∀ t, ∀ ht : Simplex T.labels t, site h w (center T ht) = (-1)^(t.card-1)) :
    total h w = CellEuler (simplexCells T) _ (simplex_complex T) := by
  classical
  have mem (t) : t ∈ (simplex_complex T).1.toFinset ↔ Simplex T.labels t := by simp
  let c (t : ↥(simplex_complex T).1.toFinset) : M := center T ((mem _).mp t.2)
  have ci : Function.Injective c := fun t u e => Subtype.ext (center_inj T _ _ e)
  rw [total_eq h hw (Z := Finset.univ.image c) fun p hp => ?_,Finset.sum_image fun _ _ _ _ e => ci e]
  · change _ = ∑ t ∈ (simplex_complex T).1.toFinset, (-1:ℤ)^(t.card-1)
    exact (Finset.sum_congr rfl fun (t : ↥(simplex_complex T).1.toFinset) _ =>
      ix t.val ((mem _).mp t.2)).trans
        (Finset.sum_coe_sort (simplex_complex T).1.toFinset fun t => (-1:ℤ)^(t.card-1))
  · obtain ⟨t,ht,e⟩ := (z p).mp hp
    exact Finset.mem_image.mpr ⟨⟨t,(mem t).mpr ht⟩,Finset.mem_univ _,e⟩

/-- The index sum is the Euler count of every finite complex that fills the
surface. -/
theorem index_sum {v : M → Chapter02.Point N} (hv : TangentVectorField h v) (hi : IsolatedZeros v)
    {J : Type*} {C : Cells J M} {K : Set J} (hK : CellComplex C K) (hR : Realization C K = univ)
    (le : ∀ i ∈ K, C.dim i ≤ 2) : total h v = CellEuler C K hK := by
  rcases isEmpty_or_nonempty M with em | ne
  · have a : total h v = 0 := by
      rw [total_eq h hv (Z := ∅) fun p => isEmptyElim p,Finset.sum_empty]
    have b : hK.1.toFinset = ∅ := Finset.eq_empty_of_forall_notMem fun i hi => by
      obtain ⟨x,-⟩ := core_nonempty C (hK.2.1 i (hK.1.mem_toFinset.mp hi))
      exact isEmptyElim x
    rw [a,CellEuler,definition_5_9,b]
    rfl
  · have := h.1.1
    obtain ⟨m,n,-,⟨T⟩⟩ := surface_triangulable h.1
    obtain ⟨w,hw,z,ix⟩ := simplex_field h T
    have fw : {p | w p = 0}.Finite := by
      refine (finite_range fun t : {t // Simplex T.labels t} => center T t.2).subset fun p hp => ?_
      obtain ⟨t,ht,e⟩ := (z p).mp hp
      exact ⟨⟨t,ht⟩,e⟩
    rw [total_free h hv hw (exercise_11_19 hv hi) fw,simplex_total h T hw z ix]
    exact cells_same _ hK (simplex_fills T) hR (fun s hs => simplex_flat T hs) le
      fun x => .inl (h.1.2 x)

/-- Poincaré's index theorem. The zeros are finite in number, and the indices
may be read in any charts around them. -/
theorem theorem_11_17 {v : M → Chapter02.Point N} (hv : TangentVectorField h v) (hi : IsolatedZeros v)
    {J : Type*} {C : Cells J M} {K : Set J} (hK : CellComplex C K) (hR : Realization C K = univ)
    (le : ∀ i ∈ K, C.dim i ≤ 2) : ∃ Z : Finset M, (∀ p, p ∈ Z ↔ v p = 0) ∧
      ∀ τ : M → Window 2 M, ∀ y : M → Chapter02.Point 2, (∀ p ∈ Z, (τ p).map (y p) = p) →
        ∑ p ∈ Z, index ((τ p).pull v) (y p) = CellEuler C K hK := by
  have fin : {p | v p = 0}.Finite := exercise_11_19 hv hi
  refine ⟨fin.toFinset,fun p => fin.mem_toFinset,fun τ y at' => ?_⟩
  rw [← index_sum h hv hi hK hR le,total_eq h hv fun p hp => fin.mem_toFinset.mpr hp]
  refine Finset.sum_congr rfl fun p hp => ?_
  have e := site_eq h hv (τ p) (y p) (lone_of fin _)
  rw [at' p hp] at e
  exact e.symm
abbrev PoincareIndex := @theorem_11_17

end
end Kinsey.TopologyOfSurfaces.Chapter11
