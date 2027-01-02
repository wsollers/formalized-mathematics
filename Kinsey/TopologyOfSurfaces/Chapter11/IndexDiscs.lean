import Kinsey.TopologyOfSurfaces.Chapter11.CutFigures
import Kinsey.TopologyOfSurfaces.Chapter11.IndexTheorem
import Kinsey.TopologyOfSurfaces.Chapter11.Turns

/-! Boundary charts of both orientations, and the effect on winding of a tube
or an edge which meets no zero. -/

namespace Kinsey.TopologyOfSurfaces.Chapter11
open Chapter02 Chapter06 Chapter08 Chapter10 Octahedra Counting Metric Set Topology
noncomputable section

section Tubes
variable {m : ℕ} {D P' : Set (Space m)} {v : Space m → Space m}

/-- The reflection in the first coordinate, as a homeomorphism. -/
def mirror : Rim m ≃ₜ Rim m where
  toFun := reflect {0}
  invFun := reflect {0}
  left_inv x := by
    apply Subtype.ext; ext i
    by_cases h : i = 0 <;> simp [reflect,changeSigns,h]
  right_inv x := by
    apply Subtype.ext; ext i
    by_cases h : i = 0 <;> simp [reflect,changeSigns,h]
  continuous_toFun := (reflect {0}).continuous
  continuous_invFun := (reflect {0}).continuous

/-- A disc has boundary charts of both orientations. -/
theorem both_orientations (d : Ball m ≃ₜ D) {k : ℤ} (hk : k = 1 ∨ k = -1) :
    ∃ u : Rim m ≃ₜ Rim m, orientation d u = k := by
  have one : twist (Homeomorph.refl (Rim m)) = 1 :=
    complexDegree_id (octahedron (m+1)) (topCount m).symm
  have two : twist (mirror (m := m)) = -1 :=
    theorem_11_4 (octahedron (m+1)) (topCount m).symm 0
  rcases turn_sign (chart_cont d) (chart_inj d) with a | a <;> rcases hk with rfl | rfl
  · exact ⟨_,by rw [orientation_eq,a,one,one_mul]⟩
  · exact ⟨_,by rw [orientation_eq,a,two,one_mul]⟩
  · exact ⟨_,by rw [orientation_eq,a,two,neg_one_mul,neg_neg]⟩
  · exact ⟨_,by rw [orientation_eq,a,one,mul_one]⟩

/-- Attaching a tube without zeros to a disc around a zero does not change
the winding on the boundary. The disc with its tube is again a disc, by
`Tubing.joined`. -/
theorem p237_l18 {S : Finset (Space m)} {P T : Space m → Set (Space m)} (t : Tubing D S P T)
    (hv : ContinuousOn v D) (hS : ∀ x, x ∈ S ↔ x ∈ D ∧ v x = 0) {x : Space m} (hx : x ∈ S) :
    IndexDisc v x (P x) ∧ IndexDisc v x (P x ∪ T x) ∧
      ∀ (d : Ball m ≃ₜ P x) (u : Rim m ≃ₜ Rim m) (e : Ball m ≃ₜ ↥(P x ∪ T x))
        (s : Rim m ≃ₜ Rim m), orientation e s = orientation d u →
        rimWinding v e s = rimWinding v d u := by
  have near := (t.disc x hx).2.1
  have big : P x ∪ T x ⊆ D :=
    union_subset ((t.disc x hx).2.2.trans interior_subset) (t.tube x hx).2.1
  have only (y) (hy : y ∈ P x ∪ T x) : v y = 0 ↔ y = x := by
    constructor
    · intro e
      by_contra ne
      have yS := (hS y).mpr ⟨big hy,e⟩
      exact disjoint_left.mp (t.apart x hx y yS (Ne.symm ne)) hy
        (.inl (mem_of_mem_nhds (t.disc y yS).2.1))
    · rintro rfl
      exact ((hS y).mp hx).2
  have one : IndexDisc v x (P x) :=
    ⟨hv.mono (subset_union_left.trans big),near,fun y hy => only y (.inl hy)⟩
  have two : IndexDisc v x (P x ∪ T x) :=
    ⟨hv.mono big,Filter.mem_of_superset near subset_union_left,only⟩
  exact ⟨one,two,fun d u e s h => p234_l12 two one e s d u h⟩
abbrev TubesKeepWinding := @p237_l18

end Tubes

section Edges
open Complex
variable (v : C(ℂ,ℂ))

/-- An edge run backwards. -/
def backwards (a : Edge v) : Edge v :=
  ⟨⟨fun t => a.val (unitInterval.symm t),by fun_prop⟩,fun _ => a.property _⟩

lemma winding_backwards (a : Edge v) :
    windingChain v (atom a) + windingChain v (atom (backwards v a)) = 0 := by
  obtain ⟨L,hL,hk⟩ := (edge_lift v a).choose_spec
  obtain ⟨M,hM,hm⟩ := (edge_lift v (backwards v a)).choose_spec
  have h := same_change (L := ⟨fun t => L (unitInterval.symm t),by fun_prop⟩)
    (f := fun t => v ((backwards v a).val t)) (fun t => hL (unitInterval.symm t)) hM
  have h' : L 0 - L 1 = M 1 - M 0 := by
    simpa only [ContinuousMap.coe_mk,unitInterval.symm_zero,unitInterval.symm_one] using h
  have e0 : log (v ((backwards v a).val 0)) = log (v (a.val 1)) :=
    congrArg (fun t => log (v (a.val t))) unitInterval.symm_zero
  have e1 : log (v ((backwards v a).val 1)) = log (v (a.val 0)) :=
    congrArg (fun t => log (v (a.val t))) unitInterval.symm_one
  have sum : (((edge_lift v a).choose + (edge_lift v (backwards v a)).choose : ℤ) : ℂ) *
      period = 0 := by
    push_cast
    linear_combination -hk - hm - h' + e0 - e1
  have := (mul_eq_zero.mp sum).resolve_right period_ne
  simpa [windingChain,ExtendCells] using (by exact_mod_cast this :
    (edge_lift v a).choose + (edge_lift v (backwards v a)).choose = 0)

/-- In the plane, adding an edge and then the same edge backwards to a cycle
does not change its winding. -/
theorem p237_l18_edge (c : Chain (Edge v)) (a : Edge v) :
    windingChain v (c + atom a - atom a) = windingChain v c ∧
      windingChain v (c + atom a + atom (backwards v a)) = windingChain v c := by
  refine ⟨by rw [add_sub_cancel_right],?_⟩
  rw [lemma_11_7,lemma_11_7,add_assoc,winding_backwards,add_zero]
abbrev EdgesKeepWinding := @p237_l18_edge

end Edges
end
end Kinsey.TopologyOfSurfaces.Chapter11
