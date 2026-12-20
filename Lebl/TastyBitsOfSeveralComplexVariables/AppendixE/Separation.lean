import Mathlib.Analysis.Convex.Intrinsic
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Tactic.Linarith

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.AppendixE
open Set Filter InnerProductSpace
open scoped Pointwise InnerProductSpace Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {S T : Set E} {p : E}

theorem p233_l47 :
    Convex ℝ S ↔ ∀ x ∈ S, ∀ y ∈ S, ∀ t ∈ Icc (0 : ℝ) 1, (1-t) • x + t • y ∈ S := by
  constructor
  · exact fun h _ hx _ hy _ ht => h hx hy (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel _ _)
  · intro h x hx y hy a b ha hb e
    rw [show a = 1 - b by linarith]
    exact h x hx y hy b ⟨hb, by linarith⟩
abbrev ConvexBySegments := @p233_l47

theorem p233_l48 (h : Convex ℝ S) : Convex ℝ (interior S) ∧ Convex ℝ (closure S) :=
  ⟨h.interior,h.closure⟩
abbrev InteriorAndClosureConvex := @p233_l48

theorem p233_l49 {A : Set (Set E)} (h : ∀ s ∈ A, Convex ℝ s) :
    Convex ℝ (⋂₀ A) := convex_sInter h
abbrev ConvexIntersection := @p233_l49

theorem p233_l50 {ι : Type*} {s : ι → Set E} (d : Directed (· ⊆ ·) s)
    (h : ∀ i, Convex ℝ (s i)) : Convex ℝ (⋃ i, s i) := d.convex_iUnion h
abbrev ConvexDirectedUnion := @p233_l50

theorem p233_l50_hull (S : Set E) :
    convexHull ℝ S = ⋂ (T : Set E) (_ : S ⊆ T) (_ : Convex ℝ T), T :=
  convexHull_eq_iInter ℝ S
abbrev HullByIntersection := @p233_l50_hull

theorem p233_l51 (S : Set E) :
    closedConvexHull ℝ S = closure (convexHull ℝ S) := closedConvexHull_eq_closure_convexHull
abbrev HullByClosure := @p233_l51

def p233_l52 (a : E) (_ : a ≠ 0) (b : ℝ) : Set E := {x | ⟪a,x⟫_ℝ = b}
abbrev Hyperplane := @p233_l52

def p233_l53 (a : E) (_ : a ≠ 0) (b : ℝ) : Set E := {x | b ≤ ⟪a,x⟫_ℝ}
abbrev ClosedHalfSpace := @p233_l53

def p233_l54 (a : E) (b : ℝ) (x : E) := ⟪a,x⟫_ℝ + b
abbrev AffineValue := @p233_l54

variable [FiniteDimensional ℝ E]

lemma normalOfDual {L : StrongDual ℝ E} (hL : L ≠ 0) :
    ∃ a : E, a ≠ 0 ∧ ∀ x, ⟪a,x⟫_ℝ = L x := by
  refine ⟨(toDual ℝ E).symm L, ?_, fun _ => toDual_symm_apply⟩
  exact fun h => hL ((toDual ℝ E).symm.injective (h.trans (map_zero _).symm))

-- When the interior is empty the affine span is proper. Its normal
-- gives a constant functional on S; choose the sign at the test point.
lemma weakSupport (c : Convex ℝ S) (s : S.Nonempty) (hp : p ∉ interior S) :
    ∃ L : StrongDual ℝ E, L ≠ 0 ∧ ∀ y ∈ S, L y ≤ L p := by
  by_cases i : (interior S).Nonempty
  · exact geometric_hahn_banach_of_nonempty_interior_point c hp i
  let A := affineSpan ℝ S
  have sub : S ⊆ (A : Set E) := subset_affineSpan _ _
  have nt : A.direction ≠ ⊤ := fun h =>
    i (c.interior_nonempty_iff_affineSpan_eq_top.mpr
      ((AffineSubspace.direction_eq_top_iff_of_nonempty (s.mono sub)).mp h))
  obtain ⟨a,ha,nz⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (show A.directionᗮ ≠ ⊥ from mt Submodule.orthogonal_eq_bot_iff.mp nt)
  obtain ⟨x,hx⟩ := s
  let L := toDual ℝ E a
  have n : L ≠ 0 := fun e => nz ((toDual ℝ E).injective (e.trans (map_zero _).symm))
  have eq (y) (hy : y ∈ S) : L y = L x := by
    apply sub_eq_zero.mp
    rw [← map_sub]
    exact (A.direction.mem_orthogonal' a).mp ha _
      (AffineSubspace.vsub_mem_direction (sub hy) (sub hx))
  rcases le_total (L x) (L p) with h | h
  · exact ⟨L,n,fun y hy => (eq y hy).le.trans h⟩
  · exact ⟨-L,neg_ne_zero.mpr n,fun y hy => neg_le_neg (h.trans (eq y hy).ge)⟩

theorem theorem_E_2_1 (c : Convex ℝ S) (h : p ∈ frontier S) :
    ∃ a : E, ∃ b : ℝ, a ≠ 0 ∧ ⟪a,p⟫_ℝ = b ∧ ∀ x ∈ S, b ≤ ⟪a,x⟫_ℝ := by
  have s : S.Nonempty := by
    by_contra z
    simp [not_nonempty_iff_eq_empty.mp z] at h
  obtain ⟨L,n,b⟩ := weakSupport c s h.2
  obtain ⟨a,na,eq⟩ := normalOfDual (neg_ne_zero.mpr n)
  refine ⟨a,_,na,eq p,?_⟩
  intro x hx
  rw [eq]
  exact neg_le_neg (b x hx)
abbrev SupportingHyperplane := @theorem_E_2_1

private theorem perpendicular {a b : E} (ha : a ≠ 0) (hb : b ≠ 0) (d : ⟪a,b⟫_ℝ = 0) :
    (0 : E) ∈ frontier ({0} : Set E) ∧
    ({0} : Set E) ⊆ p233_l53 a ha 0 ∧ ({0} : Set E) ⊆ p233_l53 b hb 0 ∧
    p233_l52 a ha 0 ≠ p233_l52 b hb 0 := by
  letI : Nontrivial E := ⟨a,0,ha⟩
  refine ⟨by simp [frontier], by simp [p233_l53], by simp [p233_l53], fun h => ?_⟩
  have m : b ∈ p233_l52 a ha 0 := d
  rw [h] at m
  exact (real_inner_self_pos.mpr hb).ne' m

theorem p233_l59 :
    let F := EuclideanSpace ℝ (Fin 2)
    ∃ a b : F, ∃ (ha : a ≠ 0) (hb : b ≠ 0),
      (0 : F) ∈ frontier ({0} : Set F) ∧
      ({0} : Set F) ⊆ p233_l53 a ha 0 ∧ ({0} : Set F) ⊆ p233_l53 b hb 0 ∧
      p233_l52 a ha 0 ≠ p233_l52 b hb 0 := by
  let v (j : Fin 2) := EuclideanSpace.single j (1 : ℝ)
  have h (j) : v j ≠ 0 := by
    intro e
    have := congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z j) e
    simp [v,EuclideanSpace.single_apply] at this
  exact ⟨v 0,v 1,h 0,h 1,perpendicular (h 0) (h 1)
    (by simp [v,EuclideanSpace.inner_single_left,EuclideanSpace.single_apply])⟩
abbrev DistinctPlanarSupportingLines := p233_l59

theorem theorem_E_2_2 (cs : Convex ℝ S) (ct : Convex ℝ T) (s : S.Nonempty)
    (t : T.Nonempty) (d : Disjoint S T) :
    ∃ a : E, ∃ b : ℝ, a ≠ 0 ∧ (∀ x ∈ S, b ≤ ⟪a,x⟫_ℝ) ∧ ∀ y ∈ T, ⟪a,y⟫_ℝ ≤ b := by
  have miss : (0 : E) ∉ interior (T - S) := by
    intro h
    obtain ⟨y,hy,x,hx,e⟩ := interior_subset h
    exact disjoint_left.mp d hx ((sub_eq_zero.mp e) ▸ hy)
  obtain ⟨L,n,b⟩ := weakSupport (ct.sub cs) (t.sub s) miss
  obtain ⟨a,na,eq⟩ := normalOfDual n
  have ub (x) (hx : x ∈ S) : L x ∈ upperBounds (L '' T) := by
    rintro _ ⟨y,hy,rfl⟩
    have u := b _ (show y - x ∈ T - S from ⟨_,hy,_,hx,rfl⟩)
    rwa [map_sub, map_zero, sub_nonpos] at u
  obtain ⟨z,hz⟩ := s
  refine ⟨a, sSup (L '' T), na, fun x hx => ?_, fun y hy => ?_⟩
  · rw [eq]; exact csSup_le (t.image _) (ub x hx)
  · rw [eq]; exact le_csSup ⟨_,ub z hz⟩ (mem_image_of_mem _ hy)
abbrev MinkowskiSeparation := @theorem_E_2_2

def allHalfSpaces (S : Set E) :=
  ⋂ (a : E) (ha : a ≠ 0) (b : ℝ) (_ : S ⊆ p233_l53 a ha b), p233_l53 a ha b

theorem corollary_E_2_3_hull [Nontrivial E] (S : Set E) :
    closedConvexHull ℝ S = allHalfSpaces S := by
  apply Subset.antisymm
  · refine subset_iInter fun a => subset_iInter fun ha => subset_iInter fun b =>
      subset_iInter fun sub => closedConvexHull_min sub ?_ ?_
    · exact convex_halfSpace_ge (toDual ℝ E a).toLinearMap.isLinear b
    · exact isClosed_Ici.preimage (toDual ℝ E a).continuous
  intro x hx
  simp only [allHalfSpaces, mem_iInter] at hx
  by_contra h
  rcases S.eq_empty_or_nonempty with e | ⟨y,hy⟩
  · obtain ⟨a,na⟩ := exists_ne (0 : E)
    exact (lt_add_one ⟪a,x⟫_ℝ).not_ge (hx a na (⟪a,x⟫_ℝ + 1) (by simp [e]))
  obtain ⟨L,b,l,u⟩ :=
    geometric_hahn_banach_point_closed convex_closedConvexHull isClosed_closedConvexHull h
  have n : L ≠ 0 := by
    intro z
    have t := l.trans (u y (subset_closedConvexHull hy))
    simp [z] at t
  obtain ⟨a,na,eq⟩ := normalOfDual n
  have sub : S ⊆ p233_l53 a na b :=
    fun z hz => (u z (subset_closedConvexHull hz)).le.trans (eq z).ge
  exact l.not_ge (le_trans (show b ≤ ⟪a,x⟫_ℝ from hx a na b sub) (eq x).le)
abbrev ClosedHullByHalfSpaces := @corollary_E_2_3_hull

theorem corollary_E_2_3 [Nontrivial E] (h : IsClosed S) (c : Convex ℝ S) :
    S = allHalfSpaces S := by
  rw [← corollary_E_2_3_hull, p233_l51, c.convexHull_eq, h.closure_eq]
abbrev ClosedConvexSetByHalfSpaces := @corollary_E_2_3

end Lebl.TastyBitsOfSeveralComplexVariables.AppendixE
