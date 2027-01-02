import Kinsey.TopologyOfSurfaces.Chapter04.CellTools
import Kinsey.TopologyOfSurfaces.Chapter05.SimplexCells
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.LinearAlgebra.AffineSpace.Independent

/-! A finite simplicial complex is a cell complex: its cells are the open simplices, first in
coordinates and then drawn in any space. In particular a point, a segment, a triangle and a solid
tetrahedron are cells with the faces listed in Definition 4.1. -/

namespace Kinsey.TopologyOfSurfaces.Chapter05
open Chapter04 Set Function Topology
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Cells indexed by sets of vertices: the open simplex on `s` has positive coordinates exactly
at `s`. -/
def flatCells (V : Type*) [Fintype V] [DecidableEq V] : Cells (Finset V) (V → ℝ) where
  dim s := s.card - 1
  core s := {x | x ∈ stdSimplex ℝ V ∧ ∀ v, 0 < x v ↔ v ∈ s}
  faces s := {t | t.Nonempty ∧ t ⊂ s}

/-- Nonempty sets of vertices, with all their nonempty subsets. -/
def Family (K : Set (Finset V)) : Prop :=
  (∀ s ∈ K, s.Nonempty) ∧ ∀ s ∈ K, ∀ t ⊆ s, t.Nonempty → t ∈ K

lemma flat_zero {s : Finset V} {x : V → ℝ} (h : x ∈ (flatCells V).core s) {v : V} (hv : v ∉ s) : x v = 0 :=
  le_antisymm (not_lt.mp fun a => hv ((h.2 v).mp a)) (h.1.1 v)

private def softly (s : Finset V) (a : V) (u : ↥(s.erase a) → ℝ) (v : V) : ℝ :=
  spreadAt s a u v / ∑ w, spreadAt s a u w

private lemma softly_mem {s : Finset V} {a : V} (ha : a ∈ s) (u) : softly s a u ∈ (flatCells V).core s := by
  have p := spread_sum ha (Finset.subset_univ s) u
  refine ⟨⟨fun v => div_nonneg (spread_nonneg _ _ _ _) p.le,?_⟩,fun v => ?_⟩
  · change ∑ v, spreadAt s a u v / _ = 1
    rw [← Finset.sum_div,div_self p.ne']
  · change 0 < _ / _ ↔ _
    rw [div_pos_iff_of_pos_right p]
    exact spread_pos ha u v

private def flatChart {s : Finset V} {a : V} (ha : a ∈ s) :
    ↥((flatCells V).core s) ≃ₜ (↥(s.erase a) → ℝ) where
  toFun x v := Real.log (x.val v.val / x.val a)
  invFun u := ⟨softly s a u,softly_mem ha u⟩
  left_inv x := by
    have pa := (x.property.2 a).mpr ha
    have key (v) : spreadAt s a (fun v => Real.log (x.val v.val / x.val a)) v = x.val v / x.val a := by
      unfold spreadAt
      by_cases h : v ∈ s.erase a
      · rw [dif_pos h]
        exact Real.exp_log (div_pos ((x.property.2 v).mpr (Finset.mem_of_mem_erase h)) pa)
      · rw [dif_neg h]
        by_cases e : v = a
        · rw [if_pos e,e,div_self pa.ne']
        · rw [if_neg e,flat_zero x.property fun hv => h (Finset.mem_erase.mpr ⟨e,hv⟩),zero_div]
    refine Subtype.ext (funext fun v => ?_)
    change spreadAt s a _ v / ∑ w, spreadAt s a _ w = _
    rw [key,Finset.sum_congr rfl fun w _ => key w,← Finset.sum_div,x.property.1.2,
      div_div_div_cancel_right₀ pa.ne',div_one]
  right_inv u := by
    funext v
    change Real.log (softly s a u v.val / softly s a u a) = u v
    have one : spreadAt s a u a = 1 := by simp [spreadAt]
    unfold softly
    rw [div_div_div_cancel_right₀ (spread_sum ha (Finset.subset_univ s) u).ne',one,div_one]
    unfold spreadAt
    rw [dif_pos v.property,Real.log_exp]
  continuous_toFun := continuous_pi fun v => by
    have c (w : V) : Continuous fun x : ↥((flatCells V).core s) => x.val w :=
      (continuous_apply w).comp continuous_subtype_val
    exact ((c v.val).div (c a) fun x => ((x.property.2 a).mpr ha).ne').log fun x =>
      (div_pos ((x.property.2 v.val).mpr (Finset.mem_of_mem_erase v.property)) ((x.property.2 a).mpr ha)).ne'
  continuous_invFun := Continuous.subtype_mk (continuous_pi fun v => (spread_cont s a v).div
    (continuous_finsetSum _ fun w _ => spread_cont s a w) fun u =>
      (spread_sum ha (Finset.subset_univ s) u).ne') _

lemma flat_closure {s : Finset V} (hn : s.Nonempty) :
    closure ((flatCells V).core s) = {x | x ∈ stdSimplex ℝ V ∧ ∀ v, v ∉ s → x v = 0} := by
  apply Subset.antisymm
  · refine closure_minimal (fun x h => ⟨h.1,fun v hv => flat_zero h hv⟩) ?_
    have off : IsClosed {x : V → ℝ | ∀ v, v ∉ s → x v = 0} := by
      simp only [setOf_forall]
      exact isClosed_iInter fun v => isClosed_iInter fun _ => isClosed_eq (continuous_apply v) continuous_const
    exact (isClosed_stdSimplex ℝ V).inter off
  · rintro x ⟨hx,off⟩
    obtain ⟨a,ha⟩ := hn
    let q := softly s a 0
    have hq : q ∈ (flatCells V).core s := softly_mem ha 0
    let γ : ℝ → V → ℝ := fun t v => (1-t) * x v + t * q v
    have γc : Continuous γ := continuous_pi fun v => by fun_prop
    have start : γ 0 = x := funext fun v => by simp [γ]
    have inside : MapsTo γ (Ioo 0 1) ((flatCells V).core s) := fun t ht => by
      refine ⟨convex_stdSimplex ℝ V hx hq.1 (sub_nonneg.mpr ht.2.le) ht.1.le (by ring),fun v => ?_⟩
      by_cases h : v ∈ s
      · exact iff_of_true (add_pos_of_nonneg_of_pos
          (mul_nonneg (sub_nonneg.mpr ht.2.le) (hx.1 v)) (mul_pos ht.1 ((hq.2 v).mpr h))) h
      · refine iff_of_false ?_ h
        change ¬0 < (1-t) * x v + t * q v
        rw [off v h,flat_zero hq h]; simp
    have z : (0 : ℝ) ∈ closure (Ioo 0 1) := by
      rw [closure_Ioo zero_ne_one]; exact left_mem_Icc.mpr zero_le_one
    exact start ▸ map_mem_closure γc z inside

lemma flat_data {s : Finset V} (hn : s.Nonempty) : CellData (flatCells V) s := by
  refine ⟨?_,(s.finite_toSet.finite_subsets.preimage
      (Finset.coe_injective.injOn)).subset fun t ht => Finset.coe_subset.mpr ht.2.1,
    fun t ht => ⟨?_,fun u hu => ⟨hu.1,hu.2.trans ht.2⟩⟩,?_⟩
  · obtain ⟨a,ha⟩ := hn
    have c : Fintype.card ↥(s.erase a) = s.card - 1 := by rw [Fintype.card_coe,Finset.card_erase_of_mem ha]
    let e : ↥(s.erase a) ≃ Fin (s.card - 1) := Fintype.equivFinOfCardEq c
    exact ⟨(flatChart ha).trans ((Homeomorph.piCongrLeft (Y := fun _ => ℝ) e).trans
      ((PiLp.homeomorph 2 (fun _ : Fin (s.card - 1) => ℝ)).symm.trans Homeomorph.unitBall))⟩
  · have a := Finset.card_lt_card ht.2
    have b := Finset.card_pos.mpr ht.1
    change t.card - 1 < s.card - 1
    omega
  · rw [flat_closure hn]
    ext x
    simp only [mem_sdiff,mem_setOf_eq,mem_iUnion]
    constructor
    · rintro ⟨⟨hx,off⟩,no⟩
      let t := Finset.univ.filter fun v => 0 < x v
      have ht : x ∈ (flatCells V).core t := ⟨hx,fun v => by simp [t]⟩
      have sub : t ⊆ s := fun v hv => by_contra fun a => ((ht.2 v).mpr hv).ne' (off v a)
      refine ⟨t,⟨?_,sub.ssubset_of_ne fun e => no (e ▸ ht)⟩,ht⟩
      by_contra e
      have tot := hx.2
      rw [Finset.sum_eq_zero fun v _ => flat_zero ht (v := v) (by
        rw [Finset.not_nonempty_iff_eq_empty.mp e]; exact Finset.notMem_empty v)] at tot
      exact zero_ne_one tot
    · rintro ⟨t,ht,hx⟩
      exact ⟨⟨hx.1,fun v hv => flat_zero hx fun a => hv (ht.2.1 a)⟩,fun k =>
        ht.2.ne (Finset.ext fun v => (hx.2 v).symm.trans (k.2 v))⟩

theorem flat_complex {K : Set (Finset V)} (h : Family K) : CellComplex (flatCells V) K :=
  complex_of (toFinite K) (fun s hs => flat_data (h.1 s hs)) (fun s hs t ht => h.2 s hs t ht.2.1 ht.1)
    fun _ _ _ _ n => disjoint_left.mpr fun _ a b => n (Finset.ext fun v => (a.2 v).symm.trans (b.2 v))

theorem flat_fills {K : Set (Finset V)} (h : Family K) : Realization (flatCells V) K =
    {x | x ∈ stdSimplex ℝ V ∧ ∃ s ∈ K, ∀ v, v ∉ s → x v = 0} := by
  ext x
  simp only [Realization,definition_4_3,mem_iUnion₂]
  constructor
  · rintro ⟨s,hs,hx⟩
    rw [flat_closure (h.1 s hs)] at hx
    exact ⟨hx.1,s,hs,hx.2⟩
  · rintro ⟨hx,s,hs,off⟩
    exact ⟨s,hs,(flat_closure (h.1 s hs)).ge ⟨hx,off⟩⟩

lemma flat_compact (K : Set (Finset V)) (h : Family K) : IsCompact (Realization (flatCells V) K) := by
  refine (toFinite K).isCompact_biUnion fun s hs => ?_
  refine (isCompact_stdSimplex ℝ V).of_isClosed_subset isClosed_closure ?_
  rw [flat_closure (h.1 s hs)]
  exact fun x hx => hx.1

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [ContinuousSMul ℝ E] [T2Space E]

/-- The point with barycentric coordinates `x` with respect to the points `p`. -/
def place (p : V → E) (x : V → ℝ) : E := ∑ v, x v • p v

/-- The simplices spanned by sets of the points `p`. -/
def drawnCells (p : V → E) : Cells (Finset V) E := (flatCells V).push (place p)

theorem drawn_complex (p : V → E) {K : Set (Finset V)} (h : Family K)
    (inj : InjOn (place p) (Realization (flatCells V) K)) :
    CellComplex (drawnCells p) K ∧ Realization (drawnCells p) K = place p '' Realization (flatCells V) K :=
  push_complex (flat_complex h) (flat_compact K h)
    (Continuous.continuousOn (continuous_finsetSum _ fun v _ =>
      (continuous_apply v).smul continuous_const)) inj

omit [DecidableEq V] [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [T2Space E] in
lemma place_inj {p : V → E} (ind : AffineIndependent ℝ p) : InjOn (place p) (stdSimplex ℝ V) := by
  intro x hx y hy e
  refine (affineIndependent_iff_eq_of_fintype_affineCombination_eq ℝ p).mp ind x y hx.2 hy.2 ?_
  rw [Finset.affineCombination_eq_linear_combination _ _ _ hx.2,
    Finset.affineCombination_eq_linear_combination _ _ _ hy.2]
  exact e

omit [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [T2Space E] in
lemma place_hull (p : V → E) : place p '' stdSimplex ℝ V = convexHull ℝ (range p) := by
  have l : place p = Fintype.linearCombination ℝ p := funext fun x => (Fintype.linearCombination_apply ℝ p x).symm
  rw [l,← convexHull_basis_eq_stdSimplex,LinearMap.image_convexHull]
  congr 1
  rw [← range_comp]
  congr 1
  funext v
  simp [Fintype.linearCombination_apply]

omit [Fintype V] [DecidableEq V] in
lemma all_family : Family {s : Finset V | s.Nonempty} := ⟨fun _ h => h,fun _ _ _ _ h => h⟩

lemma all_fills [Nonempty V] : Realization (flatCells V) {s | s.Nonempty} = stdSimplex ℝ V := by
  rw [flat_fills all_family]
  exact Subset.antisymm (fun _ h => h.1) fun x h => ⟨h,Finset.univ,Finset.univ_nonempty,fun v hv =>
    absurd (Finset.mem_univ v) hv⟩

/-- Figure 4.1 and the list in Definition 4.1, in every dimension: `n+1` independent points span an
`n`-cell. Its faces are the simplices on the proper nonempty sets of its vertices; together they
form a complex, whose points are the convex hull of the vertices. -/
theorem figure_4_1_simplex {n : ℕ} (p : Fin (n+1) → E) (ind : AffineIndependent ℝ p) :
    CellComplex (drawnCells p) {s | s.Nonempty} ∧
    Realization (drawnCells p) {s | s.Nonempty} = convexHull ℝ (range p) ∧
    (drawnCells p).dim Finset.univ = n ∧
    closure ((drawnCells p).core Finset.univ) = convexHull ℝ (range p) ∧
    (drawnCells p).faces Finset.univ = {s | s.Nonempty ∧ s ≠ Finset.univ} := by
  have h := drawn_complex p all_family (by rw [all_fills]; exact place_inj ind)
  have r : Realization (drawnCells p) {s | s.Nonempty} = convexHull ℝ (range p) := by
    rw [h.2,all_fills,place_hull]
  refine ⟨h.1,r,by simp [drawnCells,Cells.push,flatCells],?_,?_⟩
  · refine Subset.antisymm ?_ ?_
    · rw [← r]; exact fun x hx => mem_iUnion₂.mpr ⟨_,Finset.univ_nonempty,hx⟩
    · rw [← place_hull]
      have c : closure ((flatCells (Fin (n+1))).core Finset.univ) = stdSimplex ℝ _ := by
        rw [flat_closure Finset.univ_nonempty]
        exact Subset.antisymm (fun _ h => h.1) fun _ h => ⟨h,fun v hv => absurd (Finset.mem_univ v) hv⟩
      rw [← c]
      exact image_closure_subset_closure_image (continuous_finsetSum _ fun v _ =>
        (continuous_apply v).smul continuous_const)
  · ext s
    exact and_congr_right fun _ => Finset.ssubset_univ_iff

abbrev SimplexWithAllItsFaces := @figure_4_1_simplex

end
end Kinsey.TopologyOfSurfaces.Chapter05
