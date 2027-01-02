import Kinsey.TopologyOfSurfaces.Chapter04.Segment
import Kinsey.TopologyOfSurfaces.Chapter05.SimplicialCells
import Mathlib.Analysis.Convex.GaugeRescale
import Mathlib.Analysis.Normed.Affine.AddTorsorBases

/-! Figure 4.5: the sphere cut along its equator, the shell of a tetrahedron and the shell of a
cube are three different complexes on the same space. -/

namespace Kinsey.TopologyOfSurfaces.Chapter05
open Chapter04 Chapter02 Set Function Topology Metric
noncomputable section

section General
variable {I X : Type*} [TopologicalSpace X]

/-- Removing a cell that is no face of another one removes exactly its open cell. -/
lemma drop_cell {C : Cells I X} {K : Set I} (hK : CellComplex C K) {t : I} (ht : t ∈ K)
    (top : ∀ i ∈ K, t ∉ C.faces i) :
    CellComplex C (K \ {t}) ∧ Realization C (K \ {t}) = Realization C K \ C.core t := by
  have h : CellComplex C (K \ {t}) := complex_sub hK sdiff_subset fun i hi j hj =>
    ⟨hK.2.2.1 i hi.1 hj,fun e => top i hi.1 (e ▸ hj)⟩
  refine ⟨h,ext fun x => ?_⟩
  rw [mem_sdiff,p064_l16 C h x,p064_l16 C hK x]
  constructor
  · rintro ⟨i,⟨hi,hx⟩,-⟩
    exact ⟨⟨i,⟨hi.1,hx⟩,fun j hj => by_contra fun n =>
      disjoint_left.mp (hK.2.2.2 hj.1 hi.1 n) hj.2 hx⟩,fun k =>
        disjoint_left.mp (hK.2.2.2 hi.1 ht hi.2) hx k⟩
  · rintro ⟨⟨i,⟨hi,hx⟩,u⟩,n⟩
    exact ⟨i,⟨⟨hi,fun e => n (e ▸ hx)⟩,hx⟩,fun j hj => u j ⟨hj.1.1,hj.2⟩⟩

/-- The number of `k`-cells. -/
def cellCount (C : Cells I X) (K : Set I) (k : ℕ) : ℕ := {i | i ∈ K ∧ C.dim i = k}.ncard

omit [TopologicalSpace X] in
lemma cell_count {C : Cells I X} {K : Set I} {k : ℕ} (F : Finset I) (h : ∀ i, i ∈ K ∧ C.dim i = k ↔ i ∈ F) :
    cellCount C K k = F.card := by
  rw [← ncard_coe_finset]
  exact congrArg ncard (ext h)

end General

/-- The boundary of a bounded convex body in space is a sphere. -/
lemma body_shell {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (d : Module.finrank ℝ E = 3) {s : Set E} (hc : Convex ℝ s) (hn : (interior s).Nonempty)
    (hb : Bornology.IsBounded s) : Nonempty (↥(frontier s) ≃ₜ UnitTwoSphere) := by
  let e : E ≃L[ℝ] Point 3 := ContinuousLinearEquiv.ofFinrankEq (by simp [d,Point])
  have i : e '' interior s = interior (e '' s) := e.toHomeomorph.image_interior s
  obtain ⟨g,-,-,hg⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall
    (s := e '' s) (hc.linear_image (e : E →ₗ[ℝ] Point 3)) (i ▸ hn.image _)
    (e.lipschitz.isBounded_image hb)
  have f : e '' frontier s = frontier (e '' s) := e.toHomeomorph.image_frontier s
  exact ⟨((e.toHomeomorph.image _).trans (Homeomorph.setCongr f)).trans
    ((g.image _).trans (Homeomorph.setCongr hg))⟩

section Round
variable {n : ℕ}

private def sgn (b : Bool) : ℝ := if b then 1 else -1

private lemma sgn_sq (b : Bool) : sgn b * sgn b = 1 := by cases b <;> norm_num [sgn]

/-- The unit sphere with two cells in each dimension: the cell `(k,b)` consists of the points whose
last nonzero coordinate is the `k`th, with sign `b`. -/
def roundCells (n : ℕ) : Cells (Fin n × Bool) (Point n) where
  dim p := p.1.val
  core p := {x | ‖x‖ = 1 ∧ 0 < sgn p.2 * x p.1 ∧ ∀ j, p.1 < j → x j = 0}
  faces p := {q | q.1 < p.1}

private lemma split_norm (k : Fin n) {x : Point n} (off : ∀ j, k < j → x j = 0) :
    ‖x‖^2 = ∑ i : Fin k.val, x ⟨i,i.2.trans k.2⟩^2 + x k^2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  let F : ℕ → ℝ := fun j => if h : j < n then x ⟨j,h⟩^2 else 0
  have a : ∑ j, x j^2 = ∑ j ∈ Finset.range n, F j := by
    rw [Finset.sum_range]
    exact Finset.sum_congr rfl fun j _ => by simp [F]
  have b : ∑ i : Fin k.val, x ⟨i,i.2.trans k.2⟩^2 = ∑ j ∈ Finset.range k.val, F j := by
    rw [Finset.sum_range]
    exact Finset.sum_congr rfl fun j _ => by simp [F,j.2.trans k.2]
  have c : x k^2 = F k.val := by simp [F]
  rw [a,b,c,← Finset.sum_range_succ]
  refine (Finset.sum_subset (Finset.range_subset_range.mpr k.2) fun j hj no => ?_).symm
  have hj' := Finset.mem_range.mp hj
  have : k < ⟨j,hj'⟩ := Fin.lt_def.mpr (by have := Finset.mem_range.not.mp no; change k.val < j; omega)
  simp [F,hj',off _ this]

private def lift (k : Fin n) (b : Bool) (y : Point k.val) : Point n :=
  WithLp.toLp 2 fun j => if h : j.val < k.val then y ⟨j.val,h⟩ else
    if j = k then sgn b * √(1-‖y‖^2) else 0

private lemma lift_low (k : Fin n) (b y) (i : Fin k.val) : lift k b y ⟨i,i.2.trans k.2⟩ = y i :=
  dif_pos i.2

private lemma lift_top (k : Fin n) (b y) : lift k b y k = sgn b * √(1-‖y‖^2) := by simp [lift]

private lemma lift_off (k : Fin n) (b y) (j) (h : k < j) : lift k b y j = 0 := by
  have : ¬ j.val < k.val := by have := Fin.lt_def.mp h; omega
  exact (dif_neg this).trans (if_neg h.ne')

private lemma lift_mem (k : Fin n) (b : Bool) {y : Point k.val} (hy : ‖y‖ < 1) :
    lift k b y ∈ (roundCells n).core (k,b) := by
  have p : 0 < 1 - ‖y‖^2 := by nlinarith [norm_nonneg y]
  refine ⟨?_,?_,lift_off k b y⟩
  · have h := split_norm k (lift_off k b y)
    simp only [lift_low,lift_top] at h
    rw [← EuclideanSpace.real_norm_sq_eq,mul_pow,Real.sq_sqrt p.le,sq (sgn b),sgn_sq] at h
    have : ‖lift k b y‖^2 = 1 := by rw [h]; ring
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp this
  · change 0 < sgn b * lift k b y k
    rw [lift_top,← mul_assoc,sgn_sq,one_mul]
    exact Real.sqrt_pos.mpr p

private def drop (k : Fin n) (x : Point n) : Point k.val :=
  WithLp.toLp 2 fun i => x ⟨i,i.2.trans k.2⟩

private lemma drop_mem {p : Fin n × Bool} {x : Point n} (hx : x ∈ (roundCells n).core p) :
    drop p.1 x ∈ ball (0 : Point p.1.val) 1 := by
  have h := split_norm p.1 hx.2.2
  rw [hx.1] at h
  have q : 0 < x p.1^2 := sq_pos_of_ne_zero fun e => by
    have := hx.2.1; rw [e,mul_zero] at this; exact lt_irrefl _ this
  rw [mem_ball_zero_iff,← sq_lt_one_iff₀ (norm_nonneg _),EuclideanSpace.real_norm_sq_eq]
  change ∑ i : Fin p.1.val, x ⟨i,i.2.trans p.1.2⟩^2 < 1
  linarith

private def roundChart (p : Fin n × Bool) : ↥((roundCells n).core p) ≃ₜ Disc p.1.val where
  toFun x := ⟨drop p.1 x.val,drop_mem x.2⟩
  invFun y := ⟨lift p.1 p.2 y.val,lift_mem p.1 p.2 (mem_ball_zero_iff.mp y.2)⟩
  left_inv x := by
    refine Subtype.ext (PiLp.ext fun j => ?_)
    rcases lt_trichotomy j p.1 with h | h | h
    · exact lift_low p.1 p.2 _ ⟨j.val,h⟩
    · subst h
      change lift p.1 p.2 _ p.1 = _
      have h := split_norm p.1 x.2.2.2
      rw [x.2.1] at h
      have e : 1 - ∑ i : Fin p.1.val, x.val ⟨i,i.2.trans p.1.2⟩^2 = (sgn p.2 * x.val p.1)^2 := by
        rw [mul_pow,sq (sgn p.2),sgn_sq]; linarith
      rw [lift_top,EuclideanSpace.real_norm_sq_eq]
      change sgn p.2 * √(1 - ∑ i : Fin p.1.val, x.val ⟨i,_⟩^2) = _
      rw [e,Real.sqrt_sq x.2.2.1.le,← mul_assoc,sgn_sq,one_mul]
    · exact (lift_off p.1 p.2 _ j h).trans (x.2.2.2 j h).symm
  right_inv y := Subtype.ext (PiLp.ext fun i => lift_low p.1 p.2 y.val i)
  continuous_toFun := Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun i => by fun_prop)) _
  continuous_invFun := Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun j => by split_ifs <;> fun_prop)) _

private lemma round_closure (p : Fin n × Bool) : closure ((roundCells n).core p) =
    {x | ‖x‖ = 1 ∧ 0 ≤ sgn p.2 * x p.1 ∧ ∀ j, p.1 < j → x j = 0} := by
  apply Subset.antisymm
  · refine closure_minimal (fun x h => ⟨h.1,h.2.1.le,h.2.2⟩) ?_
    have a : IsClosed {x : Point n | ∀ j, p.1 < j → x j = 0} := by
      simp only [setOf_forall]
      exact isClosed_iInter fun j => isClosed_iInter fun _ => isClosed_eq (by fun_prop) continuous_const
    have b : IsClosed {x : Point n | 0 ≤ sgn p.2 * x p.1} := isClosed_le continuous_const (by fun_prop)
    have c : IsClosed {x : Point n | ‖x‖ = 1} := isClosed_eq continuous_norm continuous_const
    exact c.inter (b.inter a)
  · rintro x ⟨one,pos,off⟩
    let γ : ℝ → Point n := fun t => x + t • (EuclideanSpace.single p.1 (sgn p.2))
    have top (t) : sgn p.2 * γ t p.1 = sgn p.2 * x p.1 + t := by
      simp only [γ,PiLp.add_apply,PiLp.smul_apply,PiLp.single_apply,if_true,smul_eq_mul]
      linear_combination t * sgn_sq p.2
    have high (t) (j) (h : p.1 < j) : γ t j = 0 := by simp [γ,off j h,h.ne']
    have ne {t : ℝ} (ht : 0 < t) : γ t ≠ 0 := fun e => by
      have := top t
      rw [e] at this
      simp at this
      linarith
    have start : (‖γ 0‖⁻¹ : ℝ) • γ 0 = x := by simp [γ,one]
    have c : ContinuousWithinAt (fun t => (‖γ t‖⁻¹ : ℝ) • γ t) (Ioi 0) 0 := by
      have g : Continuous γ := by fun_prop
      refine ContinuousAt.continuousWithinAt ?_
      exact (g.norm.continuousAt.inv₀ (by simp [γ,one])).smul g.continuousAt
    have z : (0:ℝ) ∈ closure (Ioi (0:ℝ)) := by rw [closure_Ioi]; exact self_mem_Ici
    have := c.mem_closure z (t := (roundCells n).core p) fun t ht => by
      have r := norm_pos_iff.mpr (ne ht)
      refine ⟨by rw [norm_smul,norm_inv,norm_norm,inv_mul_cancel₀ r.ne'],?_,fun j h => ?_⟩
      · change 0 < sgn p.2 * (‖γ t‖⁻¹ * γ t p.1)
        rw [mul_left_comm,top]
        exact mul_pos (inv_pos.mpr r) (add_pos_of_nonneg_of_pos pos ht)
      · change ‖γ t‖⁻¹ * γ t j = 0
        rw [high t j h,mul_zero]
    rwa [start] at this

private lemma round_last {x : Point n} (hx : ‖x‖ = 1) {k : Fin n} (off : ∀ j, k ≤ j → x j = 0) :
    ∃ q : Fin n × Bool, q.1 < k ∧ x ∈ (roundCells n).core q := by
  let S := Finset.univ.filter fun j => x j ≠ 0
  have ne : S.Nonempty := by
    by_contra h
    have : x = 0 := PiLp.ext fun j => by_contra fun a =>
      h ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,a⟩⟩
    rw [this,norm_zero] at hx
    exact zero_ne_one hx
  have m := (Finset.mem_filter.mp (S.max'_mem ne)).2
  refine ⟨(S.max' ne,decide (0 < x (S.max' ne))),not_le.mp fun h => m (off _ h),hx,?_,fun j h => ?_⟩
  · by_cases p : 0 < x (S.max' ne)
    · simp [p,sgn]
    · simpa [p,sgn] using lt_of_le_of_ne (not_lt.mp p) m
  · by_contra a
    exact absurd (S.le_max' j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,a⟩)) (not_le.mpr h)

private lemma round_apart {p q : Fin n × Bool} (h : p ≠ q) :
    Disjoint ((roundCells n).core p) ((roundCells n).core q) := by
  refine disjoint_left.mpr fun x a b => h ?_
  have nz {r : Fin n × Bool} (c : x ∈ (roundCells n).core r) : x r.1 ≠ 0 := fun e => by
    have := c.2.1; rw [e,mul_zero] at this; exact lt_irrefl _ this
  have e : p.1 = q.1 := le_antisymm (not_lt.mp fun l => nz a (b.2.2 _ l)) (not_lt.mp fun l => nz b (a.2.2 _ l))
  refine Prod.ext e ?_
  have u := a.2.1
  have v := b.2.1
  rw [← e] at v
  rcases p with ⟨i,_ | _⟩ <;> rcases q with ⟨j,_ | _⟩ <;> simp [sgn] at u v ⊢ <;> linarith

/-- The unit sphere of `ℝⁿ` is a complex with two cells in each dimension below `n`. -/
theorem round_complex : CellComplex (roundCells n) univ ∧ Realization (roundCells n) univ = sphere 0 1 := by
  refine ⟨complex_of finite_univ (fun p _ => ⟨⟨roundChart p⟩,toFinite _,fun q hq => ⟨hq,fun r hr =>
    show r.1 < p.1 from lt_trans (show r.1 < q.1 from hr) hq⟩,?_⟩) (fun _ _ => subset_univ _) fun _ _ _ _ h => round_apart h,?_⟩
  · rw [round_closure]
    ext x
    simp only [mem_sdiff,mem_iUnion]
    constructor
    · rintro ⟨⟨one,pos,off⟩,no⟩
      have z : x p.1 = 0 := by
        by_contra h
        have s : sgn p.2 ≠ 0 := by rcases p.2 <;> norm_num [sgn]
        exact no ⟨one,lt_of_le_of_ne pos (mul_ne_zero s h).symm,off⟩
      obtain ⟨q,hq,hx⟩ := round_last one fun j (h : p.1 ≤ j) => h.eq_or_lt.elim (fun e => e ▸ z) (off j)
      exact ⟨q,hq,hx⟩
    · rintro ⟨q,hq,hx⟩
      have hq : q.1 < p.1 := hq
      exact ⟨⟨hx.1,by rw [hx.2.2 _ hq,mul_zero],fun j h => hx.2.2 j (hq.trans h)⟩,fun h =>
        disjoint_left.mp (round_apart fun e => hq.ne (congrArg Prod.fst e)) hx h⟩
  · ext x
    simp only [Realization,definition_4_3,mem_iUnion₂]
    rw [mem_sphere_zero_iff_norm]
    constructor
    · rintro ⟨p,-,hx⟩
      rw [round_closure] at hx
      exact hx.1
    · intro hx
      cases n with
      | zero => exact absurd hx (by rw [Subsingleton.elim x 0,norm_zero]; exact zero_ne_one)
      | succ m =>
        by_cases h : x (Fin.last m) = 0
        · obtain ⟨q,-,hq⟩ := round_last hx (k := Fin.last m) fun j hj => by
            rw [Fin.last_le_iff.mp hj,h]
          exact ⟨q,trivial,subset_closure hq⟩
        · have off : ∀ j, Fin.last m < j → x j = 0 := fun j hj => absurd hj (not_lt.mpr (Fin.le_last j))
          rcases lt_or_gt_of_ne h with h | h
          · exact ⟨(Fin.last m,false),trivial,subset_closure ⟨hx,by simpa [sgn] using h,off⟩⟩
          · exact ⟨(Fin.last m,true),trivial,subset_closure ⟨hx,by simpa [sgn] using h,off⟩⟩

end Round
end
end Kinsey.TopologyOfSurfaces.Chapter05
