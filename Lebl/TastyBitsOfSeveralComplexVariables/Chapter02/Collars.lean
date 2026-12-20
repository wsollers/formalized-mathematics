import Lebl.TastyBitsOfSeveralComplexVariables.Chapter02.Deformation

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter02
open Chapter01 Set Metric Filter
open scoped Topology

section Collar
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {U W : Set E}

private lemma boundary_compl (o : IsOpen U) (h : U ≠ univ) {z : E} (hz : z ∈ U) :
    infDist z (frontier U) = infDist z Uᶜ := by
  obtain ⟨y,hy,e⟩ := exists_mem_frontier_infDist_compl_eq_dist hz h
  exact le_antisymm ((infDist_le_dist_of_mem hy).trans_eq e.symm)
    (infDist_le_infDist_of_subset (fun _ ha hb => ha.2 (by rw [o.interior_eq]; exact hb)) ⟨y,hy⟩)

theorem p095_l23 (o : IsOpen U) (w : IsOpen W) {p z : E} (hp : p ∈ frontier U)
    {r : ℝ} (s : ball p r ⊆ W) (hz : z ∈ U ∩ ball p (r/2)) :
    infDist z (frontier U) = infDist z (frontier (U ∩ W)) := by
  have out : p ∈ Uᶜ := fun h => hp.2 (by rw [o.interior_eq]; exact h)
  have sub : Uᶜ ⊆ (U ∩ W)ᶜ := fun _ hx hy => hx hy.1
  have l : dist z p < r/2 := mem_ball.mp hz.2
  have k : z ∈ W := s (mem_ball.mpr (by linarith [dist_nonneg (x := z) (y := p)]))
  rw [boundary_compl o (nonempty_compl.mp ⟨p,out⟩) hz.1,
    boundary_compl (o.inter w) (nonempty_compl.mp ⟨p,sub out⟩) ⟨hz.1,k⟩]
  refine le_antisymm ((le_infDist ⟨p,sub out⟩).mpr ?_)
    (infDist_le_infDist_of_subset sub ⟨p,out⟩)
  intro y hy
  by_cases yu : y ∈ U
  · have b : r ≤ dist y p := le_of_not_gt fun t => hy ⟨yu,s (mem_ball.mpr t)⟩
    apply (infDist_le_dist_of_mem out).trans
    linarith [dist_triangle y z p,dist_comm y z]
  · exact infDist_le_dist_of_mem (show y ∈ Uᶜ from yu)
abbrev LocalBoundaryDistance := @p095_l23

private lemma psh_agree {f g : E → EReal} (h : p084_l03 U f) (e : EqOn f g U) :
    p084_l03 U g := by
  have c : UpperSemicontinuousOn g U := by
    intro x hx b hb
    rw [← e hx] at hb
    filter_upwards [self_mem_nhdsWithin,h.2.1 x hx b hb] with y hy hyb
    rwa [← e hy]
  refine ⟨fun x hx eq => h.1 x hx ((e hx).trans eq),c,fun a b => ⟨fun x hx => ?_,
    c.comp (line_diff a b).continuous.continuousOn (fun _ hz => hz),?_⟩⟩
  · exact fun eq => h.1 _ hx ((e hx).trans eq)
  intro x r hr s v cv hv rim z hz
  change g (line a b z) ≤ _
  rw [← e (s (ball_subset_closedBall hz))]
  exact (h.2.2 a b).2.2 x r hr s v cv hv
    (fun y hy => (e (s (sphere_subset_closedBall hy))).le.trans (rim y hy)) z hz

private def potential (U : Set E) (x : E) := -Real.log (infDist x (frontier U))

private def nearBoundary (U : Set E) :=
  ∀ p ∈ frontier U, ∃ W, IsOpen W ∧ p ∈ W ∧
    p084_l03 (U ∩ W) (fun z => potential U z)

-- Only a bounded portion of the boundary needs a uniform truncation.
-- The compact part left after removing the good patches misses the frontier.
private lemma bounded_patch (o : IsOpen U) (nu : U.Nonempty) (p : U ≠ univ) (h : nearBoundary U)
    (w : IsOpen W) (b : Bornology.IsBounded W) :
    ∃ a : ℝ, ContinuousOn (fun z => max (potential U z) a) U ∧
      p084_l03 (U ∩ W) (fun z => ↑(max (potential U z) a)) ∧
      ∀ M : ℝ, p090_l48 {z ∈ U ∩ W | max (potential U z) a ≤ M} U := by
  let S := {B : Set E | IsOpen B ∧ p084_l03 (U ∩ B) (fun z => potential U z)}
  let K := closure W \ ⋃₀ S
  have ck : IsCompact K := b.isCompact_closure.diff (isOpen_sUnion fun _ ht => ht.1)
  have away (x) (hx : x ∈ K) : x ∉ frontier U := by
    intro t
    obtain ⟨B,op,m,k⟩ := h x t
    exact hx.2 (mem_sUnion.mpr ⟨B,⟨op,k⟩,m⟩)
  have lo : ∃ ε > 0, ∀ x ∈ K, ε < infDist x (frontier U) := by
    obtain ⟨u,hu⟩ := nu
    obtain ⟨v,hv,_⟩ := exists_mem_frontier_infDist_compl_eq_dist hu p
    by_cases nk : K.Nonempty
    · obtain ⟨x,hx,min⟩ := ck.exists_isMinOn nk (continuous_infDist_pt (frontier U)).continuousOn
      have pos := (isClosed_frontier.notMem_iff_infDist_pos ⟨v,hv⟩).mp (away x hx)
      exact ⟨_,half_pos pos,fun _ hy => (half_lt_self pos).trans_le (min hy)⟩
    · exact ⟨1,one_pos,fun x hx => (nk ⟨x,hx⟩).elim⟩
  obtain ⟨ε,pos,small⟩ := lo
  let a := -Real.log ε
  have distpos (x) (hx : x ∈ U) : 0 < infDist x (frontier U) := by
    rw [boundary_compl o p hx]
    exact (o.isClosed_compl.notMem_iff_infDist_pos (nonempty_compl.mpr p)).mp
      (notMem_compl_iff.mpr hx)
  have ca : ContinuousOn (potential U) U :=
    ((continuous_infDist_pt _).continuousOn.log fun x hx => (distpos x hx).ne').neg
  have konst {A : Set E} (op : IsOpen A) : p084_l03 A (fun _ => (a : EReal)) :=
    support_psh op continuousOn_const fun _ _ =>
      ⟨fun _ => ↑a,differentiableOn_const _, rfl,fun _ _ => le_rfl⟩
  refine ⟨a,ca.sup continuousOn_const,(exercise_2_4_22 (o.inter w)).mpr ?_,fun M => ?_⟩
  · intro x hx
    by_cases good : x ∈ ⋃₀ S
    · obtain ⟨B,hB,xb⟩ := mem_sUnion.mp good
      have op := (o.inter w).inter hB.1
      exact ⟨_,op,⟨hx,xb⟩,inter_subset_left,psh_max
        (hB.2.mono fun _ hy => ⟨hy.1.1,hy.2⟩) (konst op)⟩
    · have op := (o.inter w).inter (isOpen_lt (continuous_const (y := ε))
        (continuous_infDist_pt (frontier U)))
      refine ⟨_,op,⟨hx,small x ⟨subset_closure hx.2,good⟩⟩,inter_subset_left,
        psh_agree (konst op) ?_⟩
      intro y hy
      exact congrArg (fun t : ℝ => (t : EReal)) (max_eq_right
        (neg_le_neg (Real.log_le_log pos (le_of_lt hy.2)))).symm
  · refine ⟨(b.subset (fun _ hz => hz.1.2)).isCompact_closure,?_⟩
    have cl : IsClosed {x : E | Real.exp (-M) ≤ infDist x Uᶜ} :=
      isClosed_le continuous_const (continuous_infDist_pt _)
    refine (closure_minimal ?_ cl).trans ?_
    · intro x hx
      rw [mem_setOf,← boundary_compl o p hx.1.1]
      exact (Real.le_log_iff_exp_le (distpos x hx.1.1)).mp
        (neg_le.mp (max_le_iff.mp hx.2).1)
    · intro x hx
      by_contra miss
      exact (Real.exp_pos (-M)).not_ge ((show Real.exp (-M) ≤ infDist x Uᶜ from hx).trans_eq
        (infDist_zero_of_mem (show x ∈ Uᶜ from miss)))

theorem p095_l32 (d : Chapter00.p006_l08 U) (p : U ≠ univ) (b : Bornology.IsBounded U)
    (h : ∀ x ∈ frontier U, ∃ W, IsOpen W ∧ x ∈ W ∧
      p084_l03 (U ∩ W) (fun z => ↑(-Real.log (infDist z (frontier U))))) :
    ∃ a : ℝ, ContinuousOn (fun z => max (-Real.log (infDist z (frontier U))) a) U ∧
      p084_l03 U (fun z => ↑(max (-Real.log (infDist z (frontier U))) a)) ∧
      definition_2_5_3 U (fun z => max (-Real.log (infDist z (frontier U))) a) := by
  obtain ⟨a,c,k,s⟩ := bounded_patch d.1 d.2.nonempty p h d.1 b
  rw [inter_self] at k s
  exact ⟨a,c,k,fun r => (s r).mono fun _ hz => ⟨hz.1,hz.2.le⟩⟩
abbrev TruncatedCollarExhaustion := @p095_l32

end Collar

variable {n : ℕ} {U : Set (Space n)}

-- Bound the whole disc family by the rim bound before choosing a collar.
-- This avoids any assertion of connectedness for arbitrary ball cuts.
theorem exercise_2_5_15 (d : Chapter00.p006_l08 U)
    (h : ∀ p ∈ frontier U, ∃ W, IsOpen W ∧ p ∈ W ∧ p092_l09 (U ∩ W)) : p092_l09 U := by
  by_cases full : U = univ
  · subst U
    exact ⟨d,fun z => ‖euclid n z‖^2,by fun_prop,
      (square_psh isOpen_univ).linear (euclid n).toContinuousLinearMap (fun _ _ => mem_univ _),
      fun r => ((square_exhaustion r).image (euclid n).symm.continuous.continuousOn
        (show MapsTo (euclid n).symm univ univ from fun _ _ => mem_univ _)).mono
        fun x hx => ⟨euclid n x,⟨mem_univ _,hx.2⟩,(euclid n).symm_apply_apply x⟩⟩
  let V := euclideanDomain U
  let e := euclid n
  have back (z) : e z ∈ V ↔ z ∈ U := by simp [V,euclideanDomain,e]
  have proper : V ≠ univ := fun t => full (eq_univ_of_forall fun z =>
    (back z).mp (t.symm ▸ mem_univ _))
  have o : IsOpen V := d.1.preimage e.symm.continuous
  have near : nearBoundary V := by
    intro x hx
    have bd : e.symm x ∈ frontier U := by
      change x ∈ e.symm.toHomeomorph ⁻¹' frontier U
      rw [Homeomorph.preimage_frontier]; exact hx
    obtain ⟨W,w,m,k⟩ := h _ bd
    let B := e.symm ⁻¹' W
    have bw : IsOpen B := w.preimage e.symm.continuous
    obtain ⟨r,hr,s⟩ := Metric.isOpen_iff.mp bw x m
    have sub : V ∩ ball x (r/2) ⊆ V ∩ B := inter_subset_inter_right _
      ((ball_subset_ball (half_lt_self hr).le).trans s)
    have a : U ∩ W ≠ univ := fun t => full (eq_univ_of_univ_subset
      (t ▸ (inter_subset_left : U ∩ W ⊆ U)))
    have j := (theorem_2_5_6 k.1 a).1.mpr k
    refine ⟨_,isOpen_ball,mem_ball_self (half_pos hr),psh_agree (j.mono sub) ?_⟩
    intro z hz
    change (↑(-Real.log (infDist z (frontier (V ∩ B)))) : EReal) = ↑(potential V z)
    rw [potential,p095_l23 o bw hx s hz]
  apply (theorem_2_5_6 d full).1.mp
  apply theorem_2_5_6_iv_i d full
  intro ι φ hol fit rims
  obtain ⟨M,b⟩ := rims.1.isBounded.subset_closedBall 0
  let W := ball (0 : Space n) (M+1)
  have all (i) : MapsTo (φ i) (closure Chapter00.UnitDisc) (U ∩ W) := by
    intro z hz
    have t : DiffContOnCl ℂ (φ i) Chapter00.UnitDisc := ⟨(hol i).1.1,(hol i).2⟩
    refine ⟨fit i hz,mem_ball_zero_iff.mpr (lt_of_le_of_lt
      (Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball t ?_ hz) (lt_add_one M))⟩
    intro y hy
    simpa using b (subset_closure (mem_iUnion.mpr ⟨i,y,hy,rfl⟩))
  have cut : IsOpen (e.symm ⁻¹' W) := isOpen_ball.preimage e.symm.continuous
  have cb : Bornology.IsBounded (e.symm ⁻¹' W) :=
    (isBounded_ball.isCompact_closure.image e.continuous).isBounded.subset
      fun x hx => ⟨e.symm x,subset_closure hx,e.apply_symm_apply x⟩
  obtain ⟨u,hu⟩ := d.2.nonempty
  obtain ⟨a,c,k,s⟩ := bounded_patch o ⟨e u,(back u).mpr hu⟩ proper near cut cb
  have map : MapsTo e (U ∩ W) (V ∩ e.symm ⁻¹' W) :=
    fun z hz => ⟨(back z).mpr hz.1,by simpa using hz.2⟩
  obtain ⟨R,bd⟩ := rims.1.bddAbove_image (c.comp e.continuous.continuousOn
    (show MapsTo e _ V from fun z hz => (back z).mpr (rims.2 hz)))
  apply ((s R).image e.symm.continuous.continuousOn
    (show MapsTo e.symm V U from fun _ hz => hz)).mono
  apply iUnion_subset
  rintro i _ ⟨z,hz,rfl⟩
  refine ⟨e (φ i z),⟨map (all i hz),EReal.coe_le_coe_iff.mp ?_⟩,e.symm_apply_apply _⟩
  apply (p090_l06 (d.1.inter isOpen_ball) (k.linear e.toContinuousLinearMap map)
    (hol i) (all i) z hz).trans
  apply sSup_le
  rintro _ ⟨y,hy,rfl⟩
  exact EReal.coe_le_coe (bd ⟨y,subset_closure (mem_iUnion.mpr ⟨i,hy⟩),rfl⟩)
abbrev UnboundedBoundaryCriterion := @exercise_2_5_15

theorem lemma_2_5_7 (d : Chapter00.p006_l08 U) :
    p092_l09 U ↔ ∀ p ∈ frontier U, ∃ W, IsOpen W ∧ p ∈ W ∧ p092_l09 (U ∩ W) :=
  ⟨fun h p _ => ⟨univ,isOpen_univ,mem_univ p,by rwa [inter_univ]⟩,exercise_2_5_15 d⟩
abbrev HartogsBoundaryLocal := @lemma_2_5_7

end Lebl.TastyBitsOfSeveralComplexVariables.Chapter02
