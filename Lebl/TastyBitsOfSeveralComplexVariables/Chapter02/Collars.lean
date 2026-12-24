import Lebl.TastyBitsOfSeveralComplexVariables.Chapter02.Deformation
import Lebl.TastyBitsOfSeveralComplexVariables.Chapter02.Transport
import Mathlib.Analysis.Normed.Module.Connected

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

section LocalBarrier

open scoped ContDiff
variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
  {p : X} {D : Set X} {s : X → ℝ}

-- Apply Example 2.5.4 after translating and scaling the ball.
private lemma ballBarrier [FiniteDimensional ℂ X] (p : X) {r : ℝ} (hr : 0 < r) :
    ∃ g : X → ℝ, ContinuousOn g (ball p r) ∧
      p084_l03 (ball p r) (fun x => g x) ∧ definition_2_5_3 (ball p r) g := by
  let T (x : X) := r⁻¹ • (x-p)
  let S (y : X) := r • y + p
  have forward : MapsTo T (ball p r) (ball 0 1) := by
    intro x hx
    rw [mem_ball,dist_eq_norm] at hx
    rw [mem_ball,dist_zero_right]
    unfold T
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr),inv_mul_lt_iff₀ hr,mul_one]
    exact hx
  have back : MapsTo S (ball 0 1) (ball p r) := by
    intro y hy
    rw [mem_ball,dist_zero_right] at hy
    rw [mem_ball,dist_eq_norm]
    unfold S
    rw [add_sub_cancel_right,norm_smul,Real.norm_eq_abs,abs_of_pos hr]
    simpa using mul_lt_mul_of_pos_left hy hr
  obtain ⟨cont,psh,exhaust,_⟩ := example_2_5_4 (E := X)
  have continuous : ContinuousOn (logBarrier ∘ T) (ball p r) :=
    cont.comp (by unfold T; fun_prop) forward
  refine ⟨_,continuous,⟨fun _ _ => EReal.coe_ne_top _,
    (continuous_coe_real_ereal.comp_continuousOn continuous).upperSemicontinuousOn,?_⟩,?_⟩
  · intro a v
    have eq : T ∘ line a v = line (T a) (r⁻¹ • v) := by
      ext z
      simp only [Function.comp_apply,T,line,show a + z • v - p = a - p + z • v by abel,
        smul_add,smul_comm r⁻¹ z]
    change p078_l30 _ (((fun y => (logBarrier y : EReal)) ∘ T) ∘ line a v)
    rw [Function.comp_assoc,eq]
    apply (psh.2.2 _ _).mono
    rw [← eq]
    exact fun _ hz => forward hz
  · intro c
    apply ((exhaust c).image (by unfold S; fun_prop) back).mono
    intro x hx
    exact ⟨T x,⟨forward hx.1,hx.2⟩,by simp [T,S,smul_inv_smul₀ hr.ne']⟩

private lemma nonnegativeTrace (opened : IsOpen D) (smooth : ContDiffOn ℝ 2 s D)
    (positive : ∀ x ∈ D, ∀ c, 0 ≤ (p066_l90 s x c c).re) :
    p084_l03 D (fun x => s x) := by
  refine ⟨fun _ _ => EReal.coe_ne_top _,
    (continuous_coe_real_ereal.comp_continuousOn smooth.continuousOn).upperSemicontinuousOn,?_⟩
  intro a v
  have affine : ContDiff ℝ 2 (line a v) := by unfold line; fun_prop
  apply (proposition_2_4_6 (opened.preimage affine.continuous)
    (smooth.comp affine.contDiffOn (fun _ h => h))).mpr
  intro z hz
  rw [lineLaplacian opened smooth a v hz]
  exact mul_nonneg (by norm_num) (positive _ hz v)

-- The text takes an actual ball cut. On a sufficiently small ball
-- the nonlinear remainder of s is 1/4-Lipschitz. This makes the
-- portion above the graph star-shaped about p + (r/2) n.
private lemma connectedGraphCut {n : X} (unit : ‖n‖ = 1)
    (equation : oriented ∞ D p s) (shift : ∀ y t, s (y + t • n) = s y - t) :
    ∃ V ∈ 𝓝 p, ∀ r : ℝ, 0 < r → ball p r ⊆ V → IsConnected (D ∩ ball p r) := by
  obtain ⟨smooth,_,zero,_⟩ := local_data equation.1
  let L := fderiv ℝ s p
  let g (x : X) := s x - L x
  have regular : ContDiffAt ℝ 1 g p := (smooth.of_le (by simp)).sub L.contDiff.contDiffAt
  have flat : fderiv ℝ g p = 0 := by
    unfold g
    rw [fderiv_fun_sub (smooth.differentiableAt (by simp)) L.differentiableAt,
      L.fderiv,show fderiv ℝ s p = L by rfl,sub_self]
  obtain ⟨V,hV,lip⟩ := regular.exists_lipschitzOnWith_of_nnnorm_lt (1/4) (by rw [flat]; norm_num)
  refine ⟨_,inter_mem hV equation.2,?_⟩
  intro r hr sub
  have sign (x) (hx : x ∈ ball p r) : x ∈ D ↔ s x < 0 := (sub hx).2.1
  have estimate (x y) (hx : x ∈ ball p r) (hy : y ∈ ball p r) :
      g x - g y ≤ (1/4:ℝ) * ‖x-y‖ := by
    have bound := lip.dist_le_mul x (sub hx).1 y (sub hy).1
    rw [Real.dist_eq,dist_eq_norm] at bound
    exact (le_abs_self _).trans (by simpa using bound)
  let q := p + (r/2) • n
  have inside : q ∈ ball p r := by
    rw [mem_ball,dist_eq_norm]
    unfold q
    rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos (half_pos hr),unit,mul_one]
    exact half_lt_self hr
  have hq : q ∈ D ∩ ball p r :=
    ⟨(sign _ inside).mpr (by unfold q; rw [shift,zero]; linarith),inside⟩
  suffices star : StarConvex ℝ q (D ∩ ball p r) from (star.isPathConnected hq).isConnected
  intro x hx a b ha hb sum
  have hp := mem_ball_self (x := p) hr
  have yBall := (convex_ball p r) inside hx.2 ha hb sum
  refine ⟨(sign _ yBall).mpr ?_,yBall⟩
  let w := a • p + b • x
  have hw : w ∈ ball p r := (convex_ball p r) hp hx.2 ha hb sum
  have dx : ‖x - p‖ < r := by rw [← dist_eq_norm]; exact hx.2
  have same : w - x = a • (p - x) := by
    unfold w
    rw [show b = 1 - a by linarith,sub_smul,one_smul,smul_sub]
    abel
  have err := estimate w x hw hx.2
  rw [same,norm_smul,Real.norm_eq_abs,abs_of_nonneg ha,norm_sub_rev] at err
  have err' := mul_le_mul_of_nonneg_left (estimate x p hx.2 hp) ha
  have linear : L w = a * L p + b * L x := by simp [w]
  rw [show a • q + b • x = w + (a * (r/2)) • n by
    unfold q w; rw [smul_add,mul_smul]; abel,shift]
  unfold g at err err'
  rw [linear] at err
  rw [zero] at err'
  have nonpositive := mul_nonpos_of_nonneg_of_nonpos hb ((sign x hx.2).mp hx.1).le
  have strict : a * ‖x-p‖ + b * s x < a * r := by
    rcases ha.eq_or_lt with equal|pos
    · have one : b = 1 := by linarith
      simpa [← equal,one] using (sign x hx.2).mp hx.1
    · linarith [mul_lt_mul_of_pos_left dx pos]
  linarith [congrArg (· * s x) sum,congrArg (· * L x) sum]

private lemma graphExhaustion [FiniteDimensional ℂ X]
    (domain : p066_l69 false D) (hp : p ∈ frontier D) :
    ∃ W, IsOpen W ∧ p ∈ W ∧ p092_l09 (D ∩ W) := by
  obtain ⟨n,s,unit,equation,shift,_,testNear⟩ := p096_l48 domain hp
  have smooth := (local_data equation.1).1
  obtain ⟨M,_,estimate⟩ := p096_l88 smooth unit testNear
  let A : ℝ := 3^4 * M^2 / 4 + 1
  have large : 3^4 * M^2 / 4 ≤ A := (lt_add_one _).le
  have regular : ∀ᶠ x in 𝓝 p, ContDiffAt ℝ 2 s x :=
    (smooth.of_le (WithTop.coe_le_coe.mpr le_top : 2 ≤ (∞ : WithTop ℕ∞))).eventually (by simp)
  obtain ⟨V,hV,connected⟩ := connectedGraphCut unit equation shift
  obtain ⟨r,hr,sub⟩ := Metric.mem_nhds_iff.mp (inter_mem hV ((regular.and equation.2).and estimate))
  have all {x} (hx : x ∈ ball p r) := (sub hx).2
  let B := ball p r
  have sign (x) (hx : x ∈ B) : x ∈ D ↔ s x < 0 := (all hx).1.2.1
  have openCut : IsOpen (D ∩ B) := domain.1.1.inter isOpen_ball
  let C := D ∩ B
  refine ⟨B,isOpen_ball,mem_ball_self hr,?_⟩
  have inBall : C ⊆ B := inter_subset_right
  have negative (x) (hx : x ∈ C) : s x < 0 := (sign x (inBall hx)).mp hx.1
  have twice : ContDiffOn ℝ 2 (definerBarrier s A) C := by
    intro x hx
    have logTerm := ((all (inBall hx)).1.1.neg.log (neg_pos.mpr (negative x hx)).ne').neg
    exact (logTerm.add (contDiffAt_const.mul (contDiffAt_id.norm_sq ℂ))).contDiffWithinAt
  have positive := nonnegativeTrace openCut twice fun x hx c =>
    (p097_l112 (all (inBall hx)).1.1 (negative x hx) (all (inBall hx)).2.2 large c).2
  obtain ⟨g,cont,psh,exhaust⟩ := ballBarrier p hr
  refine ⟨⟨openCut,connected r hr (fun _ h => (sub h).1)⟩,
    fun x => max (definerBarrier s A x) (g x),twice.continuousOn.sup (cont.mono inBall),
    psh_max positive (psh.mono inBall),fun t => ?_⟩
  -- The ball exhaustion excludes the sphere. The other term then
  -- keeps the closure of the sublevel on the negative side of s.
  let K := {x ∈ C | max (definerBarrier s A x) (g x) < t}
  have compact := (exhaust t).mono (L := K)
    (fun _ h => ⟨inBall h.1,(max_lt_iff.mp h.2).2⟩)
  refine ⟨compact.1,fun x hx => ⟨(sign x (compact.2 hx)).mpr ?_,compact.2 hx⟩⟩
  haveI : (𝓝[K] x).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hx
  have lower : Real.exp (-t) ≤ -s x := by
    apply ge_of_tendsto ((all (compact.2 hx)).1.1.continuousAt.continuousWithinAt
      (s := K)).neg
    filter_upwards [self_mem_nhdsWithin] with y hy
    have term : -Real.log (-s y) + A * ‖y‖^2 < t := (max_lt_iff.mp hy.2).1
    apply (Real.le_log_iff_exp_le (neg_pos.mpr (negative y hy.1))).mp
    linarith [show 0 ≤ A * ‖y‖^2 by unfold A; positivity]
  linarith [Real.exp_pos (-t)]

-- The coordinate space used for domains has the product norm.
-- Pass to the Euclidean norm for the orthogonal split on pp. 96–97.
private lemma leviInEuclideanSpace (domain : p066_l69 false U) :
    p066_l69 false (euclideanDomain U) := by
  let e := (euclid n).symm
  have hypersurface : definition_2_2_1 ∞ (frontier U) := by
    intro p hp
    obtain ⟨r,hr⟩ := domain.2.1.2 p hp
    exact ⟨r,hr.1⟩
  have transport := proposition_2_2_6 isOpen_univ isOpen_univ
    (e.symm.contDiff.restrict_scalars ℝ).contDiffOn (e.contDiff.restrict_scalars ℝ).contDiffOn
    (mapsTo_univ _ _) (mapsTo_univ _ _) (fun z _ => e.apply_symm_apply z)
    (fun z _ => e.symm_apply_apply z) (subset_univ _) hypersurface
  have boundary (x) (hx : x ∈ frontier (euclideanDomain U)) :
      ∃ r, oriented ∞ (euclideanDomain U) x r ∧ leviTest false r x := by
    have side : e x ∈ frontier U := by
      change x ∈ e.toHomeomorph ⁻¹' frontier U
      rw [Homeomorph.preimage_frontier]
      exact hx
    obtain ⟨_,r,hr,positive⟩ := domain.2.2.2 _ side
    have pull := ((transport.2 _ side).2 r hr.1).1
    have edge : e.symm '' frontier U = frontier (euclideanDomain U) :=
      (congrFun e.toHomeomorph.image_symm (frontier U)).trans (e.toHomeomorph.preimage_frontier U)
    rw [e.symm_apply_apply,edge] at pull
    refine ⟨r ∘ e,⟨pull,?_⟩,?_⟩
    · change ∀ᶠ y in 𝓝 x, (y ∈ e ⁻¹' U ↔ _ ) ∧
        (y ∉ closure (e.toHomeomorph ⁻¹' U) ↔ 0 < (r ∘ e) y)
      rw [← e.toHomeomorph.preimage_closure]
      exact e.continuous.continuousAt.eventually hr.2
    · have twice : ContDiffAt ℝ 2 r (e x) :=
        (local_data hr.1).1.of_le (WithTop.coe_le_coe.mpr le_top)
      have chain := p071_l207 (e.contDiff.contDiffAt (x := x)) twice
      exact (((chain.2 e.toLinearEquiv (fun v => by rw [e.fderiv]; rfl)).2.2 false).mpr positive)
  have smooth : p054_l25 (euclideanDomain U) :=
    ⟨domain.1.1.preimage e.continuous,fun x hx => (boundary x hx).imp fun _ h => h.1⟩
  exact ⟨⟨smooth.1,e.toHomeomorph.isConnected_preimage.mpr domain.1.2⟩,
    smooth,by simp,fun x hx => ⟨smooth,boundary x hx⟩⟩

theorem p098_l77 (domain : p066_l69 false U) :
    (∀ p ∈ frontier U, ∃ W, IsOpen W ∧ p ∈ W ∧ p092_l09 (U ∩ W)) ∧ p092_l09 U := by
  suffices near : ∀ p ∈ frontier U, ∃ W, IsOpen W ∧ p ∈ W ∧ p092_l09 (U ∩ W) from
    ⟨near,(lemma_2_5_7 domain.1).mpr near⟩
  intro p hp
  let e := euclid n
  have edge : e p ∈ frontier (euclideanDomain U) := by
    change e p ∈ frontier (e.symm.toHomeomorph ⁻¹' U)
    rw [← Homeomorph.preimage_frontier]
    simpa using hp
  obtain ⟨W,op,pw,d,f,cont,psh,exhaust⟩ :=
    graphExhaustion (leviInEuclideanSpace domain) edge
  have eq : U ∩ e ⁻¹' W = e ⁻¹' (euclideanDomain U ∩ W) := by
    ext x
    simp [euclideanDomain,e]
  refine ⟨e ⁻¹' W,op.preimage e.continuous,pw,?_⟩
  rw [eq]
  have maps : MapsTo e (e ⁻¹' (euclideanDomain U ∩ W)) (euclideanDomain U ∩ W) :=
    fun _ hx => hx
  have back : MapsTo e.symm (euclideanDomain U ∩ W) (e ⁻¹' (euclideanDomain U ∩ W)) :=
    fun _ hx => by simpa using hx
  exact ⟨⟨d.1.preimage e.continuous,e.toHomeomorph.isConnected_preimage.mpr d.2⟩,
    f ∘ e,cont.comp e.continuous.continuousOn maps,psh.linear e.toContinuousLinearMap maps,
    fun t => ((exhaust t).image e.symm.continuous.continuousOn back).mono
      fun x hx => ⟨e x,⟨maps hx.1,hx.2⟩,e.symm_apply_apply x⟩⟩
abbrev LeviImpliesHartogs := @p098_l77

-- A smooth correction to the logarithmic potential has bounded
-- complex Hessian near p. We can pay for it by increasing A.
private lemma traceSum {f g : X → ℝ} {x : X} (hf : ContDiffAt ℝ 2 f x)
    (hg : ContDiffAt ℝ 2 g x) (v : X) :
    (p066_l90 (fun y => f y + g y) x v v).re =
      (p066_l90 f x v v).re + (p066_l90 g x v v).re := by
  have sum : fderiv ℝ (fun y => f y + g y) =ᶠ[𝓝 x]
      fun y => fderiv ℝ f y + fderiv ℝ g y := by
    filter_upwards [hf.eventually (by simp),hg.eventually (by simp)] with y h k
    exact fderiv_fun_add (h.differentiableAt (by norm_num)) (k.differentiableAt (by norm_num))
  have df : ContDiffAt ℝ 1 (fderiv ℝ f) x := hf.fderiv_right (by norm_num)
  have dg : ContDiffAt ℝ 1 (fderiv ℝ g) x := hg.fderiv_right (by norm_num)
  rw [p068_l03,p068_l03,p068_l03]
  unfold p058_l58
  rw [sum.fderiv_eq,fderiv_fun_add df.differentiableAt_one dg.differentiableAt_one]
  simp only [add_apply]
  ring

private lemma traceBound {g : X → ℝ} (smooth : ContDiffAt ℝ ∞ g p) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ x in 𝓝 p, ∀ c : X, -(B * ‖c‖^2) ≤ (p066_l90 g x c c).re := by
  have diff : ContDiffAt ℝ 1 (fderiv ℝ g) p :=
    smooth.fderiv_right (WithTop.coe_le_coe.mpr le_top)
  have continuous : ContinuousAt (p058_l58 g) p := diff.continuousAt_fderiv (by simp)
  let B := ‖p058_l58 g p‖ + 1
  have large : 0 ≤ B := by unfold B; positivity
  have normBound {Y : Type} [NormedAddCommGroup Y] {f : X → Y} (h : ContinuousAt f p) :
      ∀ᶠ x in 𝓝 p, ‖f x‖ < ‖f p‖ + 1 :=
    h.norm.eventually (gt_mem_nhds (lt_add_one _))
  refine ⟨B,large,?_⟩
  filter_upwards [normBound (f := p058_l58 g) continuous] with x hx
  have lower (v : X) : -(B * ‖v‖ * ‖v‖) ≤ p058_l58 g x v v := by
    apply (abs_le.mp ?_).1
    rw [← Real.norm_eq_abs]
    exact ((p058_l58 g x v).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right (((p058_l58 g x).le_opNorm v).trans
        (mul_le_mul_of_nonneg_right hx.le (norm_nonneg v))) (norm_nonneg v))
  intro c
  have rotated := lower (Complex.I • c)
  rw [norm_smul,Complex.norm_I,one_mul] at rotated
  rw [p068_l03]
  linarith [lower c,mul_nonneg large (sq_nonneg ‖c‖)]

-- Exercise 2.5.16. A positive multiplier preserves the negative side.
-- Nonvanishing alone would allow the reversed sign (exercise_2_5_16_sign).
lemma positiveBarrier [FiniteDimensional ℂ X] {n : X} {φ : X → ℝ}
    (openD : IsOpen D) (equation : oriented ∞ D p s) (unit : ‖n‖ = 1)
    (testNear : ∀ᶠ x in 𝓝 p, fderiv ℝ s x n = -1 ∧ leviTest false s x)
    (regular : ContDiffAt ℝ ∞ φ p) (positive : 0 < φ p) :
    ∃ V ∈ 𝓝 p, ∃ A₀ : ℝ, ∀ A ≥ A₀, (∀ x ∈ D ∩ V, φ x * s x < 0) ∧
      p084_l03 (D ∩ V) (fun x => ↑(definerBarrier (fun y => φ y * s y) A x)) := by
  let g := fun y => -Real.log (φ y)
  have smooth := (local_data equation.1).1
  obtain ⟨M,_,estimate⟩ := p096_l88 smooth unit testNear
  let a := 3^4 * M^2 / 4
  have dg : ContDiffAt ℝ ∞ g p := (regular.log positive.ne').neg
  obtain ⟨B,nonnegative,lower⟩ := traceBound dg
  have both : ∀ᶠ x in 𝓝 p, ContDiffAt ℝ 2 s x ∧ ContDiffAt ℝ 2 g x := by
    have order : (2 : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
    exact ((smooth.of_le order).eventually (by simp)).and ((dg.of_le order).eventually (by simp))
  have good := both.and ((regular.continuousAt.eventually (lt_mem_nhds positive)).and
    (equation.2.and (estimate.and lower)))
  obtain ⟨V,sub,opened,pv⟩ := _root_.mem_nhds_iff.mp good
  refine ⟨V,opened.mem_nhds pv,a+B,fun A hA => ?_⟩
  have signs (x) (hx : x ∈ D ∩ V) : 0 < φ x ∧ s x < 0 :=
    ⟨(sub hx.2).2.1,(sub hx.2).2.2.1.1.mp hx.1⟩
  refine ⟨fun x hx => mul_neg_of_pos_of_neg (signs x hx).1 (signs x hx).2,?_⟩
  have twice (x) (hx : x ∈ D ∩ V) : ContDiffAt ℝ 2 (definerBarrier s A) x := by
    have logTerm := ((sub hx.2).1.1.neg.log (neg_pos.mpr (signs x hx).2).ne').neg
    exact logTerm.add (contDiffAt_const.mul (contDiffAt_id.norm_sq ℂ))
  have sum : ContDiffOn ℝ 2 (fun x => definerBarrier s A x + g x) (D ∩ V) :=
    fun x hx => ((twice x hx).add (sub hx.2).1.2).contDiffWithinAt
  apply psh_agree (nonnegativeTrace (openD.inter opened) sum ?_)
  · intro x hx
    obtain ⟨pos,neg⟩ := signs x hx
    apply congrArg (fun t : ℝ => (t : EReal))
    dsimp only [definerBarrier,g]
    rw [← mul_neg,Real.log_mul pos.ne' (neg_ne_zero.mpr neg.ne)]
    ring
  intro x hx c
  obtain ⟨⟨regularS,regularG⟩,_,_,⟨_,bound⟩,error⟩ := sub hx.2
  have neg := (signs x hx).2
  have base := p097_l112 regularS neg bound (le_refl a) c
  have enlarged := p097_l112 regularS neg bound
    (show a ≤ A from (le_add_of_nonneg_right nonnegative).trans hA) c
  rw [traceSum (twice x hx) regularG, enlarged.1]
  linarith [base.1,base.2,error c,mul_le_mul_of_nonneg_right hA (sq_nonneg ‖c‖)]

theorem exercise_2_5_16_positive [FiniteDimensional ℂ X] (domain : p066_l69 false D)
    (hp : p ∈ frontier D) :
    ∃ s, oriented ∞ D p s ∧ ∀ φ : X → ℝ, ContDiffAt ℝ ∞ φ p → 0 < φ p →
      ∃ V ∈ 𝓝 p, ∃ A₀ : ℝ, ∀ A ≥ A₀, (∀ x ∈ D ∩ V, φ x * s x < 0) ∧
        p084_l03 (D ∩ V) (fun x => ↑(definerBarrier (fun y => φ y * s y) A x)) := by
  obtain ⟨n,s,unit,equation,_,_,testNear⟩ := p096_l48 domain hp
  exact ⟨s,equation,fun _ => positiveBarrier domain.1.1 equation unit testNear⟩

abbrev PositiveDefinerChange := @exercise_2_5_16_positive

end LocalBarrier

section FlatLines

open scoped ContDiff
variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
  {M : Set X} {p : X} {s : X → ℝ}

-- Vanishing is independent even of the choice of side. The multiplier
-- relating the two Hessians need not be positive for this argument.
private lemma flatEquation [FiniteDimensional ℂ X]
    (flat : p077_l44 M) (level : p054_l20 ∞ M p s) :
    ∀ v : p064_l110 s p, p066_l71 s p v = 0 := by
  obtain ⟨r,other,zero⟩ := flat p level.1
  have regular : (fderiv ℝ r p).toLinearMap ≠ 0 := fun h =>
    (local_data other).2.1 (ContinuousLinearMap.ext fun v => DFunLike.congr_fun h v)
  obtain ⟨u,hu⟩ := LinearMap.surjective regular 1
  change fderiv ℝ r p u = 1 at hu
  rintro ⟨v,hv,hiv⟩
  change v ∈ definition_2_2_3 s p at hv
  change Complex.I • v ∈ definition_2_2_3 s p at hiv
  rw [exercise_2_2_3 level other] at hv hiv
  have value := zero ⟨v,hv,hiv⟩
  change (p066_l90 r p v v).re = 0 at value
  change (p066_l90 s p v v).re = 0
  rw [p068_l03,tangentHessianScale other level hu v hv v hv,
    tangentHessianScale other level hu _ hiv _ hiv,← mul_add,mul_div_assoc,
    ← p068_l03,value,mul_zero]

private lemma flatGraph [FiniteDimensional ℂ X] (flat : p077_l44 M) (hp : p ∈ M) :
    ∃ (n : X) (s : X → ℝ), ‖n‖ = 1 ∧ p054_l20 ∞ M p s ∧
      (∀ x t, s (x + t • n) = s x - t) ∧
      ∀ᶠ x in 𝓝 p, fderiv ℝ s x n = -1 ∧ ∀ v : p064_l110 s x, p066_l71 s x v = 0 := by
  letI : InnerProductSpace ℝ X := InnerProductSpace.complexToReal
  obtain ⟨r,other,_⟩ := flat p hp
  obtain ⟨n,s,unit,level,_,shift,slope,_⟩ := levelGraphEquation other
  obtain ⟨smooth,_,zero,_⟩ := local_data level
  have valid : ∀ᶠ y in 𝓝 p, s y = 0 → p054_l20 ∞ M y s := by
    obtain ⟨_,V,hV,op,d,eq⟩ := level
    filter_upwards [hV] with y hy
    exact fun sy => ⟨(eq y hy).2.mpr sy,V,op.mem_nhds hy,op,d,eq⟩
  have project : Tendsto (fun x => x + s x • n) (𝓝 p) (𝓝 p) := by
    have c : ContinuousAt (fun x => x + s x • n) p :=
      continuousAt_id.add (smooth.continuousAt.smul continuousAt_const)
    simpa only [zero,zero_smul,add_zero] using c.tendsto
  refine ⟨n,s,unit,level,shift,?_⟩
  filter_upwards [slope,project.eventually valid] with x hx near
  have graph := near (by rw [shift,sub_self])
  obtain ⟨first,second⟩ := verticalDerivatives shift x (s x)
  refine ⟨hx,fun v => ?_⟩
  have tangent : v.val ∈ p064_l110 s (x + s x • n) := by
    change fderiv ℝ s (x + s x • n) v = 0 ∧ fderiv ℝ s (x + s x • n) (Complex.I • v.val) = 0
    rw [first]
    exact v.property
  simpa only [p066_l71,p068_l03,second] using flatEquation flat graph ⟨v.val,tangent⟩

-- Radial retraction gives the punctured closed disc as a continuous
-- image of the punctured plane.
private lemma puncturedDisc {r : ℝ} (hr : 0 < r) :
    IsPreconnected (closedBall (0 : ℂ) r \ {0}) := by
  let scale (z : ℂ) := min 1 (r / ‖z‖)
  let retract (z : ℂ) := scale z • z
  have cont : ContinuousOn retract ({0}ᶜ : Set ℂ) := by
    unfold retract scale
    exact (continuousOn_const.inf (continuousOn_const.div continuous_norm.continuousOn
      (fun z hz => norm_ne_zero_iff.mpr hz))).smul continuousOn_id
  have image : retract '' ({0}ᶜ : Set ℂ) = closedBall 0 r \ {0} := by
    ext z
    constructor
    · rintro ⟨w,hw,rfl⟩
      have pos := norm_pos_iff.mpr (show w ≠ 0 from hw)
      have lower : 0 < scale w := lt_min zero_lt_one (div_pos hr pos)
      refine ⟨?_,smul_ne_zero lower.ne' (show w ≠ 0 from hw)⟩
      rw [mem_closedBall,dist_zero_right]
      unfold retract
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos lower]
      exact (le_div_iff₀ pos).mp (min_le_right _ _)
    · rintro ⟨hz,nz⟩
      rw [mem_closedBall,dist_zero_right] at hz
      have pos := norm_pos_iff.mpr (show z ≠ 0 from nz)
      have eq : scale z = 1 := min_eq_left ((one_le_div pos).mpr hz)
      exact ⟨z,nz,by simp [retract,eq]⟩
  rw [← image]
  exact (isConnected_compl_singleton_of_one_lt_rank (by simp) (0:ℂ)).isPreconnected.image
    retract cont

-- Translate the disc a short distance along the normal. Its rims
-- stay in a compact part of the negative side, whereas the value
-- of the logarithmic barrier at its center grows without bound.
private lemma negativeDiscImpossible [FiniteDimensional ℂ X] {n : X}
    (smooth : ContDiffAt ℝ ∞ s p) (zero : s p = 0)
    (unit : ‖n‖ = 1) (shift : ∀ x t, s (x + t • n) = s x - t)
    (near : ∀ᶠ x in 𝓝 p, fderiv ℝ s x n = -1 ∧ leviTest false s x)
    (v : X) (side : ∀ᶠ z in 𝓝[≠] (0 : ℂ), s (line p v z) < 0) : False := by
  obtain ⟨B,_,estimate⟩ := p096_l88 smooth unit near
  let A : ℝ := 3^4 * B^2 / 4 + 1
  have large : 3^4 * B^2 / 4 ≤ A := (lt_add_one _).le
  have regular : ∀ᶠ x in 𝓝 p, ContDiffAt ℝ 2 s x :=
    (smooth.of_le (WithTop.coe_le_coe.mpr le_top : 2 ≤ (∞ : WithTop ℕ∞))).eventually (by simp)
  obtain ⟨V,sub,opened,pv⟩ := _root_.mem_nhds_iff.mp (regular.and estimate)
  let D := V ∩ {x | s x < 0}
  have cont : ContinuousOn s V := fun _ hx => (sub hx).1.continuousAt.continuousWithinAt
  have openD : IsOpen D := cont.isOpen_inter_preimage opened (isOpen_Iio (a := 0))
  have twice : ContDiffOn ℝ 2 (definerBarrier s A) D := by
    intro x hx
    have logTerm := ((sub hx.1).1.neg.log (neg_pos.mpr (show s x < 0 from hx.2)).ne').neg
    exact (logTerm.add (contDiffAt_const.mul (contDiffAt_id.norm_sq ℂ))).contDiffWithinAt
  have psh := nonnegativeTrace openD twice fun x hx c =>
    (p097_l112 (sub hx.1).1 hx.2 (sub hx.1).2.2 large c).2
  let lift (y : ℂ × ℝ) := line (p + y.2 • n) v y.1
  have move : Continuous lift := by unfold lift line; fun_prop
  have stay : ∀ᶠ y in 𝓝 (0 : ℂ × ℝ), lift y ∈ V :=
    move.continuousAt.eventually (opened.mem_nhds (by simpa [lift,line] using pv))
  have below : ∀ᶠ y in 𝓝 (0 : ℂ × ℝ), y.1 ≠ 0 → s (line p v y.1) < 0 :=
    (continuousAt_fst (p := (0 : ℂ × ℝ))).eventually
      (show ∀ᶠ z in 𝓝 (0 : ℂ), z ≠ 0 → s (line p v z) < 0 from
        eventually_nhdsWithin_iff.mp side)
  obtain ⟨r,hr,small⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (stay.and below)
  have inside (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) r) (t : ℝ) (ht : t ∈ Icc 0 r)
      (nonzero : z ≠ 0 ∨ 0 < t) : lift (z,t) ∈ D := by
    have close : (z,t) ∈ closedBall (0 : ℂ × ℝ) r := by
      rw [mem_closedBall,Prod.dist_eq,max_le_iff]
      exact ⟨mem_closedBall.mp hz,by simpa [Real.dist_eq,abs_of_nonneg ht.1] using ht.2⟩
    refine ⟨(small close).1,?_⟩
    change s (lift (z,t)) < 0
    rw [show lift (z,t) = line p v z + t • n by unfold lift line; dsimp; abel,shift]
    by_cases ne : z = 0
    · simpa [line,ne,zero] using nonzero.resolve_left (not_not.mpr ne)
    · exact sub_neg.mpr (((small close).2 ne).trans_le ht.1)
  let rims := sphere (0 : ℂ) r ×ˢ Icc 0 r
  have rim : MapsTo lift rims D := fun y hy =>
    inside y.1 (sphere_subset_closedBall hy.1) y.2 hy.2
      (.inl (ne_of_mem_sphere hy.1 hr.ne'))
  have compact : IsCompact rims := (isCompact_sphere _ _).prod isCompact_Icc
  obtain ⟨K,bound⟩ := compact.bddAbove_image (twice.continuousOn.comp move.continuousOn rim)
  let t := min r (Real.exp (-K-1))
  have pos : 0 < t := lt_min hr (Real.exp_pos _)
  have ht : t ∈ Icc 0 r := ⟨pos.le,min_le_left _ _⟩
  have upper : definerBarrier s A (line (p + t • n) v 0) ≤ K := by
    apply EReal.coe_le_coe_iff.mp
    exact (psh.2.2 (p + t • n) v).2.2 0 r hr
      (fun z hz => inside z hz t ht (.inr pos)) (fun _ => K) continuousOn_const
      (InnerProductSpace.harmonicOnNhd_const K) (fun z hz => EReal.coe_le_coe (bound ⟨(z,t),⟨hz,ht⟩,rfl⟩))
      0 (mem_ball_self hr)
  simp only [definerBarrier,line,zero_smul,add_zero,shift,zero,zero_sub,neg_neg] at upper
  have logBound := (Real.log_le_iff_le_exp pos).mpr (min_le_right r (Real.exp (-K-1)))
  have nonnegative : 0 ≤ A * ‖p + t • n‖^2 := by unfold A; positivity
  linarith

-- Exercise 2.3.23 (supplied proof). The argument works for every
-- complex line through p, in particular for a tangent line.
theorem exercise_2_3_23 [FiniteDimensional ℂ X] (flat : p077_l44 M)
    (hp : p ∈ M) {v : X} (hv : v ≠ 0) :
    ∃ᶠ x in 𝓝[≠] p, x ∈ range (line p v) ∩ M := by
  obtain ⟨n,s,unit,level,shift,near⟩ := flatGraph flat hp
  obtain ⟨smooth,_,zero,_⟩ := local_data level
  obtain ⟨_,V,hV,op,d,eq⟩ := level
  intro isolated
  have through : Tendsto (line p v) (𝓝 0) (𝓝 p) := by
    simpa [line] using (line_diff p v).continuous.continuousAt (x := 0) |>.tendsto
  have avoid := through.eventually (eventually_nhdsWithin_iff.mp isolated)
  obtain ⟨r,hr,small⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    ((through.eventually (show ∀ᶠ x in 𝓝 p, x ∈ V from hV)).and avoid)
  let P := closedBall (0 : ℂ) r \ {0}
  have cont : ContinuousOn (s ∘ line p v) P := d.continuousOn.comp
    (line_diff p v).continuous.continuousOn (fun _ h => (small h.1).1)
  have nonzero (z : ℂ) (hz : z ∈ P) : s (line p v z) ≠ 0 := by
    intro heq
    have ne : line p v z ≠ p := by
      simpa only [line,ne_eq,add_eq_left] using smul_ne_zero (show z ≠ 0 from hz.2) hv
    exact (small hz.1).2 ne ⟨⟨z,rfl⟩,(eq _ (small hz.1).1).2.mpr heq⟩
  have punctured : P ∈ 𝓝[≠] (0 : ℂ) :=
    inter_mem (mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds _ hr)) self_mem_nhdsWithin
  by_cases negative : ∃ z ∈ P, s (line p v z) < 0
  · obtain ⟨a,ha,below⟩ := negative
    refine negativeDiscImpossible smooth zero unit shift ?_ v ?_
    · filter_upwards [near] with x hx using ⟨hx.1,((p077_l45 s x).mp hx.2).1⟩
    · filter_upwards [punctured] with z hz
      by_contra! above
      obtain ⟨w,hw,zeroAt⟩ := (puncturedDisc hr).intermediate_value ha hz cont
        (show (0 : ℝ) ∈ Icc _ _ from ⟨below.le,above⟩)
      exact nonzero w hw zeroAt
  · refine negativeDiscImpossible smooth.neg (by simp [zero]) (n := -n)
      (by simpa using unit) ?_ ?_ v ?_
    · intro x t
      simp only [smul_neg,← neg_smul,shift]
      ring
    · filter_upwards [near] with x hx
      exact ⟨by simp [fderiv_fun_neg,hx.1],((p077_l45 s x).mp hx.2).2⟩
    · filter_upwards [punctured] with z hz
      exact neg_neg_of_pos (lt_of_le_of_ne (le_of_not_gt fun h => negative ⟨z,hz,h⟩)
        (nonzero z hz).symm)

abbrev NonisolatedFlatLines := @exercise_2_3_23

-- Exercise 2.3.24, with the nonemptiness and dimension hypotheses
-- needed by the farthest-point argument. Flatness itself supplies
-- smooth local defining functions on the frontier.
theorem exercise_2_3_24_higher [FiniteDimensional ℂ X] {U : Set X}
    (dimension : 2 ≤ Module.finrank ℂ X) (nonempty : U.Nonempty)
    (flat : p077_l44 (frontier U)) : ¬ Bornology.IsBounded U := by
  intro bounded
  haveI : Nontrivial X := Module.nontrivial_of_finrank_pos (zero_lt_two.trans_le dimension)
  have proper : U ≠ univ := fun h => NormedSpace.unbounded_univ ℂ X (h ▸ bounded)
  have compact : IsCompact (frontier U) :=
    bounded.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  obtain ⟨p,hp,farthest⟩ := compact.exists_isMaxOn
    (nonempty_frontier_iff.mpr ⟨nonempty,proper⟩) continuous_norm.continuousOn
  -- The kernel of the radial functional contains a complex line.
  let radial := (innerSL ℂ p).toLinearMap
  have kernel : LinearMap.ker radial ≠ ⊥ :=
    LinearMap.ker_ne_bot_of_finrank_lt (by rw [Module.finrank_self]; exact dimension)
  obtain ⟨v,orthogonal,hv⟩ := Submodule.exists_mem_ne_zero_of_ne_bot kernel
  change inner ℂ p v = 0 at orthogonal
  apply exercise_2_3_23 flat hp hv
  filter_upwards [self_mem_nhdsWithin] with x hx
  rintro ⟨⟨z,rfl⟩,boundary⟩
  have ne : z • v ≠ 0 := fun h => hx (by simp [line,h])
  have distance : ‖p + z • v‖^2 = ‖p‖^2 + ‖z • v‖^2 := by
    simpa only [sq] using norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero p (z • v)
      (𝕜 := ℂ) (by rw [inner_smul_right,orthogonal,mul_zero])
  have bound : ‖p + z • v‖ ≤ ‖p‖ := farthest boundary
  exact (lt_add_of_pos_right (‖p‖^2) (sq_pos_of_pos (norm_pos_iff.mpr ne))).not_ge
    (distance ▸ pow_le_pow_left₀ (norm_nonneg _) bound 2)

abbrev UnboundedFlatBoundary := @exercise_2_3_24_higher

end FlatLines

end Lebl.TastyBitsOfSeveralComplexVariables.Chapter02
