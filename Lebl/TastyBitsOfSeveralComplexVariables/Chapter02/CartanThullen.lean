import Lebl.TastyBitsOfSeveralComplexVariables.Chapter02.HullExamples
import Lebl.TastyBitsOfSeveralComplexVariables.Chapter02.Oka

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter02
open Chapter01 Set Metric Filter Function Complex
open scoped Topology
variable {n : ℕ} {U K V : Set (Space n)} {f : Space n → ℂ} {x : Space n}

-- Differentiate the auxiliary scalar variable first. Both changes of
-- parameter below are holomorphic: moving the centre and moving the vector.
private lemma parameter_derivative (o : IsOpen U) (df : DifferentiableOn ℂ f U)
    (A : Space n → ℂ → Space n)
    (da : Differentiable ℂ (fun z : Space (n+1) => A (fun i => z i.succ) (z 0)))
    (s : ∀ y ∈ V, A y 0 ∈ U) (k : ℕ) :
    DifferentiableOn ℂ (fun y => iteratedDeriv k (f ∘ A y) 0) V := by
  let P (z : Space (n+1)) := A (fun i => z i.succ) (z 0)
  let B (y : Space n) : Space (n+1) := Fin.cons 0 y
  have db : Differentiable ℂ B := by
    apply differentiable_pi.mpr
    intro i; cases i using Fin.cases <;> simp [B] <;> fun_prop
  have m : MapsTo B V (P ⁻¹' U) := by
    intro y hy; simpa [P,B] using s y hy
  have op : IsOpen (P ⁻¹' U) := o.preimage da.continuous
  have h := df.comp da.differentiableOn (mapsTo_preimage P U)
  have d : definition_1_1_2 (P ⁻¹' U) ((p015_l05 0)^[k] (f ∘ P)) := by
    induction k with
    | zero => exact of_joint op h
    | succ k ih => rw [iterate_succ_apply']; exact partial_holo op ih 0
  refine ((joint op d).comp db.differentiableOn m).congr ?_
  intro y hy
  obtain ⟨r,hr,t⟩ := Metric.mem_nhds_iff.mp (op.mem_nhds (m hy))
  rw [← p013_l21 _ hr] at t
  have e := one_axis (of_joint (box_open _ _) (h.mono t))
    (show B y ∈ definition_1_1_1 (B y) ⟨fun _ => r,fun _ => hr⟩ from
      fun _ => mem_ball_self hr) 0 k
  have eq : slice (f ∘ P) (B y) 0 = f ∘ A y := by
    funext z; simp [slice,P,B,Fin.update_cons_zero]
  rw [eq,show B y 0 = 0 by simp [B]] at e
  exact e.symm

private def distToBoundary (U : Set (Space n)) (z : Space n) :=
  infDist (euclid n z) (euclid n '' frontier U)

private lemma translate_inside (o : IsOpen U) (hx : x ∈ U) {v : Space n}
    (l : ‖euclid n v‖ < distToBoundary U x) : x + v ∈ U := by
  let D := (euclid n) ⁻¹' ball (euclid n x) (distToBoundary U x)
  have c : IsConnected D := (euclid n).toHomeomorph.isConnected_preimage.mpr
    (isConnected_ball ((norm_nonneg _).trans_lt l))
  have s : D ⊆ U := by
    apply c.isPreconnected.subset_of_closure_inter_subset o
      ⟨x,mem_ball_self ((norm_nonneg _).trans_lt l),hx⟩
    rintro z ⟨hz,zd⟩
    by_contra e
    have b : z ∈ frontier U := by rwa [frontier,o.interior_eq,Set.mem_sdiff,and_iff_right hz]
    exact (mem_ball.mp zd).not_ge ((infDist_le_dist_of_mem
      (mem_image_of_mem (euclid n) b)).trans_eq (dist_comm _ _))
  apply s
  simpa [D,mem_ball,dist_eq_norm] using l

private def directionalTerm (f : Space n → ℂ) (k : ℕ) (y v : Space n) :=
  (k.factorial : ℂ)⁻¹ * iteratedDeriv k (f ∘ line y v) 0

-- A single radius R > 1 works for every displacement in W. At scalar
-- parameter one the coefficient majorant is a geometric series.
private lemma directional_extension (o : IsOpen U) (k : p090_l48 K U)
    (hx : x ∈ definition_2_6_1 U K) {r : ℝ} (hr : 0 < r)
    (b : ∀ y ∈ K, r ≤ distToBoundary U y) {s : ℝ} (hs : 0 < s) (sr : s < r) :
    ∃ V, x ∈ V ∧ patch U ((euclid n) ⁻¹' ball (euclid n x) s) V := by
  let W := (euclid n) ⁻¹' ball (euclid n x) s
  have ow : IsOpen W := isOpen_ball.preimage (euclid n).continuous
  obtain ⟨R,one,large⟩ := exists_between ((one_lt_div hs).mpr sr)
  have pos : 0 < R := zero_lt_one.trans one
  have lt : R*s < r := (lt_div_iff₀ hs).mp large
  let V := interior {z ∈ U ∩ W | MapsTo (line x (z-x)) (closedBall 0 R) U}
  have mem : x ∈ V := by
    apply mem_interior_iff_mem_nhds.mpr
    have c : Continuous (fun p : Space n × ℂ => line x (p.1-x) p.2) := by unfold line; fun_prop
    have t : ∀ᶠ z in 𝓝 x, ∀ w ∈ closedBall (0:ℂ) R, line x (z-x) w ∈ U :=
      (isCompact_closedBall _ _).eventually_forall_of_forall_eventually fun w _ =>
        c.continuousAt.preimage_mem_nhds (o.mem_nhds (by simpa [line] using hx.1))
    filter_upwards [(o.inter ow).mem_nhds (show x ∈ U ∩ W from ⟨hx.1,mem_ball_self hs⟩),t]
      with z hz ht
    exact ⟨hz,fun w hw => ht w hw⟩
  refine ⟨V,mem,isOpen_interior,⟨x,mem⟩,fun _ hz => (interior_subset hz).1,
    ⟨ow,(euclid n).toHomeomorph.isConnected_preimage.mpr (isConnected_ball hs)⟩,?_⟩
  intro f df
  let D := (euclid n) ⁻¹' closedBall (0 : EuclideanSpace ℂ (Fin n)) (R*s)
  let T (p : Space n × Space n) := p.1 + p.2
  have c : IsCompact (T '' (closure K ×ˢ D)) :=
    (k.1.prod ((euclid n).toHomeomorph.isCompact_preimage.mpr (isCompact_closedBall _ _))).image
      (by unfold T; fun_prop)
  have a : closure K ⊆ {z | r ≤ distToBoundary U z} := closure_minimal b
    (isClosed_le continuous_const ((continuous_infDist_pt _).comp (euclid n).continuous))
  have sub : T '' (closure K ×ˢ D) ⊆ U := by
    rintro _ ⟨⟨y,v⟩,⟨hy,hv⟩,rfl⟩
    apply translate_inside o (k.2 hy)
    exact (show ‖euclid n v‖ ≤ R*s by simpa [D] using hv).trans_lt (lt.trans_le (a hy))
  obtain ⟨M,bd⟩ := c.exists_bound_of_continuousOn (df.continuousOn.mono sub)
  let u (i : ℕ) (z : Space n) := directionalTerm f i x (z-x)
  have du (i) : DifferentiableOn ℂ (u i) W := by
    exact (differentiableOn_const _).mul (parameter_derivative o df
      (fun z => line x (z-x)) (by unfold line; fun_prop) (fun z _ => by simpa [line] using hx.1) i)
  have estimate (i : ℕ) (z) (hz : z ∈ W) : ‖u i z‖ ≤ M * (R⁻¹)^i := by
    let v := z-x
    have dv : ‖euclid n v‖ < s := by
      rw [show euclid n v = euclid n z - euclid n x by simp [v],← dist_eq_norm]
      exact hz
    have dc : DifferentiableOn ℂ (fun y => directionalTerm f i y v) U :=
      (differentiableOn_const _).mul (parameter_derivative o df (fun y => line y v)
        (by unfold line; fun_prop) (fun y hy => by simpa [line]) i)
    apply hx.2 _ dc
    intro y hy
    have fit : MapsTo (line y v) (closedBall 0 R) (T '' (closure K ×ˢ D)) := by
      intro t ht
      refine ⟨(y,t • v),⟨subset_closure hy,?_⟩,rfl⟩
      change euclid n (t • v) ∈ closedBall 0 (R*s)
      rw [mem_closedBall,dist_zero_right,map_smul,norm_smul]
      exact mul_le_mul (by simpa using ht) dv.le (norm_nonneg _) pos.le
    have e := df.comp (line_diff y v).differentiableOn (fit.mono_right sub)
    have cf := DiffContOnCl.mk_ball (e.mono ball_subset_closedBall) e.continuousOn
    have l := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le i pos cf
      (fun w hw => bd _ (fit (sphere_subset_closedBall hw)))
    rw [directionalTerm,norm_mul,norm_inv,Complex.norm_natCast,inv_pow,
      inv_mul_le_iff₀ (by positivity : 0 < (i.factorial : ℝ))]
    simpa only [div_eq_mul_inv,mul_assoc] using l
  have conv : TendstoUniformlyOn (fun N z => ∑ i ∈ Finset.range N, u i z)
      (fun z => ∑' i, u i z) atTop W :=
    tendstoUniformlyOn_tsum_nat
      ((summable_geometric_of_lt_one (by positivity : 0 ≤ R⁻¹) (inv_lt_one_of_one_lt₀ one)).mul_left M)
      estimate
  refine ⟨_,joint ow (holo_limit ow conv.tendstoLocallyUniformlyOn fun N =>
    of_joint ow (DifferentiableOn.fun_sum fun i _ => du i)),?_⟩
  intro z hz
  have m : MapsTo (line x (z-x)) (closedBall 0 R) U := (interior_subset hz).2
  have d := df.comp (line_diff x (z-x)).differentiableOn (m.mono_left ball_subset_closedBall)
  simpa [u,directionalTerm,Function.comp_apply,line,add_comm] using
    Complex.taylorSeries_eq_on_ball' (show (1:ℂ) ∈ ball 0 R by simpa using one) d

theorem theorem_2_6_3_i_ii (h : definition_2_1_1 U) (proper : U ≠ univ) : p100_l07 U := by
  intro K k r
  refine ⟨fun b x hx => ?_,fun d y hy => d y ⟨k.subset hy,fun _ _ _ l => l y hy⟩⟩
  by_contra! bad
  obtain ⟨y,hy,_⟩ := exists_mem_frontier_infDist_compl_eq_dist hx.1 proper
  have ne : (euclid n '' frontier U).Nonempty := ⟨_,mem_image_of_mem _ hy⟩
  obtain ⟨_,⟨z,hz,rfl⟩,l⟩ := (infDist_lt_iff ne).mp bad
  obtain ⟨s,ds,sr⟩ := exists_between l
  have ps := dist_nonneg.trans_lt ds
  obtain ⟨V,_,p⟩ := directional_extension h.1.1 k hx (ps.trans sr) b ps sr
  exact hz.2 (by rw [h.1.1.interior_eq]; exact h.2 _ V p (mem_ball'.mpr ds))
abbrev HullCannotApproachBoundary := @theorem_2_6_3_i_ii

theorem theorem_2_6_3 (d : Chapter00.p006_l08 U) (proper : U ≠ univ) :
    (definition_2_1_1 U ↔ p100_l07 U) ∧ (p100_l07 U ↔ p098_l96 U) := by
  have a := fun h : definition_2_1_1 U => theorem_2_6_3_i_ii h proper
  have b := theorem_2_6_3_ii_iii d proper
  exact ⟨⟨a,fun h => theorem_2_6_3_iii_i (b h)⟩,
    ⟨b,fun h => a (theorem_2_6_3_iii_i h)⟩⟩
abbrev CartanThullen := @theorem_2_6_3

theorem exercise_2_1_6_b (n : ℕ) :
    ∃ f : Space n → ℂ, DifferentiableOn ℂ f (UnitBall n) ∧
      ∀ W, Chapter00.p006_l08 W → ∀ z ∈ UnitBall n ∩ W, ∀ F, DifferentiableOn ℂ F W →
        F =ᶠ[𝓝 z] f → W ⊆ UnitBall n := by
  apply exercise_2_6_15
  apply exercise_2_6_5 (p039_l08 n).1.1
  rw [unit_eq]
  exact (convex_ball _ _).linear_preimage ((euclid n).toLinearEquiv.toLinearMap.restrictScalars ℝ)
abbrev EveryBallGermBlocked := exercise_2_1_6_b

theorem p101_l90 (h : p032_l27 U V) : definition_2_1_1 U ↔ definition_2_1_1 V := by
  have eq (D : Set (Space n)) (d : Chapter00.p006_l08 D) :
      definition_2_1_1 D ↔ p098_l96 D := by
    by_cases e : D = univ
    · subst D; exact iff_of_true (p100_l03 n).2 (p100_l03 n).1
    · exact (theorem_2_6_3 d e).1.trans (theorem_2_6_3 d e).2
  exact (eq U h.1).trans ((exercise_2_6_8 h).trans (eq V h.2.1).symm)
abbrev BiholomorphicDomainOfHolomorphy := @p101_l90

private lemma disc_hull {g : ℂ → Space n} (d : p034_l04 g)
    (m : MapsTo g (closure Chapter00.UnitDisc) U) {z : ℂ}
    (hz : z ∈ closure Chapter00.UnitDisc) :
    g z ∈ definition_2_6_1 U (g '' frontier Chapter00.UnitDisc) := by
  refine ⟨m hz,fun f df M b => ?_⟩
  have c : DiffContOnCl ℂ (f ∘ g) Chapter00.UnitDisc :=
    ⟨df.comp d.1.1 (m.mono_left subset_closure),df.continuousOn.comp d.2 m⟩
  exact Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball c
    (fun t ht => b _ (mem_image_of_mem _ ht)) hz

-- Compactness is needed only on the limiting rim. At an approximating
-- centre the maximum principle puts the whole analytic disc in its rim hull.
theorem theorem_2_1_7 {g : ℂ → Space n} {G : ℕ → ℂ → Space n}
    (o : IsOpen U) (d : p034_l04 g) (discs : ∀ i, p034_l04 (G i))
    (inside : ∀ i, MapsTo (G i) (closure Chapter00.UnitDisc) U)
    (rim : MapsTo g (frontier Chapter00.UnitDisc) U)
    (lim : TendstoUniformlyOn G g atTop (closure Chapter00.UnitDisc)) :
    ∃ s > 0, ∀ p ∈ g '' closure Chapter00.UnitDisc, ∃ V, patch U (ball p s) V := by
  by_cases full : U = univ
  · subst U
    exact ⟨1,one_pos,fun p _ => ⟨ball p 1,isOpen_ball,⟨p,mem_ball_self one_pos⟩,
      subset_inter (subset_univ _) Subset.rfl,⟨isOpen_ball,isConnected_ball one_pos⟩,
      fun f df => ⟨f,df.mono (subset_univ _),fun _ _ => rfl⟩⟩⟩
  let R := frontier Chapter00.UnitDisc
  have one : (1:ℂ) ∈ R := by simp [R,Chapter00.p009_l21.2]
  have c : IsCompact R := isBounded_ball.isCompact_closure.of_isClosed_subset
    isClosed_frontier frontier_subset_closure
  have k := c.image_of_continuousOn (d.2.mono frontier_subset_closure)
  obtain ⟨q,hq,_⟩ := exists_mem_frontier_infDist_compl_eq_dist (rim one) full
  have ne : (euclid n '' frontier U).Nonempty := ⟨_,mem_image_of_mem _ hq⟩
  have closed := (euclid n).toHomeomorph.isClosedMap _ (isClosed_frontier (s := U))
  have cd : Continuous (distToBoundary U) :=
    (continuous_infDist_pt _).comp (euclid n).continuous
  obtain ⟨w,hw,m⟩ := k.exists_isMinOn ⟨_,mem_image_of_mem _ one⟩ cd.continuousOn
  let r := distToBoundary U w / 2
  have pos : 0 < distToBoundary U w := by
    apply (closed.notMem_iff_infDist_pos ne).mp
    rintro ⟨a,ha,e⟩
    have eq := (euclid n).injective e
    subst a
    exact ha.2 (by rw [o.interior_eq]; exact image_subset_iff.mpr rim hw)
  have hr : 0 < r := half_pos pos
  obtain ⟨δ,hδ,sub⟩ := k.exists_cthickening_subset_open (isOpen_lt continuous_const cd)
    (show g '' R ⊆ {x | r < distToBoundary U x} from
      fun _ hx => (half_lt_self pos).trans_le (m hx))
  obtain ⟨b,hb,small⟩ := Metric.mem_nhds_iff.mp
    ((euclid n).continuous.continuousAt.preimage_mem_nhds
      (isOpen_ball.mem_nhds (show euclid n 0 ∈ ball 0 (r/2) by simpa using half_pos hr)))
  let s := min δ (b/2)
  have hs : 0 < s := lt_min hδ (half_pos hb)
  obtain ⟨i,hi⟩ := (Metric.tendstoUniformlyOn_iff.mp lim s hs).exists
  have ci := c.image_of_continuousOn ((discs i).2.mono frontier_subset_closure)
  have ki : p090_l48 (G i '' R) U := by
    rw [p090_l48,ci.isClosed.closure_eq]
    exact ⟨ci,image_subset_iff.mpr ((inside i).mono_left frontier_subset_closure)⟩
  have bound : ∀ y ∈ G i '' R, r ≤ distToBoundary U y := by
    rintro _ ⟨t,ht,rfl⟩
    exact (show r < distToBoundary U (G i t) from sub
      (closedBall_subset_cthickening (mem_image_of_mem _ ht) δ
        (mem_closedBall'.mpr ((hi _ (frontier_subset_closure ht)).le.trans (min_le_left _ _))))).le
  refine ⟨s,hs,?_⟩
  rintro _ ⟨z,hz,rfl⟩
  obtain ⟨V,mem,ov,_,sv,_,ext⟩ := directional_extension o ki
    (disc_hull (discs i) (inside i) hz) hr bound (half_pos hr) (half_lt_self hr)
  have fit : ball (g z) s ⊆ euclid n ⁻¹' ball (euclid n (G i z)) (r/2) := by
    intro y hy
    have l := dist_triangle y (g z) (G i z)
    have a := (mem_ball.mp hy).trans_le (min_le_right δ (b/2))
    have t := (hi z hz).trans_le (min_le_right δ (b/2))
    have u := small (show y - G i z ∈ ball 0 b from mem_ball_zero_iff.mpr
      (by rw [← dist_eq_norm]; linarith))
    simpa only [mem_preimage,mem_ball,map_sub,dist_zero_right,dist_eq_norm,sub_zero] using u
  refine ⟨V ∩ ball (g z) s,ov.inter isOpen_ball,⟨G i z,mem,mem_ball'.mpr (hi z hz)⟩,
    fun y hy => ⟨(sv hy.1).1,hy.2⟩,⟨isOpen_ball,isConnected_ball hs⟩,fun f df => ?_⟩
  obtain ⟨F,dF,e⟩ := ext f df
  exact ⟨F,dF.mono fit,e.mono inter_subset_left⟩
abbrev UniformDiscContinuation := @theorem_2_1_7

theorem p052_l36 {g : ℂ → Space n} {G : ℕ → ℂ → Space n}
    (o : IsOpen U) (d : p034_l04 g) (discs : ∀ i, p034_l04 (G i))
    (inside : ∀ i, MapsTo (G i) (closure Chapter00.UnitDisc) U)
    (rim : MapsTo g (frontier Chapter00.UnitDisc) U)
    (lim : TendstoUniformlyOn G g atTop (closure Chapter00.UnitDisc))
    (esc : ¬ MapsTo g (closure Chapter00.UnitDisc) U) : ¬ definition_2_1_1 U := by
  intro h
  obtain ⟨s,hs,patches⟩ := theorem_2_1_7 o d discs inside rim lim
  apply esc
  intro z hz
  obtain ⟨V,p⟩ := patches _ (mem_image_of_mem _ hz)
  exact h.2 _ V p (mem_ball_self hs)
abbrev EscapingLimitDisc := @p052_l36

theorem exercise_2_6_16 {W : Set (Space 2)} (h : definition_2_1_1 W)
    (sub : {z : Space 2 | z 0 ≠ 0} ⊆ W) :
    W = {z | z 0 ≠ 0} ∨ W = univ := by
  by_cases full : W = univ
  · exact .inr full
  left
  refine Subset.antisymm (fun x hx => ?_) sub
  change x 0 ≠ 0
  intro zero
  obtain ⟨q,hq,_⟩ := exists_mem_frontier_infDist_compl_eq_dist hx full
  have ne : (euclid 2 '' frontier W).Nonempty := ⟨_,mem_image_of_mem _ hq⟩
  let R := dist (euclid 2 x) (euclid 2 q) + 1
  have hr : 0 < R := by unfold R; positivity
  let L (t : ℂ) : Space 2 := ![t,x 1]
  have dl : Differentiable ℂ L := by
    apply differentiable_pi.mpr; intro i; fin_cases i <;> simp [L] <;> fun_prop
  have e : L 0 = x := by funext i; fin_cases i <;> simp [L,zero]
  have rangeW (t) : L t ∈ W := by
    by_cases b : t = 0
    · rwa [b,e]
    · exact sub b
  let K := L '' sphere 0 R
  have c : IsCompact K := (isCompact_sphere _ _).image dl.continuous
  have k : p090_l48 K W := by
    rw [p090_l48,c.isClosed.closure_eq]
    exact ⟨c,image_subset_iff.mpr fun _ _ => rangeW _⟩
  have hit : x ∈ definition_2_6_1 W K := by
    refine ⟨hx,fun f df M b => ?_⟩
    have d := df.comp dl.differentiableOn
      (show MapsTo L (closure (ball 0 R)) W from fun _ _ => rangeW _)
    rw [← e]
    exact Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
      ⟨d.mono subset_closure,d.continuousOn⟩
      (fun z hz => b _ (mem_image_of_mem L (by rwa [frontier_ball _ hr.ne'] at hz)))
      (subset_closure (mem_ball_self hr))
  have bound : ∀ y ∈ K, R ≤ distToBoundary W y := by
    rintro _ ⟨t,ht,rfl⟩
    apply le_of_not_gt
    intro lt
    obtain ⟨_,⟨w,hw,rfl⟩,bad⟩ := (infDist_lt_iff ne).mp lt
    have a : w 0 = 0 := by
      by_contra b
      exact hw.2 (by rw [h.1.1.interior_eq]; exact sub b)
    rw [dist_eq_norm,← map_sub] at bad
    have l := (PiLp.norm_apply_le (euclid 2 (L t - w)) 0).trans_lt bad
    change ‖t - w 0‖ < R at l
    rw [a,sub_zero,← dist_zero_right] at l
    exact l.ne (mem_sphere.mp ht)
  have bad := ((theorem_2_6_3_i_ii h full K k R).mp bound _ hit).trans
    (infDist_le_dist_of_mem (mem_image_of_mem _ hq))
  exact (lt_add_one _).not_ge bad
abbrev CoordinateHyperplaneDichotomy := @exercise_2_6_16

end Lebl.TastyBitsOfSeveralComplexVariables.Chapter02
