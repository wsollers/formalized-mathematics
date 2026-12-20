import Lebl.GuideToCultivatingComplexAnalysis.Chapter07.Envelopes

noncomputable section
namespace Lebl.GuideToCultivatingComplexAnalysis.Chapter07
open Set Metric Filter Complex InnerProductSpace Chapter02
open scoped Topology
variable {U : Set ℂ} {f : ℂ → ℂ} {u : ℂ → ℝ} {p : ℂ} {r : ℝ}

def logValue (f : ℂ → ℂ) (z : ℂ) : Value :=
  if f z = 0 then ⊥ else ↑(Real.log ‖f z‖)

lemma logUSC (k : ContinuousOn f U) : UpperSemicontinuousOn (logValue f) U := by
  intro z hz a l
  cases a using WithBot.recBotCoe with
  | bot => exact False.elim (not_lt_bot l)
  | coe a =>
    have e (w : ℂ) : logValue f w < ↑a ↔ ‖f w‖ < Real.exp a := by
      by_cases n : f w = 0
      · simp [logValue,n,Real.exp_pos]
      simp [logValue,n,Real.log_lt_iff_lt_exp (norm_pos_iff.mpr n)]
    exact ((k.norm z hz).eventually (gt_mem_nhds ((e z).mp l))).mono fun w h => (e w).mpr h

lemma logPlus (o : IsOpen U) (k : ContinuousOn f U)
    (d : Holomorphic f (U ∩ {z | f z ≠ 0})) (c : ContinuousOn u U)
    (h : Harmonic u (U ∩ {z | f z ≠ 0})) : Subharmonic (shift (logValue f) u) U := by
  have O : IsOpen (U ∩ {z | f z ≠ 0}) := k.isOpen_inter_preimage o isOpen_compl_singleton
  apply subAtFinite o (uscShift (logUSC k) c)
  intro z hz n
  have y : z ∈ U ∩ {z | f z ≠ 0} :=
    ⟨hz,fun m => n (by simp [shift,logValue,m])⟩
  have b := proposition_7_1_7 O d (fun _ hw => hw.2)
  refine ⟨_,(b.add h) _ y,?_⟩
  filter_upwards [O.eventually_mem y] with w hw
  simp only [shift,logValue,if_neg (show f w ≠ 0 from hw.2),Pi.add_apply,WithBot.coe_add]

theorem p193_l32 (o : IsOpen U) (k : ContinuousOn f U)
    (d : Holomorphic f (U ∩ {z | f z ≠ 0})) : Subharmonic (logValue f) U := by
  have l := logPlus o k d continuousOn_const (hc 0)
  rw [show shift (logValue f) (fun _ => 0) = logValue f by funext x; simp [shift]] at l
  exact l
abbrev ExtendedLogSubharmonic := @p193_l32

theorem equation_7_3 (a : 0 < r) (k : ContinuousOn f (closedBall p r))
    (d : Holomorphic f (ball p r ∩ {z | f z ≠ 0}))
    (c : ContinuousOn u (closedBall p r)) (h : Harmonic u (ball p r ∩ {z | f z ≠ 0}))
    (e : EqOn u 0 (sphere p r)) {B : ℝ} (b : ∀ z ∈ sphere p r, ‖f z‖ ≤ Real.exp B)
    (A : ℝ) (z) (m : z ∈ closedBall p r) (n : f z ≠ 0) :
    Real.log ‖f z‖ + A*u z ≤ B := by
  have g := logPlus isOpen_ball (k.mono ball_subset_closedBall) d
    ((c.const_smul A).mono ball_subset_closedBall) h.const_smul
  have t := exercise_7_4_7 isOpen_ball isBounded_ball
    ((uscShift (logUSC k) (c.const_smul A)).mono closure_ball_subset_closedBall)
    g continuousOn_const (hc B) (fun w hw => by
      rw [frontier_ball _ a.ne'] at hw
      by_cases l : f w = 0
      · simp [shift,logValue,l]
      simpa [shift,logValue,l,e hw] using
        (Real.log_le_iff_le_exp (norm_pos_iff.mpr l)).mpr (b _ hw))
    z (by rw [closure_ball _ a.ne']; exact m)
  simpa only [shift,logValue,if_neg n,Pi.smul_apply,smul_eq_mul,← WithBot.coe_add,
    WithBot.coe_le_coe] using t
abbrev LogBarrierEstimate := @equation_7_3

lemma harmonicAcross (a : 0 < r) (k : ContinuousOn f (closedBall p r))
    (d : Holomorphic f (ball p r ∩ {z | f z ≠ 0}))
    (c : ContinuousOn u (closedBall p r)) (h : Harmonic u (ball p r ∩ {z | f z ≠ 0}))
    (t : ∀ z, f z = 0 → u z = 0) : Harmonic u (ball p r) := by
  obtain ⟨g,C,T⟩ := corollary_7_2_4 a (c.mono sphere_subset_closedBall)
  let v := extension p r u - u
  have K : ContinuousOn v (closedBall p r) := C.sub c
  have E : EqOn v 0 (sphere p r) := fun _ hw => sub_eq_zero.mpr (T hw)
  obtain ⟨M,b⟩ := (isCompact_closedBall p r).exists_bound_of_continuousOn k
  let B := Real.log (|M|+1)
  have l (z) (hz : z ∈ sphere p r) : ‖f z‖ ≤ Real.exp B := by
    rw [show Real.exp B = |M|+1 from Real.exp_log (by positivity)]
    linarith [b z (sphere_subset_closedBall hz),le_abs_self M]
  have J (z) (hz : z ∈ closedBall p r) (n : f z ≠ 0) : v z = 0 := by
    by_contra q
    have w := equation_7_3 a k d K ((g.mono inter_subset_left).sub h) E l
      ((B-Real.log ‖f z‖+1)/v z) z hz n
    rw [div_mul_cancel₀ _ q] at w
    linarith
  let W := ball p r ∩ {z | v z ≠ 0}
  have O : IsOpen W :=
    (K.mono ball_subset_closedBall).isOpen_inter_preimage isOpen_ball isOpen_compl_singleton
  have S : closure W ⊆ closedBall p r :=
    (closure_mono inter_subset_left).trans closure_ball_subset_closedBall
  have H : Harmonic v W := by
    refine harmCongr O (g.mono inter_subset_left) ?_
    intro z hz
    have n : f z = 0 := by_contra fun n => hz.2 (J z (S (subset_closure hz)) n)
    simp [v,t _ n]
  have F : EqOn v 0 (frontier W) := by
    intro z hz
    rcases (mem_closedBall.mp (S hz.1)).eq_or_lt with j | j
    · exact E (mem_sphere.mpr j)
    exact by_contra fun n => hz.2 (O.interior_eq.symm ▸ (show z ∈ W from ⟨mem_ball.mpr j,n⟩))
  have Z := proposition_7_2_1 O (isBounded_ball.subset inter_subset_left)
    (K.mono S) H continuousOn_const (hc 0) F
  refine harmCongr isOpen_ball g fun z hz => sub_eq_zero.mp ?_
  exact by_contra fun n => n (Z (subset_closure (show z ∈ W from ⟨hz,n⟩)))

theorem theorem_7_4_8 (o : IsOpen U) (k : ContinuousOn f U)
    (d : Holomorphic f (U ∩ {z | f z ≠ 0})) : Holomorphic f U := by
  intro p hp
  obtain ⟨r,a,s⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (o.mem_nhds hp)
  let D := ball p r
  let W := D ∩ {z | f z ≠ 0}
  have O : IsOpen W := (k.mono (ball_subset_closedBall.trans s)).isOpen_inter_preimage
    isOpen_ball isOpen_compl_singleton
  have j : Holomorphic f W := fun z hz => d _ ⟨s (ball_subset_closedBall hz.1),hz.2⟩
  have y := mem_ball_self (x := p) a
  rcases W.eq_empty_or_nonempty with n | ⟨x,hx⟩
  · apply (differentiableAt_const (0:ℂ)).congr_of_eventuallyEq
    filter_upwards [ball_mem_nhds p a] with w hw
    exact by_contra fun h => (show w ∉ W by rw [n]; simp) ⟨hw,h⟩
  obtain ⟨R,I⟩ := p166_l60 O j
  have A := harmonicAcross a (k.mono s) j (Complex.continuous_re.comp_continuousOn (k.mono s)) R (by simp +contextual)
  have B := harmonicAcross a (k.mono s) j (Complex.continuous_im.comp_continuousOn (k.mono s)) I (by simp +contextual)
  obtain ⟨G,g,e⟩ := A.exists_analyticOnNhd_ball_re_eq
  obtain ⟨t,b,T⟩ := Metric.isOpen_iff.mp O _ hx
  have l : Holomorphic (fun z => Complex.I*(G z-f z)) (ball x t) :=
    fun z hz => ((g _ (T hz).1).differentiableAt.sub (j _ (T hz))).const_mul _
  obtain ⟨c,L⟩ := exercise_2_1_5 isOpen_ball (convex_ball x t).isPreconnected l
    (fun z hz => by simp [e (T hz).1])
  let F := fun z => G z + c*Complex.I
  have J : Holomorphic F D := fun z hz => (g z hz).differentiableAt.add_const _
  have E : EqOn F f (ball x t) := by
    intro z hz
    unfold F
    rw [← L z hz]
    linear_combination (G z-f z) * Complex.I_sq
  have Z := theorem_7_1_10 (convex_ball p r).isPreconnected ((p166_l60 isOpen_ball J).2.sub B)
    isOpen_ball (T.trans inter_subset_left) ⟨_,mem_ball_self b⟩
    (fun z hz => by simp [E hz])
  apply (J p y).congr_of_eventuallyEq
  filter_upwards [ball_mem_nhds p a] with z hz
  exact Complex.ext (by simp [F,e hz]) (sub_eq_zero.mp (Z hz)).symm
abbrev RadoExtension := @theorem_7_4_8

theorem exercise_7_4_14 (o : IsOpen U) (c : IsPreconnected U) (hp : p ∈ frontier U)
    (n : AccPt p (𝓟 (frontier U))) (k : ContinuousOn f (closure U))
    (d : Holomorphic f U) (a : 0 < r) (b : EqOn f 0 (ball p r ∩ frontier U)) :
    EqOn f 0 (closure U) := by
  classical
  let F : ℂ → ℂ := fun z => if z ∈ U then f z else 0
  have K : ContinuousOn F (ball p r) := by
    apply ContinuousOn.if
    · exact fun _ hz => b hz
    · exact k.mono inter_subset_right
    · exact continuousOn_const
  have E : EqOn F f U := fun _ hz => if_pos hz
  have D := theorem_7_4_8 isOpen_ball K (fun z hz => by
    have u : z ∈ U := by
      by_contra m
      exact hz.2 (if_neg m)
    exact (d z u).congr_of_eventuallyEq (E.eventuallyEq_of_mem (o.mem_nhds u)))
  have H := ((p027_l15 isOpen_ball).mp D).analyticOnNhd isOpen_ball
  have l := H.eqOn_zero_of_preconnected_of_frequently_eq_zero (convex_ball p r).isPreconnected
    (mem_ball_self a) ((accPt_iff_frequently_nhdsNE.mp n).mono fun _ hz =>
      if_neg (fun h => hz.2 (mem_interior_iff_mem_nhds.mpr (o.mem_nhds h))))
  obtain ⟨z,hz,j⟩ := mem_closure_iff_nhds.mp hp.1 _ (ball_mem_nhds p a)
  have L := (((p027_l15 o).mp d).analyticOnNhd o).eqOn_zero_of_preconnected_of_eventuallyEq_zero
    c j ((E.symm.eventuallyEq_of_mem (o.mem_nhds j)).trans
      (l.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz)))
  exact L.of_subset_closure k continuousOn_const subset_closure Subset.rfl
abbrev BoundaryArcRigidity := @exercise_7_4_14

end Lebl.GuideToCultivatingComplexAnalysis.Chapter07
