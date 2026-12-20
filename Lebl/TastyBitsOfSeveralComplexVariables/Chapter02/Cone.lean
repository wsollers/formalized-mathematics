import Lebl.TastyBitsOfSeveralComplexVariables.Chapter02.Hulls

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter02
open Complex Metric Set

private def cone := {x : ℂ × ℂ | ‖x.2‖ < ‖x.1‖}

private lemma cone_domain : Chapter00.p006_l08 cone := by
  let D := ({0}ᶜ : Set ℂ)
  have d : IsConnected D := by
    rw [show D = range Complex.exp from Complex.range_exp.symm]
    exact isConnected_range Complex.continuous_exp
  let F (p : ℂ × ℂ) := (p.1,p.1 * p.2)
  have e : F '' (D ×ˢ ball 0 1) = cone := by
    ext x
    constructor
    · rintro ⟨⟨a,b⟩,⟨ha,hb⟩,rfl⟩
      change ‖a * b‖ < ‖a‖
      rw [norm_mul]
      exact mul_lt_of_lt_one_right (norm_pos_iff.mpr ha) (by simpa using hb)
    · intro hx
      have p := (norm_nonneg _).trans_lt (show ‖x.2‖ < ‖x.1‖ from hx)
      have n := norm_pos_iff.mp p
      exact ⟨(x.1,x.2/x.1),⟨n,by
        rw [mem_ball,dist_zero_right,norm_div,div_lt_one p]; exact hx⟩,
        Prod.ext rfl (mul_div_cancel₀ _ n)⟩
  refine ⟨isOpen_lt continuous_snd.norm continuous_fst.norm,?_⟩
  rw [← e]
  exact (d.prod (isConnected_ball one_pos)).image F (by unfold F; fun_prop)

theorem exercise_2_5_13_a : p092_l09 {x : ℂ × ℂ | ‖x.2‖ < ‖x.1‖} := by
  let q (x : ℂ × ℂ) := x.2 / x.1
  have pos (x) (hx : x ∈ cone) : 0 < ‖x.1‖ := (norm_nonneg _).trans_lt hx
  have ne (x) (hx : x ∈ cone) := norm_pos_iff.mp (pos x hx)
  have small (x) (hx : x ∈ cone) : ‖q x‖ < 1 := by
    unfold q; rw [norm_div,div_lt_one (pos x hx)]; exact hx
  have dq : DifferentiableOn ℂ q cone := by
    unfold q; simp only [div_eq_mul_inv]; exact differentiableOn_snd.mul (differentiableOn_fst.inv ne)
  let u (x : ℂ × ℂ) := (1 - ‖q x‖)⁻¹
  have cu : ContinuousOn u cone := (continuousOn_const.sub dq.continuousOn.norm).inv₀
    (fun x hx => (sub_pos.mpr (small x hx)).ne')
  have hu : p084_l03 cone (fun x => u x) := by
    apply support_psh cone_domain.1 cu
    intro p hp
    obtain ⟨a,ha,he⟩ := Complex.exists_norm_eq_mul_self (q p)
    have b (x) (hx : x ∈ cone) : 1 - a * q x ≠ 0 := by
      intro e
      have t := congrArg norm (sub_eq_zero.mp e)
      rw [norm_one,norm_mul,ha,one_mul] at t
      exact (small x hx).ne t.symm
    refine ⟨fun x => (1 - a * q x)⁻¹,
      ((differentiableOn_const _).sub ((differentiableOn_const _).mul dq)).inv b,?_,?_⟩
    · dsimp only; rw [← he,← Complex.ofReal_one,← Complex.ofReal_sub,← Complex.ofReal_inv,Complex.ofReal_re]
    · intro x hx
      apply (Complex.re_le_norm _).trans
      rw [norm_inv]
      apply inv_anti₀ (sub_pos.mpr (small x hx))
      simpa only [norm_one,norm_mul,ha,one_mul] using norm_sub_norm_le (1:ℂ) (a*q x)
  have modulus (f : ℂ × ℂ → ℂ) (h : DifferentiableOn ℂ f cone) :
      p084_l03 cone (fun x => ↑‖f x‖) := by
    simpa using exercise_2_4_23_b cone_domain.1 h (η := 1) one_pos
  have df : DifferentiableOn ℂ Prod.fst cone := by fun_prop
  let v (x : ℂ × ℂ) := max ‖x.1‖ (max ‖x.1⁻¹‖ (u x))
  have cv : ContinuousOn v cone := df.continuousOn.norm.sup
    ((df.inv ne).continuousOn.norm.sup cu)
  refine ⟨cone_domain,v,cv,psh_max (modulus _ df) (psh_max (modulus _ (df.inv ne)) hu),
    fun r => ?_⟩
  let S := {x ∈ cone | v x < r}
  have bd (x) (hx : x ∈ S) : ‖x.1‖ < r ∧ 1 ≤ r * (‖x.1‖ - ‖x.2‖) * r := by
    obtain ⟨l,t⟩ := max_lt_iff.mp hx.2
    obtain ⟨a,b⟩ := max_lt_iff.mp t
    rw [norm_inv,← one_div,div_lt_iff₀ (pos x hx.1)] at a
    unfold u at b; rw [← one_div,div_lt_iff₀ (sub_pos.mpr (small x hx.1))] at b
    have j := mul_lt_mul_of_pos_right b (pos x hx.1)
    rw [mul_assoc,sub_mul,one_mul] at j
    unfold q at j
    rw [norm_div,div_mul_cancel₀ _ (pos x hx.1).ne'] at j
    have hr := (pos x hx.1).trans l
    exact ⟨l,a.le.trans (by rw [mul_comm r ‖x.1‖]; exact mul_le_mul_of_nonneg_right j.le hr.le)⟩
  have ss : S ⊆ closedBall 0 r := fun x hx => by
    rw [mem_closedBall,dist_zero_right,Prod.norm_def]
    exact max_le (bd x hx).1.le ((show ‖x.2‖ < ‖x.1‖ from hx.1).trans (bd x hx).1).le
  refine ⟨(isBounded_closedBall.subset ss).isCompact_closure,fun x hx => ?_⟩
  have k : IsClosed {x : ℂ × ℂ | 1 ≤ r * (‖x.1‖ - ‖x.2‖) * r} :=
    isClosed_le continuous_const (by fun_prop)
  have h : 1 ≤ r * (‖x.1‖ - ‖x.2‖) * r := closure_minimal
    (fun y hy => (bd y hy).2) k hx
  change ‖x.2‖ < ‖x.1‖
  by_contra! le
  nlinarith [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg r) (sub_nonpos.mpr le)]
abbrev RatioConeExhaustion := exercise_2_5_13_a

theorem exercise_2_5_13_c {F : ℂ → ℂ × ℂ} (h : DiffContOnCl ℂ F (ball 0 1))
    (small : ∀ z ∈ closedBall (0:ℂ) 1, ‖(F z).1 - z‖ < 1/2) :
    ¬ MapsTo F (closedBall 0 1) {x | ‖x.2‖ < ‖x.1‖} := by
  intro s
  have ne (z) (hz : z ∈ closedBall (0:ℂ) 1) : 0 < ‖(F z).1‖ := (norm_nonneg _).trans_lt (s hz)
  let g (z) := (F z).1⁻¹
  have d : DiffContOnCl ℂ g (ball 0 1) := by
    refine ⟨h.differentiableOn.fst.inv (fun z hz => norm_pos_iff.mp (ne z (ball_subset_closedBall hz))),
      h.continuousOn.fst.inv₀ ?_⟩
    rw [closure_ball _ one_ne_zero]
    exact fun z hz => norm_pos_iff.mp (ne z hz)
  obtain ⟨w,hw,m,_⟩ := Chapter00.p009_l56 ⟨isOpen_ball,isConnected_ball one_pos⟩ isBounded_ball d
  have l : ‖g 0‖ ≤ ‖g w‖ := m (subset_closure (mem_ball_self one_pos))
  rw [frontier_ball _ one_ne_zero] at hw
  have t := sphere_subset_closedBall hw
  have a := mem_closedBall_self (x := (0:ℂ)) zero_le_one
  simp only [g,norm_inv] at l
  rw [inv_le_inv₀ (ne _ a) (ne _ t)] at l
  have r := small _ a
  rw [sub_zero] at r
  have u := norm_sub_norm_le w (F w).1
  rw [norm_sub_rev,show ‖w‖ = 1 by simpa using mem_sphere.mp hw] at u
  linarith [small w t]
abbrev AxisDiscCannotMoveInside := @exercise_2_5_13_c

end Lebl.TastyBitsOfSeveralComplexVariables.Chapter02
