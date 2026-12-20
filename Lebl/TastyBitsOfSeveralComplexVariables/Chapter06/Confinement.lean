import Lebl.TastyBitsOfSeveralComplexVariables.Chapter06.Parameters

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter06
open Set Metric Filter Chapter01 Polynomial
open scoped Topology
variable {n k : ℕ} {U : Set (Space n)} {P : Space n → ℂ[X]}

lemma weier_eval (h : definition_6_2_2 U k P) {x} (a : x ∈ U) (w : ℂ) :
    (P x).eval w = (∑ i ∈ Finset.range k, (P x).coeff i * w^i) + w^k := by
  obtain ⟨m,e⟩ := h.2.2.1 _ a
  rw [eval_eq_sum_range,e,Finset.sum_range_succ,
    show (P x).coeff k = 1 by rw [← e,coeff_natDegree,m.leadingCoeff],one_mul]

lemma weier_diff (h : definition_6_2_2 U k P) (D : Set ℂ) :
    DifferentiableOn ℂ (fun z : Space n × ℂ => (P z.1).eval z.2) (U ×ˢ D) := by
  refine DifferentiableOn.congr ((DifferentiableOn.fun_sum (u := Finset.range k)
    (A := fun i (z : Space n × ℂ) => (P z.1).coeff i * z.2^i) ?_).add
      (differentiableOn_snd.pow k)) (fun z hz => weier_eval h hz.1 _)
  exact fun i hi => ((h.2.2.2.2 _ (Finset.mem_range.mp hi)).comp
    differentiableOn_fst (fun _ a => a.1)).mul (differentiableOn_snd.pow i)

lemma local_bound (h : definition_6_2_2 U k P) {x} (a : x ∈ U) :
    ∃ R : ℝ, 0 < R ∧ ∀ᶠ y in 𝓝 x, y ∈ U ∧ ∀ w : ℂ, (P y).eval w = 0 → ‖w‖ < R := by
  let C (y : Space n) := ∑ i ∈ Finset.range k, ‖(P y).coeff i‖
  have c : ContinuousAt C x := tendsto_finsetSum (Finset.range k) (f := fun i y => ‖(P y).coeff i‖) fun i hi =>
    ((h.2.2.2.2 i (Finset.mem_range.mp hi)).continuousOn.continuousAt (h.1.mem_nhds a)).norm
  have b : 0 ≤ C x := Finset.sum_nonneg fun _ _ => norm_nonneg _
  refine ⟨C x + 1,by linarith,?_⟩
  filter_upwards [h.1.mem_nhds a,c.eventually (gt_mem_nhds
    (show C x < C x + 1 by linarith))] with y m l
  refine ⟨m,fun w e => ?_⟩
  by_contra! t
  have q : 1 ≤ ‖w‖ := by linarith
  rw [weier_eval h m] at e
  have bad : ‖w‖ ^ k * ‖w‖ ≤ C y * ‖w‖ ^ k := by
    calc
      _ = ‖∑ i ∈ Finset.range k, (P y).coeff i * w ^ i‖ * ‖w‖ := by
        rw [eq_neg_iff_add_eq_zero.mpr e,norm_neg,norm_pow]
      _ ≤ (∑ i ∈ Finset.range k, ‖(P y).coeff i * w ^ i‖) * ‖w‖ :=
        mul_le_mul_of_nonneg_right (norm_sum_le _ _) (norm_nonneg _)
      _ ≤ C y * ‖w‖ ^ k := by
        unfold C; rw [Finset.sum_mul,Finset.sum_mul]
        refine Finset.sum_le_sum fun i hi => ?_
        rw [norm_mul,norm_pow,mul_assoc,← pow_succ]
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ q (Finset.mem_range.mp hi)) (norm_nonneg _)
  rw [mul_comm] at bad
  exact (mul_lt_mul_of_pos_right (l.trans_le t) (pow_pos (zero_lt_one.trans_le q) k)).not_ge bad

theorem exercise_6_2_7 (u : Chapter00.Domain U) (h : definition_6_2_2 U k P)
    {D : Set ℂ} (o : IsOpen D) (a : (0 : ℂ) ∈ D)
    (q : ∀ z ∈ U, ∀ w ∈ frontier D, (P z).eval w ≠ 0) :
    ∀ z ∈ U, ∀ w : ℂ, (P z).eval w = 0 → w ∈ D := by
  let A := {z ∈ U | ∀ w : ℂ, (P z).eval w = 0 → w ∈ D}
  have z : (0 : Space n) ∈ A := by
    refine ⟨h.2.1,fun w hw => ?_⟩
    rw [h.2.2.2.1,eval_pow,eval_X] at hw
    rw [eq_zero_of_pow_eq_zero hw]; exact a
  have p : IsOpen A := by
    apply isOpen_iff_mem_nhds.mpr
    rintro x ⟨m,t⟩
    obtain ⟨R,r,b⟩ := local_bound h m
    let K := (closedBall 0 R : Set ℂ) ∩ Dᶜ
    have c : IsCompact K := (isCompact_closedBall _ _).inter_right o.isClosed_compl
    have v := uniform_avoid (F := fun y => (P y.1).eval y.2) (D := univ) c
      (weier_diff h _).continuousOn (by simp) m (b := 0)
      (fun w hw => norm_pos_iff.mpr (mt (t w) hw.2))
    filter_upwards [b,v] with y hy e
    refine ⟨hy.1,fun w l => ?_⟩
    by_contra j
    exact (norm_pos_iff.mp (e hy.1 w ⟨by simpa [mem_closedBall] using (hy.2 w l).le,j⟩)) l
  suffices U ⊆ A from fun _ m => (this m).2
  refine u.2.isPreconnected.subset_of_closure_inter_subset p ⟨0,h.2.1,z⟩ ?_
  rintro x ⟨cx,m⟩
  obtain ⟨R,r,b⟩ := local_bound h m
  obtain ⟨s,t,j⟩ := Metric.mem_nhds_iff.mp b
  obtain ⟨y,hy,l⟩ := mem_closure_iff.mp cx _ isOpen_ball (mem_ball_self t)
  refine ⟨m,fun w hw => ?_⟩
  by_contra nw
  let B := (ball (0:ℂ) R) ∩ Dᶜ
  have sub : ball x s ⊆ U := fun _ m => (j m).1
  have bd : ∀ y ∈ ball x s, ∀ z ∈ frontier B, (P y).eval z ≠ 0 := by
    intro v hv z hz e
    rcases frontier_inter_subset _ _ hz with f|f
    · have a := frontier_ball_subset_sphere f.1
      rw [mem_sphere,dist_zero_right] at a
      exact ((j hv).2 z e).ne a
    · exact q _ (sub hv) _ (by simpa using f.2) e
  obtain ⟨z,hz,ez⟩ := exercise_6_2_8 (F := fun y => (P y.1).eval y.2)
    ⟨isOpen_ball,isConnected_ball t⟩ (isBounded_ball.subset (show B ⊆ ball 0 R from inter_subset_left))
    ((weier_diff h (closure B)).continuousOn.mono (fun _ m => ⟨sub m.1,m.2⟩))
    ((weier_diff h B).mono (fun _ m => ⟨sub m.1,m.2⟩)) bd
    ⟨x,mem_ball_self t,w,⟨by simpa [mem_ball] using b.self_of_nhds.2 _ hw,nw⟩,hw⟩ _ hy
  exact hz.2 (l.2 z ez)
abbrev NoEscapeAcrossBoundary := @exercise_6_2_7

end Lebl.TastyBitsOfSeveralComplexVariables.Chapter06
