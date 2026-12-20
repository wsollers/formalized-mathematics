import Trench.IntroductionToRealAnalysis.Chapter03.Asymptotics

noncomputable section
namespace Trench.IntroductionToRealAnalysis.Chapter03
open Lebl.BasicAnalysis1.Chapter05 Set Filter Real
open scoped Topology

theorem exercise_3_4_21 {f : ℝ → ℝ} {p A : ℝ} (H : LocalOn f (Ici 0))
    (T : Tendsto f atTop (𝓝 A)) (P : -1 < p) :
    ∃ F : ℝ → ℝ, (∀ x > 0, AtLeft (fun t => f t*t^p) 0 x (F x)) ∧
      Tendsto (fun x => x^(-p-1)*F x) atTop (𝓝 (A/(p+1))) := by
  let w := fun t : ℝ => t^p
  let g := fun t => f t*w t
  have v : 0 < p+1 := by linarith
  have K : LocalOn w (Ioi 0) := local_cont ordConnected_Ioi fun _ hx =>
    (continuousAt_rpow_const _ _ (.inl (ne_of_gt hx))).continuousWithinAt
  have J : LocalOn g (Ioi 0) := fun _ X _ Y e =>
    (H _ (mem_Ici.mpr (le_of_lt (mem_Ioi.mp X))) _ (mem_Ici.mpr (le_of_lt (mem_Ioi.mp Y))) e).mul (K _ X _ Y e)
  have B (x : ℝ) (hx : 0 < x) (y : ℝ) (e : x ≤ y) :
      area w x y = y^(p+1)/(p+1)-x^(p+1)/(p+1) := by
    have E : EqOn (kernel (-p)) w (Icc x y) := fun t ht => by
      rw [kernel,rpow_neg (hx.trans_le ht.1).le,one_div,inv_inv]
    rw [(p188_l43 (power_local _ _ hx _ (hx.trans_le e) e) E).2,
      p215_l03 hx e (show -p ≠ 1 by linarith),show 1- -p = p+1 by ring]
  obtain ⟨M,_,m⟩ := absoluteBound (H 0 (mem_Ici.mpr le_rfl) 1 (mem_Ici.mpr zero_le_one) zero_le_one).2.1
  let u := fun t => g t+M*w t
  have I : LocalOn u (Ioc 0 1) := fun _ X _ Y e =>
    (exercise_5_2_2 (J _ X.1 _ Y.1 e) ((K _ X.1 _ Y.1 e).scale M).1).1
  have W : AtLeft w 0 1 (1/(p+1)) := by
    refine ⟨zero_lt_one,fun _ hx => K _ hx.1 _ (mem_Ioi.mpr zero_lt_one) hx.2,?_⟩
    have U : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    have Y := ((U.rpow_const_nhds_zero v).div_const (p+1)).const_sub (1/(p+1))
    rw [zero_div,sub_zero] at Y
    apply Y.congr'
    filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with x hx
    rw [B _ hx.1 _ hx.2,one_rpow]
  obtain ⟨L,_,_,t⟩ := origin_compare zero_lt_one I (g := w) (L := 2*M)
    (fun _ X _ Y e => K _ X.1 _ Y.1 e) (by
      filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with x hx
      obtain ⟨l,r⟩ := abs_le.mp (m x ⟨hx.1.le,hx.2⟩)
      have z : 0 < w x := rpow_pos_of_pos hx.1 _
      unfold u g; constructor <;> nlinarith) ⟨_,W⟩
  let D := L-M*(1/(p+1))
  have Z : Tendsto (fun x => area g x 1) (𝓝[>] 0) (𝓝 D) := by
    apply (t.sub (W.2.2.const_mul M)).congr'
    filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with x hx
    have R := (K _ hx.1 _ (mem_Ioi.mpr zero_lt_one) hx.2).scale M
    unfold u
    rw [(exercise_5_2_2 (J _ hx.1 _ (mem_Ioi.mpr zero_lt_one) hx.2) R.1).2,R.2,add_sub_cancel_right]
  let F := fun x => D+area g 1 x
  refine ⟨F,fun x hx => ⟨hx,fun _ hy => J _ hy.1 _ hx hy.2,(Z.add_const _).congr' ?_⟩,?_⟩
  · filter_upwards [self_mem_nhdsWithin] with y hy using (J.split hy (mem_Ioi.mpr zero_lt_one) hx).symm
  apply Metric.tendsto_nhds.mpr
  intro ε e
  let δ := ε/2*(p+1)
  have d : 0 < δ := mul_pos (half_pos e) v
  obtain ⟨c,k⟩ := mem_atTop_sets.mp ((eventually_gt_atTop (0:ℝ)).and
    (Metric.tendsto_nhds.mp T δ d))
  have a := (k c le_rfl).1
  let N := F c-A*(c^(p+1)/(p+1))
  have O := (tendsto_rpow_atTop v).inv_tendsto_atTop.const_mul |N|
  rw [mul_zero] at O
  filter_upwards [eventually_ge_atTop c,O.eventually (gt_mem_nhds (half_pos e))] with x hx l
  have b := a.trans_le hx
  have z := rpow_pos_of_pos b (p+1)
  have R := K _ a _ b hx
  have S := R.scale (-A)
  have Q := R.scale δ
  have U := exercise_5_2_2 (J _ a _ b hx) S.1
  have Y := p216_l116 U.1 Q.1 (fun y hy => by
    have h := (k y hy.1).2
    rw [Real.dist_eq] at h
    have m : 0 < w y := rpow_pos_of_pos (a.trans_le hy.1) _
    unfold g
    rw [← add_mul,← sub_eq_add_neg,abs_mul,abs_of_pos m]
    exact mul_le_mul_of_nonneg_right h.le m.le)
  rw [U.2,S.2,Q.2,B _ a _ hx] at Y
  have V : |F x-A*(x^(p+1)/(p+1))| ≤ |N|+ε/2*x^(p+1) := by
    rw [show F x-A*(x^(p+1)/(p+1)) =
        N+(area g c x+ -A*(x^(p+1)/(p+1)-c^(p+1)/(p+1))) by
          unfold N F; rw [J.split (mem_Ioi.mpr zero_lt_one) a b]; ring]
    refine (abs_add_le _ _).trans (add_le_add le_rfl (Y.trans ?_))
    unfold δ
    rw [← sub_div,mul_assoc,mul_div_cancel₀ _ v.ne']
    exact mul_le_mul_of_nonneg_left (sub_le_self _ (rpow_pos_of_pos a _).le) (half_pos e).le
  rw [Real.dist_eq,show -p-1 = -(p+1) by ring,rpow_neg b.le,
    show (x^(p+1))⁻¹*F x-A/(p+1) = (F x-A*(x^(p+1)/(p+1)))/x^(p+1) by
      field_simp,abs_div,abs_of_pos z]
  change |N| * (x^(p+1))⁻¹ < ε/2 at l
  rw [← div_eq_mul_inv] at l
  exact (div_lt_iff₀ z).mpr (V.trans_lt (by linarith [(div_lt_iff₀ z).mp l]))
abbrev NormalizedPowerMeanIncludingSingularOrigin := @exercise_3_4_21 -- 178:73-76

end Trench.IntroductionToRealAnalysis.Chapter03
