import Trench.IntroductionToRealAnalysis.Chapter05.Curves

noncomputable section
namespace Trench.IntroductionToRealAnalysis.Chapter05
open Set Filter Real Metric
open scoped Topology
variable {n : ℕ}

theorem example_5_2_4 {x : E n} (h : ‖x‖ = 1) :
    definition_5_2_4 (ball 0 1) (fun y => (√(1-‖y‖^2))⁻¹) x true := by
  refine ⟨?_,tendsto_inv_nhdsGT_zero.comp (posTrace ?_ ?_)⟩
  · apply reach (c := fun t => (1-t) • x)
    · simpa using ((show Continuous (fun t : ℝ => (1-t) • x) by fun_prop).tendsto 0).mono_left
        (nhdsWithin_le_nhds (s := Ioi 0))
    · filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)]
        with t ht he
      have u : 0 < t := ht
      have v : t < 1 := he
      have a : ‖(1-t) • x‖ < 1 := by
        rw [norm_smul,h,Real.norm_eq_abs,abs_of_pos (sub_pos.mpr v)]; linarith
      exact ⟨by simpa [mem_ball],fun e => a.ne (by rw [e,h])⟩
  · simpa [h,puncture] using ((show Continuous (fun y : E n => √(1-‖y‖^2)) by fun_prop).tendsto x).mono_left
      (nhdsWithin_le_nhds (s := ball 0 1 \ {x}))
  · filter_upwards [self_mem_nhdsWithin] with y hy
    have k : ‖y‖ < 1 := by simpa [mem_ball] using hy.1
    exact sqrt_pos.mpr (by nlinarith [norm_nonneg y])

theorem p316_l28_counterexample :
    let a : E 2 := !₂[1,0]
    let b : E 2 := !₂[1/2,0]
    ‖a‖ = 1 ∧ ‖b‖ < 1 ∧ (√(1-‖b‖^2))⁻¹ ≠ ‖b-a‖⁻¹ := by
  intro a b
  have u : ‖a‖ = 1 := lengthOfSquare (by norm_num) (by norm_num [a,Fin.sum_univ_succ])
  have v : ‖b‖ = 1/2 := lengthOfSquare (by norm_num) (by norm_num [b,Fin.sum_univ_succ])
  have w : ‖b-a‖ = 1/2 := lengthOfSquare (by norm_num) (by norm_num [a,b,Fin.sum_univ_succ])
  rw [u,v,w]; refine ⟨rfl,by norm_num,fun k => ?_⟩
  have := congrArg (fun t : ℝ => t^2) (inv_injective k)
  rw [sq_sqrt (by norm_num)] at this; norm_num at this

private theorem opposite {α : Type*} {F : Filter α} [F.NeBot] {D : Set (E n)}
    {x : E n} {f : E n → ℝ} (u v : α → E n)
    (a : Tendsto u F (puncture D x)) (b : Tendsto v F (puncture D x))
    (p : ∀ᶠ t in F, 0 ≤ f (u t)) (q : ∀ᶠ t in F, f (v t) ≤ 0) :
    ¬∃ s, definition_5_2_4 D f x s := by
  rintro ⟨s,_,h⟩
  cases s
  · obtain ⟨t,k,r⟩ := (p.and ((h.comp a).eventually (eventually_lt_atBot 0))).exists
    exact k.not_gt r
  · obtain ⟨t,k,r⟩ := (q.and ((h.comp b).eventually (eventually_gt_atTop 0))).exists
    exact k.not_gt r

def plane (p : E 2) := p 0+2*p 1+1

theorem example_5_2_5 :
    definition_5_2_4 {x | plane x ≠ 0} (fun x => |(plane x)⁻¹|) !₂[1,-1] true ∧
    (¬∃ s, definition_5_2_4 {x | plane x ≠ 0} (fun x => (plane x)⁻¹) !₂[1,-1] s) ∧
    ¬∃ L, definition_5_2_1 {x | plane x ≠ 0} (fun x => (plane x)⁻¹) !₂[1,-1] L := by
  let F := puncture {x | plane x ≠ 0} !₂[1,-1]
  have t : Tendsto (fun x => |plane x|) F (𝓝[>] 0) := by
    apply posTrace
    · have e : plane !₂[1,-1] = 0 := by norm_num [plane]
      simpa only [e,abs_zero] using! ((show Continuous plane by unfold plane; fun_prop).abs.tendsto
        !₂[1,-1]).mono_left (nhdsWithin_le_nhds (s := {x | plane x ≠ 0} \ {!₂[1,-1]}))
    · exact (eventually_mem_set.mpr self_mem_nhdsWithin).mono fun _ h => abs_pos.mpr h.1
  have k : Tendsto (fun x => |(plane x)⁻¹|) F atTop := by
    simpa [Function.comp_def] using tendsto_inv_nhdsGT_zero.comp t
  let c := fun a r : ℝ => (!₂[1+a*r,-1] : E 2)
  have e (a r : ℝ) : plane (c a r) = a*r := by simp [plane,c]; ring
  have m (a : ℝ) (ha : a ≠ 0) : Tendsto (c a) (𝓝[>] 0) F := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa [c] using ((show Continuous (c a) by unfold c; fun_prop).tendsto 0).mono_left
        (nhdsWithin_le_nhds (s := Ioi 0))
    · filter_upwards [self_mem_nhdsWithin] with r hr
      have b : plane (c a r) ≠ 0 := by rw [e]; exact mul_ne_zero ha (show 0 < r from hr).ne'
      exact ⟨b,fun g => b (by rw [g]; norm_num [plane])⟩
  letI := (m 1 one_ne_zero).neBot
  refine ⟨⟨this,k⟩,opposite _ _ (m 1 one_ne_zero) (m (-1) (by norm_num)) ?_ ?_,?_⟩
  · filter_upwards [self_mem_nhdsWithin] with r hr
    rw [e,one_mul]; exact inv_nonneg.mpr (show 0 < r from hr).le
  · filter_upwards [self_mem_nhdsWithin] with r hr
    rw [e,neg_one_mul,inv_neg]; exact neg_nonpos.mpr (inv_nonneg.mpr (show 0 < r from hr).le)
  · rintro ⟨L,_,h⟩
    obtain ⟨x,p,q⟩ := ((k.eventually (eventually_gt_atTop (|L|+1))).and
      (h.abs.eventually (gt_mem_nhds (lt_add_one |L|)))).exists
    exact p.not_ge (le_of_lt q)

def fast (x : E 3) := |sin ((‖x‖^2)⁻¹)| / ‖x‖^2
def dial (θ : ℝ) : E 3 := WithLp.toLp 2 (fun _ => (√(3*θ))⁻¹)

private theorem dial_read {θ : ℝ} (p : 0 < θ) :
    ‖dial θ‖^2 = θ⁻¹ ∧ fast (dial θ) = |sin θ| * θ := by
  have e : ‖dial θ‖^2 = θ⁻¹ := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp [dial,Fin.sum_univ_succ,inv_pow,sq_sqrt (by positivity : 0 ≤ 3*θ)]
    field_simp; ring_nf
    rw [sq_sqrt p.le,sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  exact ⟨e,by simp [fast,e,div_eq_mul_inv]⟩

theorem example_5_2_6 (r M : ℝ) (p : 0 < r) :
    ∃ u v : E 3, 0 < ‖u‖ ∧ ‖u‖ < r ∧ 0 < ‖v‖ ∧ ‖v‖ < r ∧ M < fast u ∧ fast v = 0 := by
  obtain ⟨k,h⟩ := exists_nat_gt (max M (r^2)⁻¹ / π)
  have g := (div_lt_iff₀ pi_pos).mp h
  let a : ℝ := k*π
  have l : (r^2)⁻¹ < a := (le_max_right ..).trans_lt g
  have b : 0 < a := lt_trans (by positivity) l
  have c : 0 < π/2+a := by positivity
  have s (θ : ℝ) (hθ : a ≤ θ) : 0 < ‖dial θ‖ ∧ ‖dial θ‖ < r := by
    have u := b.trans_le hθ
    have v := (dial_read u).1
    have w : θ⁻¹ < r^2 := (inv_lt_comm₀ u (by positivity)).mpr (l.trans_le hθ)
    constructor <;> nlinarith [norm_nonneg (dial θ),inv_pos.mpr u]
  have x := s (π/2+a) (by linarith [pi_pos])
  have y := s a le_rfl
  refine ⟨_,_,x.1,x.2,y.1,y.2,?_,?_⟩
  · rw [(dial_read c).2]; simp [a,sin_add_nat_mul_pi,abs_pow]
    linarith [(le_max_left ..).trans_lt g,pi_pos]
  · rw [(dial_read b).2]; simp [a]

theorem exercise_5_2_4_c :
    ¬∃ s, definition_5_2_4 {p : E 2 | p 0 ≠ 0 ∧ p 1 < p 0}
      (fun p => sin (1/p 0)/√(p 0-p 1)) 0 s := by
  let x := fun k : ℕ => ((k:ℝ)*π)⁻¹
  let u := fun k => (!₂[x k,0] : E 2)
  have e : ∀ᶠ k in atTop, 0 < x k := by
    filter_upwards [eventually_gt_atTop 0] with k hk; unfold x; positivity
  have t : Tendsto u atTop (puncture {p : E 2 | p 0 ≠ 0 ∧ p 1 < p 0} 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨vecLimit.mpr ?_,?_⟩
    · intro i; fin_cases i
      · exact (tendsto_natCast_atTop_atTop.atTop_mul_const pi_pos).inv_tendsto_atTop
      · exact tendsto_const_nhds
    · filter_upwards [e] with k hk using
        ⟨⟨hk.ne',hk⟩,fun h => hk.ne' (congrArg (fun z : E 2 => z 0) h)⟩
  apply opposite u u t t <;> exact Eventually.of_forall fun k => by simp [u,x]

theorem exercise_5_2_4_e :
    ¬∃ s, definition_5_2_4 {x | phase4 x ≠ 0} sinePole !₂[2,-1,0] s := by
  let c := fun a r : ℝ => (!₂[2+a*r,-1,0] : E 3)
  have e (a r : ℝ) : phase4 (c a r) = a*r := by simp [phase4,c]
  have t (a : ℝ) (p : a ≠ 0) :
      Tendsto (c a) (𝓝[>] 0) (puncture {x | phase4 x ≠ 0} !₂[2,-1,0]) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa [c] using ((show Continuous (c a) by unfold c; fun_prop).tendsto 0).mono_left
        (nhdsWithin_le_nhds (s := Ioi 0))
    · filter_upwards [self_mem_nhdsWithin] with r hr
      have h : phase4 (c a r) ≠ 0 := by rw [e]; exact mul_ne_zero p (show 0 < r from hr).ne'
      exact ⟨h,fun g => h (by rw [g]; change (2:ℝ) + 2*(-1) + 4*0 = 0; norm_num)⟩
  have p : ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < sin r := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds pi_pos)]
      with r h k using sin_pos_of_pos_of_lt_pi h k
  apply opposite _ _ (t 1 one_ne_zero) (t (-1) (by norm_num))
  · filter_upwards [p] with r h; simp only [sinePole,e,one_mul]; positivity
  · filter_upwards [p] with r h; simp only [sinePole,e,neg_one_mul,sin_neg]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr h.le) (sq_nonneg _)

abbrev InteriorApproachToUnitSphere := @example_5_2_4 -- 316:19-35
abbrev SphereDistanceIsNotTheRadicand := @p316_l28_counterexample -- 316:28-35
abbrev OppositeSignsAtLinearPole := @example_5_2_5 -- 316:36-317:11
abbrev PeaksAndNodesArbitrarilyNearZero := @example_5_2_6 -- 317:12-54
abbrev OscillationRulesOutBothInfiniteLimits := @exercise_5_2_4_c -- 325:50-53
abbrev SignedSinePole := @exercise_5_2_4_e -- 325:58-61

end Trench.IntroductionToRealAnalysis.Chapter05
