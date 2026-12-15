import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

namespace Zorich.MathematicalAnalysis1.Midterms
noncomputable section
open Real Set Filter Topology

private lemma increasingFromZero (f : ℝ → ℝ) (c : Continuous f)
    (h : ∀ x : ℝ, 0 < x → 0 < deriv f x) : StrictMonoOn f (Ici 0) :=
  strictMonoOn_of_deriv_pos (convex_Ici _) c.continuousOn (by simpa [interior_Ici] using h)

-- 565:63-65 y is tangent length divided by radius. Two tangents replace arcs of angle arctan y.
theorem midterm_1_11 (y H : ℝ) (p : 0 ≤ y) (q : 0 ≤ H)
    (band : 2*6400000*(y-arctan y) = 1)
    (rightAngle : (6400000+H)^2 = 6400000^2+(6400000*y)^2) :
    119 < H ∧ H < 124 := by
  have a := increasingFromZero (fun x => x^3/3-x+arctan x) (by fun_prop) (by
    intro x hx
    erw [(((((hasDerivAt_id' x).pow 3).div_const 3).sub (hasDerivAt_id' x)).add
      (hasDerivAt_arctan x)).deriv]
    field_simp; ring_nf; positivity)
  have b := increasingFromZero (fun x => x-arctan x-x^3/3+x^5/5) (by fun_prop) (by
    intro x hx
    have d := hasDerivAt_id' x
    erw [((((d.sub (hasDerivAt_arctan x)).sub ((d.pow 3).div_const 3)).add
      ((d.pow 5).div_const 5))).deriv]
    field_simp; ring_nf; positivity)
  have m := increasingFromZero (fun x => x-arctan x) (by fun_prop) (by
    intro x hx
    erw [((hasDerivAt_id' x).sub (hasDerivAt_arctan x)).deriv]
    field_simp; ring_nf; positivity)
  have l : 0.0061 < y := by
    by_contra! k
    have s := a.monotoneOn (left_mem_Ici) (show (0.0061:ℝ) ∈ Ici 0 by norm_num) (by norm_num)
    have t := m.monotoneOn p (by norm_num : (0.0061:ℝ) ∈ Ici 0) k
    norm_num at s t; linarith
  have u : y < 0.0062 := by
    by_contra! k
    have s := b.monotoneOn left_mem_Ici (show (0.0062:ℝ) ∈ Ici 0 by norm_num) (by norm_num)
    have t := m.monotoneOn (by norm_num : (0.0062:ℝ) ∈ Ici 0) p k
    norm_num at s t; linarith
  constructor <;> by_contra! e <;> nlinarith
    [mul_pos (sub_pos.mpr l) (by linarith : 0 < y+0.0061),
     mul_pos (sub_pos.mpr u) (by linarith : 0 < y+0.0062)]
abbrev RaisedBandHeight := @midterm_1_11

def logGraph (x : ℝ) := logb (cos x) (sin x)

private lemma logSigns {x : ℝ} (h : x ∈ Ioo 0 (π/2)) :
    0 < sin x ∧ 0 < cos x ∧ log (sin x) < 0 ∧ log (cos x) < 0 := by
  have p := sin_pos_of_pos_of_lt_pi h.1 (by linarith [h.2,pi_pos])
  have q := cos_pos_of_mem_Ioo ⟨by linarith [h.1,pi_pos],h.2⟩
  refine ⟨p,q,log_neg p ?_,log_neg q ?_⟩
  · rw [← sin_pi_div_two]
    exact strictMonoOn_sin ⟨by linarith [h.1,pi_pos],h.2.le⟩ ⟨by linarith [pi_pos],le_rfl⟩ h.2
  rw [← cos_zero]
  exact strictAntiOn_cos ⟨le_rfl,pi_pos.le⟩ ⟨h.1.le,by linarith [h.2,pi_pos]⟩ h.1

-- 565:78-79 Repeat a positive decreasing branch from infinity to zero on each translated first quadrant.
theorem midterm_1_13_a :
    Function.Periodic logGraph (2*π) ∧ StrictAntiOn logGraph (Ioo 0 (π/2)) ∧
    logGraph (π/4) = 1 ∧ Tendsto logGraph (𝓝[>] 0) atTop ∧
    Tendsto logGraph (𝓝[<] (π/2)) (𝓝 0) := by
  have s : Tendsto (fun x => log (sin x)) (𝓝[>] 0) atBot := by
    apply tendsto_log_nhdsGT_zero.comp
    refine tendsto_nhdsWithin_iff.mpr ⟨by simpa using ((continuous_sin.tendsto 0).mono_left nhdsWithin_le_nhds : Tendsto sin (𝓝[>] 0) _),?_⟩
    filter_upwards [self_mem_nhdsWithin,eventually_nhdsWithin_of_eventually_nhds
      (gt_mem_nhds pi_pos)] with x hx hy using sin_pos_of_pos_of_lt_pi hx hy
  have l : Tendsto logGraph (𝓝[>] 0) atTop := by
    refine tendsto_atTop.2 fun b => ?_
    have c : Tendsto (fun x => b*log (cos x)) (𝓝[>] 0) (𝓝 0) := by
      simpa using (((continuous_cos.tendsto 0).log (by simp)).const_mul b).mono_left
        (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
    filter_upwards [self_mem_nhdsWithin,eventually_nhdsWithin_of_eventually_nhds
      (gt_mem_nhds (half_pos pi_pos)),s.eventually (eventually_le_atBot (-1)),
      c.eventually (le_mem_nhds (by norm_num : (-1:ℝ) < 0))] with x hx hy u v
    exact (le_div_iff_of_neg (logSigns ⟨hx,hy⟩).2.2.2).mpr (u.trans v)
  refine ⟨fun x => by simp [logGraph],?_,?_,l,?_⟩
  · intro x hx y hy h
    obtain ⟨sx,cx,ux,vx⟩ := logSigns hx
    obtain ⟨sy,cy,uy,vy⟩ := logSigns hy
    have a := log_lt_log sx (strictMonoOn_sin ⟨by linarith [hx.1,pi_pos],hx.2.le⟩
      ⟨by linarith [hy.1,pi_pos],hy.2.le⟩ h)
    have b := log_lt_log cy (strictAntiOn_cos ⟨hx.1.le,by linarith [hx.2,pi_pos]⟩
      ⟨hy.1.le,by linarith [hy.2,pi_pos]⟩ h)
    unfold logGraph logb
    rw [← neg_div_neg_eq (log (sin y)), ← neg_div_neg_eq (log (sin x)), div_lt_div_iff₀ (neg_pos.mpr vy) (neg_pos.mpr vx)]
    nlinarith [mul_lt_mul_of_neg_right a vx,mul_lt_mul_of_neg_left b ux]
  · have k := (logSigns (x := π/4) ⟨by linarith [pi_pos],by linarith [pi_pos]⟩).2.2.2
    unfold logGraph logb
    rw [show sin (π/4) = cos (π/4) by rw [sin_pi_div_four,cos_pi_div_four],div_self k.ne]
  · have h := (tendsto_const_nhds (x := π/2)).sub
      (tendsto_id.mono_left (nhdsWithin_le_nhds (s := Iio (π/2)) (a := π/2)))
    rw [sub_self] at h
    have t := l.comp (tendsto_nhdsWithin_iff.mpr ⟨h,(by filter_upwards [self_mem_nhdsWithin (s := Iio (π/2)) (a := π/2)] with x hx using (show 0 < π/2-x from sub_pos.mpr (show x < π/2 from hx)))⟩)
    change Tendsto (fun x => log (sin x) / log (cos x)) _ _
    simpa [Function.comp_def,logGraph,logb,Pi.inv_def,inv_div,sin_pi_div_two_sub,cos_pi_div_two_sub]
      using t.inv_tendsto_atTop
abbrev VariableBaseBranches := @midterm_1_13_a

def phaseGraph (x : ℝ) := arctan (x^3/((1-x)*(1+x)^2))

-- 565:80-82 The derivative sign is that of (3−x)(1+x) off the horizontal points 0 and 3.
theorem midterm_1_13_b (x : ℝ) (a : x ≠ 1) (b : x ≠ -1) :
    HasDerivAt phaseGraph (x^2*(3-x)*(1+x)/(((1-x)*(1+x)^2)^2+x^6)) x := by
  have h : (1-x)*(1+x)^2 ≠ 0 := mul_ne_zero (sub_ne_zero.mpr a.symm)
    (pow_ne_zero _ (by intro e; apply b; linarith))
  have d := hasDerivAt_id' x
  convert ((d.pow 3).div ((d.const_sub 1).mul ((d.const_add 1).pow 2)) h).arctan using 1
  · funext t; simp [phaseGraph, Pi.div_apply, Pi.pow_apply, Pi.mul_apply, Pi.sub_apply, Pi.add_apply]
  have : 0 < ((1-x)*(1+x)^2)^2+x^6 := by positivity
  simp only [Pi.pow_apply, Pi.mul_apply, Pi.div_apply, id_eq]
  field_simp [h, this.ne', sub_ne_zero.mpr a.symm, show 1+x ≠ 0 by intro e; apply b; linarith] <;> ring
abbrev RationalAngleSlope := @midterm_1_13_b

-- 565:80-82 Continuous reciprocal charts give both pole heights and the common horizontal asymptote.
theorem midterm_1_13_b_chart (x : ℝ) (hx : x ≠ 0) (a : x ≠ 1) (b : x ≠ -1) :
    phaseGraph x = (if 0 < x ∧ x < 1 then π/2 else -(π/2)) -
      arctan ((1/x-1)*(1/x+1)^2) := by
  have e : (1/x-1)*(1/x+1)^2 = ((1-x)*(1+x)^2)/x^3 := by field_simp <;> ring
  have p : 0 < (1+x)^2 := sq_pos_of_ne_zero (by intro h; apply b; linarith)
  rw [e,phaseGraph,← inv_div]
  split
  · next k => exact arctan_inv_of_pos (div_pos (mul_pos (sub_pos.mpr k.2) p) (pow_pos k.1 _))
  · next k =>
    apply arctan_inv_of_neg
    rcases hx.lt_or_gt with h|h
    · exact div_neg_of_pos_of_neg (mul_pos (by linarith) p) (by nlinarith [mul_neg_of_neg_of_pos h (sq_pos_of_ne_zero hx)])
    · exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by
        have := not_lt.mp fun m => k ⟨h,m⟩; rcases a.lt_or_gt with u|u <;> linarith) p) (pow_pos h _)
abbrev RationalAngleBranches := @midterm_1_13_b_chart

-- 565:80-82 Pole at −1 with equal limiting heights, a jump at 1, and a common height at both infinities.
theorem midterm_1_13_b_limits :
    Tendsto phaseGraph (𝓝[≠] (-1)) (𝓝 (-(π/2))) ∧
    Tendsto phaseGraph (𝓝[<] 1) (𝓝 (π/2)) ∧
    Tendsto phaseGraph (𝓝[>] 1) (𝓝 (-(π/2))) ∧
    Tendsto phaseGraph atBot (𝓝 (-(π/4))) ∧ Tendsto phaseGraph atTop (𝓝 (-(π/4))) := by
  let f := fun y : ℝ => arctan ((y-1)*(y+1)^2)
  have c : Continuous f := by unfold f; fun_prop
  have base (l : Filter ℝ) (t a : ℝ) (h : Tendsto (fun x => 1/x) l (𝓝 t))
      (s : ∀ᶠ x in l, x ≠ 0 ∧ x ≠ 1 ∧ x ≠ -1 ∧
        (if 0 < x ∧ x < 1 then π/2 else -(π/2)) = a) :
      Tendsto phaseGraph l (𝓝 (a-f t)) := by
    apply (((c.tendsto t).comp h).const_sub a).congr'
    filter_upwards [s] with x hx
    rw [midterm_1_13_b_chart x hx.1 hx.2.1 hx.2.2.1,hx.2.2.2]; rfl
  have atNeg : Tendsto (fun x : ℝ => 1/x) (𝓝[≠] (-1)) (𝓝 (-1)) := by
    simpa using (show ContinuousAt (fun x : ℝ => 1/x) (-1) by fun_prop (disch := norm_num)).tendsto.mono_left
      (nhdsWithin_le_nhds (s := {(-1:ℝ)}ᶜ))
  have atOne : Tendsto (fun x : ℝ => 1/x) (𝓝 1) (𝓝 1) := by
    simpa using (show ContinuousAt (fun x : ℝ => 1/x) 1 by fun_prop (disch := norm_num)).tendsto
  have s : f 0 = -(π/4) := by simp [f,arctan_one]
  refine ⟨?_,?_,?_,?_,?_⟩
  · have k := base _ _ (-(π/2)) atNeg (by
      filter_upwards [self_mem_nhdsWithin,eventually_nhdsWithin_of_eventually_nhds
        (gt_mem_nhds (by norm_num : (-1:ℝ) < 0))] with x hx h
      have n : x < 0 := h
      exact ⟨n.ne,by linarith,hx,if_neg (fun p => n.not_gt p.1)⟩)
    simpa [f] using k
  · have k := base (𝓝[<] 1) 1 (π/2) (atOne.mono_left nhdsWithin_le_nhds) (by
      filter_upwards [self_mem_nhdsWithin,eventually_nhdsWithin_of_eventually_nhds
        (lt_mem_nhds zero_lt_one)] with x hx h
      have n : 0 < x := h
      exact ⟨n.ne',(show x < 1 from hx).ne,by linarith,if_pos ⟨n,hx⟩⟩)
    simpa [f] using k
  · have k := base (𝓝[>] 1) 1 (-(π/2)) (atOne.mono_left nhdsWithin_le_nhds) (by
      filter_upwards [self_mem_nhdsWithin] with x hx
      have n : 1 < x := hx
      exact ⟨by linarith,n.ne',by linarith,if_neg (fun p => n.not_gt p.2)⟩)
    simpa [f] using k
  · have k := base atBot 0 (-(π/2)) (by simpa [one_div] using tendsto_inv_atBot_zero) (by
      filter_upwards [eventually_lt_atBot (-1)] with x hx
      exact ⟨by linarith,by linarith,hx.ne,if_neg (fun p => by linarith [p.1])⟩)
    rwa [s,show -(π/2) - -(π/4) = -(π/4) by ring] at k
  have k := base atTop 0 (-(π/2)) (by simpa [one_div] using tendsto_inv_atTop_zero) (by
    filter_upwards [eventually_gt_atTop 1] with x hx
    exact ⟨by linarith,hx.ne',by linarith,if_neg (fun p => hx.not_gt p.2)⟩)
  rwa [s,show -(π/2) - -(π/4) = -(π/4) by ring] at k
abbrev RationalAngleLimits := @midterm_1_13_b_limits

end
end Zorich.MathematicalAnalysis1.Midterms
