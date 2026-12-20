import Zorich.MathematicalAnalysis1.AppendixC.Contact
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Order.Compact

namespace Zorich.MathematicalAnalysis1.AppendixC
noncomputable section
open Set Filter Topology Real

variable {α β a b t : ℝ} {f : ℝ → ℝ}

-- On the closed ray a negative slope exposes the endpoint, not a
-- solution of the unconstrained derivative equation.
theorem problem_c_2_2_a (h : α.HolderConjugate β) (t : ℝ) :
    let F := fun x : ℝ => x^α / α
    let u := (max t 0)^(β-1)
    t ∈ (YoungDual (Ici 0) F).1 ∧ u ∈ Ici (0:ℝ) ∧
    (YoungDual (Ici 0) F).2 t = t*u-F u ∧ t*u-F u = (max t 0)^β / β := by
  intro F u
  rcases le_total t 0 with ht|ht
  · have hu : u = 0 := by simp [u, max_eq_right ht, zero_rpow h.symm.sub_one_ne_zero]
    have hz : F 0 = 0 := by simp [F,zero_rpow h.ne_zero]
    have k := Chapter05.exercise_5_4_8_d_corrected (p := t) (f := F)
      (show (0:ℝ) ∈ Ici (0:ℝ) by simp) (by
        intro y hy
        rw [hz, zero_add, sub_zero]
        exact (mul_nonpos_of_nonpos_of_nonneg ht hy).trans
          (div_nonneg (rpow_nonneg hy α) h.nonneg))
    rw [hu]
    exact ⟨k.1,by simp,k.2,by simp [hz,max_eq_right ht,zero_rpow h.symm.ne_zero]⟩
  · have hu : u = t^(β-1) := by simp [u,max_eq_left ht]
    have um : u ∈ Ici (0:ℝ) := by rw [hu]; exact rpow_nonneg ht (β-1)
    have cv : ConvexOn ℝ (Ici 0) F := by
      simpa only [F, div_eq_inv_mul, smul_eq_mul] using
        (((Chapter05.example_5_4_9 α).1 h.lt).convexOn.smul h.inv_nonneg)
    have a1 : u^(α-1) = t := by
      rw [hu, ← rpow_mul ht, show (β-1)*(α-1) = 1 by nlinarith [h.symm.sub_one_mul_conj],
        rpow_one]
    have d : HasDerivAt F t u := by
      have e := (Real.hasDerivAt_rpow_const (x := u) (Or.inr h.lt.le)).div_const α
      rw [mul_div_cancel_left₀ _ h.ne_zero, a1] at e
      exact e
    have k := (p591_l20 cv um d).2.2
    refine ⟨k.1,um,k.2,?_⟩
    have prod : t*u = t^β := by
      have e := rpow_add' ht (y := 1) (z := β-1)
        (show 1+(β-1) ≠ 0 by linarith [h.symm.pos])
      rw [show 1+(β-1) = β by ring, rpow_one] at e
      rw [hu,e]
    have power : u^α = t^β := by rw [hu, ← rpow_mul ht, h.symm.sub_one_mul_conj]
    unfold F
    rw [prod, power, max_eq_left ht, div_eq_mul_inv, div_eq_mul_inv, ← h.one_sub_inv]
    ring
abbrev ClosedRayPowerDual := @problem_c_2_2_a

-- 282:59-68 The closed ray includes zero. Negative slopes attain the
-- maximum at the endpoint, while positive slopes have the interior optimizer.
theorem p282_l59 (h : α.HolderConjugate β) (t : ℝ) :
    let F := fun x : ℝ => x^α / α
    let u := (max t 0)^(β-1)
    let D := Chapter05.exercise_5_4_8 (Ici 0) F
    t ∈ D.1 ∧ D.2 t = (max t 0)^β / β ∧
      u ∈ Ici (0:ℝ) ∧ IsGreatest ((fun x => t*x-F x) '' Ici 0) (t*u-F u) := by
  intro F u D
  obtain ⟨ht,hu,e,v⟩ := problem_c_2_2_a h t
  refine ⟨ht,e.trans v,hu,⟨u,hu,rfl⟩,?_⟩
  rintro _ ⟨x,hx,rfl⟩
  exact (le_csSup ht (mem_image_of_mem (fun y => t*y-F y) hx)).trans_eq e
abbrev AttainedPowerConjugate := @p282_l59

-- (C.5) follows from contact and (C.2), without using Young to compute the supremum.
theorem problem_c_2_2_a_young (h : α.HolderConjugate β) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a*b ≤ a^α/α + b^β/β := by
  obtain ⟨m,_,e,v⟩ := problem_c_2_2_a h b
  have k := problem_c_1_1_d (show a ∈ Ici (0:ℝ) from ha) m
  rw [e.trans v, max_eq_left hb] at k
  exact k
abbrev PowerYoungByContact := @problem_c_2_2_a_young

private theorem excludeTail {L : Filter ℝ} [NeBot L]
    (e : Tendsto (fun x => f x-a*x) L (𝓝 0))
    (d : Tendsto (fun x => (t-a)*x) L atTop) :
    t ∉ (YoungDual univ f).1 := by
  intro ht
  let M := (YoungDual univ f).2 t
  obtain ⟨x,hx,hx'⟩ := ((e.eventually (gt_mem_nhds zero_lt_one)).and
    (d.eventually (eventually_gt_atTop (M+1)))).exists
  have h : x*t ≤ f x+M := problem_c_1_1_d (mem_univ x) ht
  change f x-a*x < 1 at hx
  change M+1 < (t-a)*x at hx'
  linarith

theorem problem_c_2_2_b (hf : StrictConvexOn ℝ univ f) (df : Differentiable ℝ f)
    (ha : Chapter05.ObliqueAsymptote atTop f 0 a)
    (hb : Chapter05.ObliqueAsymptote atBot f 0 b) :
    b < a ∧ (YoungDual univ f).1 = Icc b a := by
  have r := (Chapter05.p274_l22 ha (.inl rfl)).2
  have l := (Chapter05.p274_l22 hb (.inr rfl)).2
  have inside : (YoungDual univ f).1 ⊆ Icc b a := by
    intro t ht
    constructor
    · by_contra! h
      exact excludeTail l (tendsto_id.const_mul_atBot_of_neg (sub_neg.mpr h)) ht
    · by_contra! h
      exact excludeTail r (tendsto_id.const_mul_atTop (sub_pos.mpr h)) ht
  have slope (x : ℝ) : deriv f x ∈ Icc b a :=
    inside (p591_l20 hf.convexOn (mem_univ x) (df x).hasDerivAt).2.2.1
  have inc := hf.strictMonoOn_deriv (fun x _ => df x) (mem_univ 0) (mem_univ 1) zero_lt_one
  refine ⟨lt_of_le_of_lt (slope 0).1 (lt_of_lt_of_le inc (slope 1).2),
    Subset.antisymm inside ?_⟩
  rintro t ⟨bt,ta⟩
  obtain ⟨u,hu⟩ := eventually_atBot.mp
    ((l.eventually (lt_mem_nhds (by norm_num : (-1:ℝ) < 0))).and (eventually_le_atBot 0))
  obtain ⟨v,hv⟩ := eventually_atTop.mp
    ((r.eventually (lt_mem_nhds (by norm_num : (-1:ℝ) < 0))).and (eventually_ge_atTop 0))
  have c : Continuous (fun x => t*x-f x) := (continuous_const.mul continuous_id).sub df.continuous
  obtain ⟨M,hM⟩ := (isCompact_Icc (a := u) (b := v)).bddAbove_image c.continuousOn
  refine ⟨max 1 M,?_⟩
  rintro _ ⟨x,_,rfl⟩
  change t*x-f x ≤ max 1 M
  rcases le_total x u with h|h
  · obtain ⟨k,s⟩ := hu x h
    change -1 < f x-b*x at k
    exact le_max_of_le_left (by linarith [mul_le_mul_of_nonpos_right bt s])
  rcases le_total v x with j|j
  · obtain ⟨k,s⟩ := hv x j
    change -1 < f x-a*x at k
    exact le_max_of_le_left (by linarith [mul_le_mul_of_nonneg_right ta s])
  exact le_max_of_le_right (hM (mem_image_of_mem _ (show x ∈ Icc u v from ⟨h,j⟩)))
abbrev AsymptoticSlopeInterval := @problem_c_2_2_b

theorem problem_c_2_2_c :
    (YoungDual univ exp).1 = Ici 0 ∧ (YoungDual univ exp).2 0 = 0 ∧
      ∀ t : ℝ, 0 < t → (YoungDual univ exp).2 t = t*log (t/exp 1) := by
  have h0 := Chapter05.exercise_5_4_8_d_obstruction.1
  refine ⟨?_,?_,fun t ht => (Chapter05.exercise_5_4_8_f ht).1⟩
  · ext t
    constructor
    · intro ht
      change 0 ≤ t
      by_contra! h
      have l : Tendsto (fun x => exp x-0*x) atBot (𝓝 0) := by simpa using tendsto_exp_atBot
      exact excludeTail l (tendsto_id.const_mul_atBot_of_neg (sub_neg.mpr h)) ht
    · intro ht
      rcases (show 0 ≤ t from ht).eq_or_lt with e|e
      · exact e ▸ h0
      · have d : HasDerivAt exp t (log t) := by simpa [exp_log e] using hasDerivAt_exp (log t)
        exact (p591_l20 convexOn_exp (mem_univ _) d).2.2.1
  · apply le_antisymm
    · apply csSup_le (univ_nonempty.image (fun x : ℝ => 0*x-exp x))
      rintro _ ⟨x,_,rfl⟩
      simpa using (exp_pos x).le
    · have lim : Tendsto (fun x => 0*x-exp x) atBot (𝓝 0) := by
        simpa using tendsto_exp_atBot.neg
      exact le_of_tendsto' lim (fun x => le_csSup h0 (mem_image_of_mem _ (mem_univ x)))
abbrev FullExponentialDual := @problem_c_2_2_c

-- (C.6) and the positive branch of the formula already occur together in §5.4.
abbrev problem_c_2_2_c_young := @Chapter05.exercise_5_4_8_f
abbrev LogarithmicYoungInequality := @problem_c_2_2_c_young

end
end Zorich.MathematicalAnalysis1.AppendixC
