import Bridger.RealAnalysisConstructive.Chapter06.Dirichlet
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.Calculus.ParametricIntegral

namespace Bridger.RealAnalysisConstructive.Chapter06
noncomputable section
open Set Real Filter Topology Chapter04 Chapter05 MeasureTheory
variable {a b x t : ℝ}

abbrev exercise_6_5_6_a := @exercise_5_3_12

theorem p235_l14 (p : 0 < x) (q : 0 < a) (o : a ≤ b) :
    area (kernel (x+1)) a b = a^x*exp (-a)-b^x*exp (-b)+x*area (kernel x) a b := by
  have D : UD (fun t => -exp (-t)) (fun t => exp (-t)) (Icc a b) := by
    apply compactD _ (by fun_prop)
    intro t _
    simpa [Pi.neg_def] using ((hasDerivAt_id' t).neg.exp.neg)
  have L := proposition_6_5_3 o (corollary_6_2_7 q x) D
  have U := ucCont (gammaLocal x q (q.trans_le o))
  rw [show kernel (x+1) = (fun t => t^x*exp (-t)) by ext; simp [kernel,mul_comm],L,
    show (fun t => x*t^(x-1)* -exp (-t)) = (fun t => -x*kernel x t) by ext; unfold kernel; ring,
    areaScale o U]; ring

lemma gammaCutoffs (p : 0 < x) :
    Tendsto (fun t => area (kernel x) t⁻¹ t) atTop (𝓝 (Gamma x)) := by
  have I : IntegrableOn (kernel x) (Ioi 0) := GammaIntegral_convergent p
  have J := I.mono_set (Ioi_subset_Ioi zero_le_one)
  have A := startsOfIntegrable one_pos (gammaLocal x) I
  have B := upperOfIntegrable (localRestrict (gammaLocal x)
    (show Ici 1 ⊆ Ioi (0:ℝ) from fun _ i => mem_Ioi.mpr (one_pos.trans_le i))) J
  have L : Tendsto (fun t : ℝ => t⁻¹) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_inv_atTop_zero,
      (eventually_gt_atTop 0).mono fun _ q => inv_pos.mpr q⟩
  rw [Gamma_eq_integral p]
  change Tendsto _ _ (𝓝 (∫ t in Ioi 0, kernel x t))
  rw [← intervalIntegral.integral_interval_add_Ioi I J]
  apply ((A.comp L).add B).congr'
  filter_upwards [eventually_gt_atTop 0] with t q
  exact localCut ordConnected_Ioi (gammaLocal x) (mem_Ioi.mpr (inv_pos.mpr q)) (mem_Ioi.mpr q) (mem_Ioi.mpr one_pos)

theorem exercise_6_5_6_c (p : 0 < x) : Gamma (x+1) = x*Gamma x := by
  have L : Tendsto (fun t : ℝ => t^x*exp (-t)) (𝓝 0) (𝓝 0) := by
    simpa [Pi.mul_def,zero_rpow p.ne'] using
      (((continuous_rpow_const p.le).mul continuous_id.neg.rexp).tendsto 0)
  have R : Tendsto (fun t : ℝ => t^x*exp (-t)) atTop (𝓝 0) := by
    simpa using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero x 1 one_pos
  have H := ((L.comp (tendsto_inv_atTop_zero (𝕜 := ℝ))).sub R).add ((gammaCutoffs p).const_mul x)
  rw [sub_zero,zero_add] at H
  apply tendsto_nhds_unique (gammaCutoffs (show 0 < x+1 by linarith))
  apply H.congr'
  filter_upwards [eventually_ge_atTop (1:ℝ)] with t i
  exact (p235_l14 p (inv_pos.mpr (one_pos.trans_le i)) ((inv_le_one_of_one_le₀ i).trans i)).symm

theorem exercise_6_5_6_b_zero : Tendsto Gamma (𝓝[>] 0) atTop := by
  have A := (differentiableAt_Gamma (s := 1) (fun m => by push_cast; linarith [(Nat.cast_nonneg (α := ℝ) m)])).continuousAt
  have B : Tendsto (fun x : ℝ => Gamma (x+1)) (𝓝[>] 0) (𝓝 1) := by
    have T : Tendsto (fun x : ℝ => x+1) (𝓝[>] 0) (𝓝 1) := by
      simpa using (tendsto_id.mono_left (nhdsWithin_le_nhds (a := (0:ℝ)) (s := Ioi 0))).add_const 1
    simpa [Function.comp_def] using A.tendsto.comp T
  apply (B.pos_mul_atTop one_pos tendsto_inv_nhdsGT_zero).congr'
  filter_upwards [self_mem_nhdsWithin] with x i
  rw [exercise_6_5_6_c i]; have : 0 < x := i; field_simp

theorem exercise_6_5_6_b_top : Tendsto Gamma atTop atTop := by
  apply tendsto_atTop.2
  intro b
  filter_upwards [eventually_ge_atTop (max 3 (b+1))] with x i
  have q := (le_max_left _ _).trans i
  have p : 0 < x-1 := by linarith
  have h := Gamma_strictMonoOn_Ici.monotoneOn (show (2:ℝ) ∈ Ici 2 from mem_Ici.mpr le_rfl)
    (show x-1 ∈ Ici 2 by change 2 ≤ x-1; linarith) (by linarith)
  rw [Gamma_two] at h
  have k := exercise_6_5_6_c p
  rw [sub_add_cancel] at k
  nlinarith [(le_max_right _ _).trans i]

theorem exercise_6_5_6_d (n : ℕ) : Gamma 1 = 1 ∧ Gamma (n+1) = n.factorial :=
  ⟨Gamma_one,Gamma_nat_eq_factorial n⟩

theorem exercise_6_5_6_e (n : ℕ) (h : ∀ j : ℕ, j < n → x+j ≠ 0) :
    Gamma (x+n) = (∏ j ∈ Finset.range n, (x+j))*Gamma x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ,← add_assoc,Gamma_add_one (h n (by omega)),ih (fun j l => h j (by omega)),
      Finset.prod_range_succ]; ring

theorem exercise_6_5_6_f_diverges (h : x ≤ 0) : ¬ ∃ L, OpenRay (kernel x) 0 L := by
  rintro ⟨_,u,b,p,L,_,t,_⟩
  let c := min b 1
  have q : 0 < c := lt_min p one_pos
  have S : Tendsto (fun y => area (kernel x) y c) (𝓝[>] 0) (𝓝 (L-area (kernel x) c b)) := by
    apply (t.sub_const _).congr'
    filter_upwards [self_mem_nhdsWithin] with y i
    exact sub_eq_iff_eq_add.mpr (localCut ordConnected_Ioi u i p q).symm
  apply not_tendsto_atTop_of_tendsto_nhds S
  refine tendsto_atTop.2 fun M => ?_
  filter_upwards [Ioo_mem_nhdsGT q,tendsto_log_nhdsGT_zero.eventually
    (eventually_le_atBot (log c-M/exp (-c)))] with y i j
  have D := proposition_6_1_15 i.1
  have U : ContinuousOn (fun x : ℝ => 1/x) (Icc y c) := ((p156_l04.mp (proposition_6_1_11 D)).continuousOn).mono (fun _ j => j.1)
  have A := areaMono (f := fun t => exp (-c)*(1/t)) i.2.le ((continuousOn_const (c := exp (-c))).mul U) (ucCont (u i.1 q))
    (fun t k => by
      have w := i.1.trans_le k.1
      rw [kernel,one_div,← rpow_neg_one]
      exact mul_le_mul (exp_le_exp.mpr (neg_le_neg k.2))
        (rpow_le_rpow_of_exponent_ge w (k.2.trans (min_le_right _ _)) (by linarith))
        (by positivity) (exp_pos _).le)
  rw [areaScale i.2.le U,corollary_6_3_6 ordConnected_Ici D (mem_Ici.mpr le_rfl) (mem_Ici.mpr i.2.le)] at A
  apply le_trans _ A
  rw [mul_comm,← div_le_iff₀ (exp_pos _)]
  linarith

theorem exercise_6_5_6_f (n : ℕ) (h : -(n+1:ℝ) < x) (l : x < -(n:ℝ)) :
    0 < x+↑(n+1:ℕ) ∧ Gamma x = Gamma (x+↑(n+1:ℕ))/(∏ j ∈ Finset.range (n+1), (x+j)) := by
  have N (j : ℕ) (i : j < n+1) : x+j ≠ 0 := by
    have z : (j:ℝ) ≤ n := by exact_mod_cast Nat.le_of_lt_succ i
    linarith
  refine ⟨by push_cast; linarith,?_⟩
  rw [exercise_6_5_6_e _ N,mul_div_cancel_left₀ _ (Finset.prod_ne_zero_iff.mpr fun j i =>
    N j (Finset.mem_range.mp i))]

abbrev exercise_6_5_6_g := @Real.Gamma_one_half_eq

theorem exercise_6_5_6_h_counterexample : Gamma (1+1/2) ≠ √π/4 := by
  rw [add_comm,Gamma_add_one (by norm_num : (1/2:ℝ) ≠ 0),Gamma_one_half_eq]
  linarith [sqrt_pos.mpr pi_pos]

abbrev exercise_6_5_6_h_corrected := @Real.Gamma_nat_add_half

lemma gammaEnvelope (p : 0 < a) (o : a ≤ b) (i : x ∈ Icc a b) (h : 0 < t) :
    ‖kernel x t‖ ≤ kernel a t+kernel b t := by
  rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ kernel x t by unfold kernel; positivity)]
  unfold kernel
  rcases le_total t 1 with l|l
  · exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left
      (rpow_le_rpow_of_exponent_ge h l (by linarith [i.1])) (exp_pos _).le) (by positivity)
  · exact le_add_of_nonneg_of_le (by positivity) (mul_le_mul_of_nonneg_left
      (rpow_le_rpow_of_exponent_le l (by linarith [i.2])) (exp_pos _).le)

theorem exercise_6_5_6_i (p : 0 < a) : UC Gamma (Icc a b) := by
  rcases le_or_gt a b with o|o
  · have H := continuousOn_of_dominated (μ := volume.restrict (Ioi 0)) (F := kernel)
      (s := Icc a b) (fun x i => (GammaIntegral_convergent (p.trans_le i.1)).aestronglyMeasurable)
      (fun x i => (ae_restrict_mem measurableSet_Ioi).mono fun _ h => gammaEnvelope p o i h)
      ((GammaIntegral_convergent p).add (GammaIntegral_convergent (p.trans_le o)))
      ((ae_restrict_mem measurableSet_Ioi).mono fun t h => by
        have : 0 < t := h; unfold kernel; fun_prop (disch := positivity))
    exact contUC (H.congr fun _ i => Gamma_eq_integral (p.trans_le i.1))
  · rw [Icc_eq_empty_of_lt o]; exact fun e p => ⟨1,one_pos,fun _ i => i.elim⟩

def gammaPartial (x t : ℝ) := kernel x t*log t

theorem p235_l39 (p : 0 < a) (i : x ∈ Icc (a/2) (b+1)) (h : 0 < t) :
    ‖gammaPartial x t‖ ≤ (4/a)*kernel (a/4) t+kernel (b+2) t := by
  unfold gammaPartial kernel
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos (show 0 < exp (-t)*t^(x-1) by positivity)]
  rcases le_total t 1 with l|l
  · rw [abs_of_nonpos (log_nonpos h.le l),← log_inv]
    have A := log_le_rpow_div (inv_nonneg.mpr h.le) (show 0 < a/4 by positivity)
    rw [inv_rpow h.le,← rpow_neg h.le] at A
    refine le_add_of_le_of_nonneg ((mul_le_mul_of_nonneg_left A (by positivity)).trans ?_) (by positivity)
    have H := rpow_le_rpow_of_exponent_ge h l (show a/4-1 ≤ x-1+ -(a/4) by linarith [i.1])
    rw [rpow_add h] at H
    field_simp
    rw [show (a-4)/4 = a/4-1 by ring]
    nlinarith [mul_le_mul_of_nonneg_left H (exp_pos (-t)).le]
  · rw [abs_of_nonneg (log_nonneg l)]
    apply le_add_of_nonneg_of_le (by positivity)
    have H := rpow_le_rpow_of_exponent_le l (show x-1+1 ≤ b+2-1 by linarith [i.2])
    rw [rpow_add h,rpow_one] at H
    exact (mul_le_mul_of_nonneg_left (show log t ≤ t by linarith [log_le_sub_one_of_pos h])
      (by positivity)).trans (by rw [mul_assoc]; gcongr)

theorem exercise_6_5_6_j (p : 0 < a) :
    UD Gamma (fun x => ∫ t in Ioi 0, gammaPartial x t) (Icc a b) := by
  by_cases o : a ≤ b
  swap
  · rw [Icc_eq_empty_of_lt (lt_of_not_ge o)]
    exact fun _ _ => ⟨1,one_pos,fun _ h => False.elim h⟩
  have B : IntegrableOn (fun t => (4/a)*kernel (a/4) t+kernel (b+2) t) (Ioi 0) :=
    ((GammaIntegral_convergent (by positivity : 0 < a/4)).const_mul _).add
      (GammaIntegral_convergent (by linarith : 0 < b+2))
  have M (x : ℝ) : AEStronglyMeasurable (gammaPartial x) (volume.restrict (Ioi 0)) := by
    unfold gammaPartial kernel; fun_prop
  have S (x) (j : x ∈ Icc a b) : x ∈ Icc (a/2) (b+1) :=
    ⟨by linarith [j.1],by linarith [j.2]⟩
  apply compactD
  · intro x i
    have A := hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := kernel) (F' := gammaPartial)
      (Icc_mem_nhds (show a/2 < x by linarith [i.1]) (show x < b+1 by linarith [i.2]))
      (Eventually.of_forall fun _ => by unfold kernel; fun_prop)
      (GammaIntegral_convergent (p.trans_le i.1)) (M x)
      ((ae_restrict_mem measurableSet_Ioi).mono fun t h y j => p235_l39 p j h) B
      ((ae_restrict_mem measurableSet_Ioi).mono fun t h y _ => by
        have T : 0 < t := h
        simp only [kernel,gammaPartial,rpow_def_of_pos T]
        apply (((((hasDerivAt_id' y).sub_const 1).const_mul (log t)).exp).const_mul (exp (-t))).congr_deriv
        ring)
    have pos : ∀ᶠ y in 𝓝 x, 0 < y := Ioi_mem_nhds (p.trans_le i.1)
    exact A.2.congr_of_eventuallyEq (pos.mono fun _ h => Gamma_eq_integral h)
  · exact continuousOn_of_dominated (fun x _ => M x)
      (fun x i => (ae_restrict_mem measurableSet_Ioi).mono fun t h => p235_l39 p (S x i) h)
      B ((ae_restrict_mem measurableSet_Ioi).mono fun t h => by
        have : 0 < t := h; unfold gammaPartial kernel; fun_prop (disch := positivity))

theorem exercise_6_5_6_k : StrictAntiOn Gamma (Ioc 0 1) ∧ StrictMonoOn Gamma (Ici 2) ∧
    Gamma 1 = 1 ∧ Gamma 2 = 1 ∧ Gamma (3/2) < 1 ∧ ∀ x > 0, 0 < Gamma x :=
  ⟨Gamma_strictAntiOn_Ioc,Gamma_strictMonoOn_Ici,Gamma_one,Gamma_two,Gamma_three_div_two_lt_one,
    fun _ h => Gamma_pos_of_pos h⟩

abbrev GammaPositiveDomain := @exercise_6_5_6_a
abbrev GammaParts := @p235_l14
abbrev GammaRecursion := @exercise_6_5_6_c
abbrev GammaPole := @exercise_6_5_6_b_zero
abbrev GammaGrowth := @exercise_6_5_6_b_top
abbrev GammaFactorial := @exercise_6_5_6_d
abbrev GammaShift := @exercise_6_5_6_e
abbrev GammaIntegralFailsAtNonpositive := @exercise_6_5_6_f_diverges
abbrev GammaStripExtension := @exercise_6_5_6_f
abbrev GaussianGamma := @exercise_6_5_6_g
abbrev HalfIntegerFailure := @exercise_6_5_6_h_counterexample
abbrev HalfIntegerFormula := @exercise_6_5_6_h_corrected
abbrev GammaUniformContinuity := @exercise_6_5_6_i
abbrev LogKernelEnvelope := @p235_l39
abbrev GammaUniformDerivative := @exercise_6_5_6_j
abbrev GammaSketch := @exercise_6_5_6_k

end
end Bridger.RealAnalysisConstructive.Chapter06
