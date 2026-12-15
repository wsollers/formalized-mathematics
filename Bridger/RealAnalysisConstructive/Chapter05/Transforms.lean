import Bridger.RealAnalysisConstructive.Chapter05.Decay
import Mathlib.MeasureTheory.Integral.DominatedConvergence

namespace Bridger.RealAnalysisConstructive.Chapter05
noncomputable section
open Set Filter Topology MeasureTheory Real Chapter04

variable {a b c L x k K : ℝ} {f h : ℝ → ℝ}

lemma startsOfIntegrable (o : a < b) (u : LocalUC f (Ioi a)) (t : IntegrableOn f (Ioi a)) :
    Starts f a b (∫ x in a..b, f x) := by
  have i : IntegrableOn f (uIcc a b) := by
    rw [uIcc_of_le o.le,integrableOn_Icc_iff_integrableOn_Ioc]
    exact t.mono_set Ioc_subset_Ioi_self
  have r := intervalIntegral.continuousOn_primitive_interval_left i a left_mem_uIcc
  apply (r.tendsto.mono_left (nhdsWithin_le_of_mem (show uIcc a b ∈ 𝓝[>] a by
    rw [uIcc_of_le o.le]; exact mem_of_superset (Ioc_mem_nhdsGT o) Ioc_subset_Icc_self))).congr'
  filter_upwards [Ioc_mem_nhdsGT o] with y j
  exact (areaEq j.2 (ucCont (u j.1 o))).symm

def kernel (x t : ℝ) := exp (-t)*t^(x-1)

def definition_5_3_25 (x L : ℝ) := 0 < x ∧ OpenRay (kernel x) 0 L
abbrev GammaValue := definition_5_3_25

theorem exercise_5_3_12_hint (x : ℝ) : ∀ᶠ t : ℝ in atTop, t^(x-1) < exp (t/2) :=
  p197_l50 _
abbrev GammaEventualBound := @exercise_5_3_12_hint

lemma gammaLocal (x : ℝ) : LocalUC (kernel x) (Ioi 0) :=
  localOfCont ordConnected_Ioi
    (continuousOn_id.neg.rexp.mul (continuousOn_id.rpow_const (fun t j => .inl (ne_of_gt j))))

theorem p200_l41 (x : ℝ) : AtRight (kernel x) 1 := by
  have c : Continuous (fun t : ℝ => exp (-(1/2)*t)) := by fun_prop
  have k := localOfCont (ordConnected_Ici (a := (1:ℝ))) c.continuousOn
  refine dominatedEventually (localRestrict (gammaLocal x) (fun _ j => mem_Ioi.mpr (zero_lt_one.trans_le j))) k ?_
    ⟨_,upperOfIntegrable k (integrableOn_exp_mul_Ioi (by norm_num) 1)⟩
  filter_upwards [exercise_5_3_12_hint x,eventually_gt_atTop 0] with t r p
  rw [kernel,abs_of_pos (mul_pos (exp_pos _) (rpow_pos_of_pos p _)),
    show -(1/2)*t = -t+t/2 by ring,exp_add]
  exact mul_le_mul_of_nonneg_left r.le (exp_pos _).le
abbrev GammaTailComparison := @p200_l41

theorem exercise_5_3_12 (p : 0 < x) : GammaValue x (Gamma x) := by
  have t : IntegrableOn (kernel x) (Ioi 0) := GammaIntegral_convergent p
  have r := t.mono_set (Ioi_subset_Ioi zero_le_one)
  have w := upperOfIntegrable (localRestrict (gammaLocal x)
    (show Ici 1 ⊆ Ioi (0:ℝ) from fun _ i => mem_Ioi.mpr (zero_lt_one.trans_le i))) r
  obtain ⟨Y,m⟩ := p200_l41 x
  refine ⟨p,gammaLocal x,1,one_pos,_,Y,startsOfIntegrable one_pos (gammaLocal x) t,m,?_⟩
  rw [tendsto_nhds_unique m w,Gamma_eq_integral p]
  exact (intervalIntegral.integral_interval_add_Ioi t r).symm
abbrev GammaConvergence := @exercise_5_3_12

def laplaceKernel (h : ℝ → ℝ) (x t : ℝ) := exp (-x*t)*h t
def definition_5_3_26 (h : ℝ → ℝ) (x L : ℝ) := OpenRay (laplaceKernel h x) 0 L
abbrev LaplaceValue := definition_5_3_26
abbrev p200_l42 := definition_5_3_26
abbrev TransformExerciseDefinition := @p200_l42

def p200_l47 (h : ℝ → ℝ) (k K : ℝ) :=
  0 < k ∧ 0 < K ∧ ∀ t > K, |h t| ≤ exp (k*t)
abbrev ExponentialBound := p200_l47

theorem exercise_5_3_13_a_corrected (u : LocalUC h (Ici 0))
    (v : ExponentialBound h k K) (o : k < x) :
    AtRight (fun t => |laplaceKernel h x t|) 0 ∧ AtRight (laplaceKernel h x) 0 := by
  have m : LocalUC (laplaceKernel h x) (Ici 0) :=
    fun _ i _ j => contUC (ContinuousOn.mul (by fun_prop) (ucCont (u i j)))
  have w := localOfCont (ordConnected_Ici (a := (0:ℝ)))
    (show ContinuousOn (fun t => exp ((k-x)*t)) (Ici 0) by fun_prop)
  have b : ∀ᶠ t in atTop, |laplaceKernel h x t| ≤ exp ((k-x)*t) := by
    filter_upwards [eventually_gt_atTop K] with t i
    rw [laplaceKernel,abs_mul,abs_of_pos (exp_pos _),
      show (k-x)*t = -x*t+k*t by ring,exp_add]
    exact mul_le_mul_of_nonneg_left (v.2.2 t i) (exp_pos _).le
  have a := dominatedEventually (localAbs m) w (by simpa only [abs_abs] using b)
    ⟨_,upperOfIntegrable w (integrableOn_exp_mul_Ioi (sub_neg.mpr o) _)⟩
  exact ⟨a,corollary_5_3_23_1_corrected m a⟩
abbrev LaplaceAbsoluteTail := @exercise_5_3_13_a_corrected

lemma rayFromClosed (u : LocalUC f (Ici 0)) (t : Upper f 0 L) : OpenRay f 0 L := by
  have k := u (mem_Ici.mpr le_rfl) (mem_Ici.mpr zero_le_one)
  have j := p193_l32 ordConnected_Icc k (left_mem_Icc.mpr zero_le_one) (Subset.refl _)
  have r : Starts f 0 1 (area f 0 1) := by
    have w := ((p156_l04.mp j).continuousOn 0 (left_mem_Icc.mpr zero_le_one)).tendsto
    have v : Icc (0:ℝ) 1 ∈ 𝓝[>] (0:ℝ) :=
      mem_of_superset (Ioc_mem_nhdsGT zero_lt_one) Ioc_subset_Icc_self
    have z := (w.mono_left (nhdsWithin_le_of_mem v)).const_sub (area f 0 1)
    simp only [Primitive,p193_l26,areaSelf,sub_zero] at z
    apply z.congr'
    filter_upwards [v] with x i
    linarith [p186_l103 i k]
  refine ⟨localRestrict u Ioi_subset_Ici_self,1,one_pos,_,_,r,
    shiftUpper ordConnected_Ici u (Ici_mem_atTop 0) (mem_Ici.mpr zero_le_one) (mem_Ici.mpr le_rfl) t,?_⟩
  rw [areaFlip f 0 1]; ring

theorem exercise_5_3_13_b (u : LocalUC h (Ici 0))
    (v : ExponentialBound h k K) (o : k < x) : ∃ L, LaplaceValue h x L := by
  obtain ⟨L,t⟩ := (exercise_5_3_13_a_corrected u v o).2
  exact ⟨_,rayFromClosed (fun _ i _ j => contUC
    (ContinuousOn.mul (by fun_prop) (ucCont (u i j)))) t⟩
abbrev LaplaceGuaranteedDomain := @exercise_5_3_13_b

theorem exercise_5_3_13_c (p : 0 < k) :
    ExponentialBound (fun _ => 1) k 1 ∧ ExponentialBound (fun t => exp (k*t)) k 1 ∧
    (∀ x : ℝ, LaplaceValue (fun _ => 0) x 0) ∧
    (∀ x ≤ k, ¬ ∃ L, LaplaceValue (fun t => exp (k*t)) x L) := by
  refine ⟨⟨p,one_pos,fun t i => by rw [abs_one]; exact one_le_exp (by nlinarith)⟩,
    ⟨p,one_pos,fun _ _ => le_of_eq (abs_of_pos (exp_pos _))⟩,?_,?_⟩
  · intro x
    change OpenRay (laplaceKernel (fun _ => 0) x) 0 0
    rw [show laplaceKernel (fun _ => 0) x = fun _ => 0 by funext t; simp [laplaceKernel]]
    exact rayFromClosed (fun _ _ _ _ => constantUC _ _) (by
      change Tendsto (fun b : ℝ => area (fun _ => 0) 0 b) atTop (𝓝 0)
      simpa only [areaConst,zero_mul] using (tendsto_const_nhds (f := (atTop : Filter ℝ)) (x := (0:ℝ))))
  · rintro x i ⟨_,u,b,o,_,_,_,t,_⟩
    apply not_tendsto_atTop_of_tendsto_nhds t
    apply tendsto_atTop_mono' _ _ (show Tendsto (fun t : ℝ => t-b) atTop atTop by
      rw [tendsto_atTop]; intro y; filter_upwards [eventually_ge_atTop (y+b)] with t j; linarith)
    filter_upwards [eventually_gt_atTop b] with t j
    rw [← exercise_5_1_4_one b t]
    apply areaMono j.le continuousOn_const (ucCont (u o (o.trans j)))
    intro y r
    rw [laplaceKernel,← exp_add]
    exact one_le_exp (by nlinarith [r.1])
abbrev LaplaceSharpExamples := @exercise_5_3_13_c

lemma poleDiverges (p : 0 < b) (k : 0 < c) (u : LocalUC f (Ioi 0))
    (h : ∀ t ∈ Ioc 0 b, c*invSq t ≤ f t) :
    Tendsto (fun t => area f t b) (𝓝[>] 0) atTop := by
  rw [tendsto_atTop]
  intro A
  filter_upwards [Ioo_mem_nhdsGT p,tendsto_inv_nhdsGT_zero.eventually
    (eventually_ge_atTop (A/c+1/b))] with t i j
  have z := areaMono (f := fun x => c*invSq x) i.2.le (continuousOn_const.mul (ucCont (invSqLocal i.1 (mem_Ici.mpr le_rfl) i.2.le)))
    (ucCont (u i.1 p)) (fun x r => h x ⟨i.1.trans_le r.1,r.2⟩)
  rw [areaScale i.2.le (ucCont (invSqLocal i.1 (mem_Ici.mpr le_rfl) i.2.le)),example_5_3_11 i.1 i.2] at z
  apply le_trans _ z
  rw [mul_comm c,← div_le_iff₀ k,one_div t]
  linarith

theorem p199_l55 : LocalUC invSq (Ici 1) ∧ (0:ℝ) ∈ Ici 0 ∧ (1:ℝ) ∈ Ici 0 ∧
    AtRight invSq 1 ∧ ¬ ∃ L, OpenRay invSq 0 L := by
  refine ⟨invSqLocal one_pos,mem_Ici.mpr le_rfl,mem_Ici.mpr zero_le_one,exercise_5_3_5,?_⟩
  rintro ⟨_,u,b,p,_,_,t,_⟩
  exact not_tendsto_atTop_of_tendsto_nhds t
    (poleDiverges p one_pos u (fun _ _ => by rw [one_mul]))
abbrev InvalidStartPole := @p199_l55

theorem exercise_5_3_13_a_counterexample :
    ExponentialBound invSq 1 1 ∧ ∀ x L, ¬ LaplaceValue invSq x L := by
  refine ⟨⟨one_pos,one_pos,fun t i => ?_⟩,?_⟩
  · rw [invSq,abs_of_nonneg (by positivity)]
    exact (div_le_one_of_le₀ (by nlinarith : 1 ≤ t^2) (sq_nonneg t)).trans (one_le_exp (by linarith))
  · rintro x L ⟨u,b,o,X,Y,t,_⟩
    apply not_tendsto_atTop_of_tendsto_nhds t
    refine poleDiverges o (exp_pos (-|x| * b)) u ?_
    intro y j
    apply mul_le_mul_of_nonneg_right _ (by unfold invSq; positivity)
    apply exp_le_exp.mpr
    nlinarith [mul_le_mul_of_nonneg_left j.2 (abs_nonneg x),
      mul_le_mul_of_nonneg_right (le_abs_self x) j.1.le]
abbrev ExponentialTailWithPole := @exercise_5_3_13_a_counterexample

theorem exercise_5_3_6_hint : ∀ᶠ t : ℝ in atTop, exp (-t) < invSq t := by
  filter_upwards [p197_l50 2,eventually_gt_atTop 0] with t h p
  rw [exp_neg,invSq,← one_div]
  apply one_div_lt_one_div_of_lt (sq_pos_of_pos p)
  simpa only [rpow_two] using h.trans (exp_lt_exp.mpr (show t/2 < t by linarith))
abbrev ExponentialBelowSquare := @exercise_5_3_6_hint

theorem exercise_5_3_6 (c : ℝ) : AtRight (fun t => exp (-t)) (-c) := by
  have u := localOfCont ordConnected_univ (show ContinuousOn (fun t : ℝ => exp (-t)) univ by fun_prop)
  have k := dominatedEventually (localRestrict u (subset_univ (Ici 1))) (invSqLocal one_pos)
    (exercise_5_3_6_hint.mono fun x t => by rw [abs_of_pos (exp_pos _)]; exact t.le)
    exercise_5_3_5
  obtain ⟨L,t⟩ := k
  exact ⟨_,shiftUpper ordConnected_univ u univ_mem (mem_univ (-c)) (mem_univ 1) t⟩
abbrev ExponentialRightIntegral := @exercise_5_3_6

end
end Bridger.RealAnalysisConstructive.Chapter05
