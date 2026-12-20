import Lebl.BasicAnalysis2.Chapter11.FourierExercises
import Lebl.BasicAnalysis2.Chapter11.Operators
import Lebl.BasicAnalysis2.Chapter11.Approximation
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Complex.Cardinality
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

noncomputable section
namespace Lebl.BasicAnalysis2.Chapter11
open Filter Set Metric MeasureTheory
open scoped Topology Real

def harmonic (n : ℕ) (t : ℝ) := Real.sin (n*Turn*t)
private theorem cosineMean (n : ℤ) (h : n ≠ 0) :
    (∫ t in (0:ℝ)..1, Real.cos (n*Turn*t)) = 0 := by
  have q : (n:ℝ)*Turn ≠ 0 := mul_ne_zero (by exact_mod_cast h) (by unfold Turn; positivity)
  apply mul_left_cancel₀ q
  rw [mul_zero,intervalIntegral.mul_integral_comp_mul_left,integral_cos]
  simpa [Turn] using Real.sin_add_int_mul_two_pi 0 n
private theorem sineProduct (n m : ℕ) (p : 0 < n) (q : n ≤ m) :
    (∫ t in (0:ℝ)..1, harmonic n t*harmonic m t) = if n = m then 1/2 else 0 := by
  let u := fun i : ℤ => fun t : ℝ => Real.cos (i*Turn*t)
  have c (i) : Continuous (u i) := by unfold u; fun_prop
  have e (t) : harmonic n t*harmonic m t = (u (m-n) t-u (m+n) t)/2 := by
    simp only [harmonic,u,Int.cast_sub,Int.cast_add,Int.cast_natCast,sub_mul,add_mul,
      Real.cos_sub,Real.cos_add]; ring
  simp_rw [e]
  rw [intervalIntegral.integral_div,intervalIntegral.integral_sub
    ((c _).intervalIntegrable _ _) ((c _).intervalIntegrable _ _),
    show (∫ t in (0:ℝ)..1, u (m+n) t) = 0 from cosineMean _ (by omega)]
  by_cases h : n = m
  · simp [h,u]
  rw [show (∫ t in (0:ℝ)..1, u (m-n) t) = 0 from cosineMean _ (by omega)]
  simp [h]

theorem example_11_6_2 : (∀ n, Continuous (harmonic n)) ∧ CommonBound harmonic ∧
    ¬ ∃ s : ℕ → ℕ, StrictMono s ∧ ∃ f : ℝ → ℝ,
      ∀ x ∈ Icc (0:ℝ) 1, Tendsto (fun n => harmonic (s n) x) atTop (𝓝 (f x)) := by
  have b (i y) : |harmonic i y| ≤ 1 := Real.abs_sin_le_one _
  refine ⟨by intro n; unfold harmonic; fun_prop,⟨1,b⟩,?_⟩
  rintro ⟨s,hs,f,h⟩
  let V := fun n t => (harmonic (s n) t-harmonic (s (n+1)) t)^2
  have t : Tendsto (fun n => ∫ x in (0:ℝ)..1, V n x) atTop (𝓝 (∫ _x in (0:ℝ)..1, (0:ℝ))) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => 4)
      (Eventually.of_forall fun n => Continuous.aestronglyMeasurable (by unfold V harmonic; fun_prop))
      (Eventually.of_forall fun n => Eventually.of_forall fun x _ => ?_)
      intervalIntegrable_const (Eventually.of_forall fun x hx => ?_)
    · have k := (abs_sub _ _).trans (add_le_add (b (s n) x) (b (s (n+1)) x))
      unfold V
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
      have a := pow_le_pow_left₀ (abs_nonneg _) k 2
      rw [sq_abs] at a
      norm_num at a
      exact a
    rw [uIoc_of_le zero_le_one] at hx
    have a := h x (Ioc_subset_Icc_self hx)
    simpa [V,Function.comp_def] using (a.sub (a.comp (tendsto_add_atTop_nat 1))).pow 2
  have e : (fun n => ∫ x in (0:ℝ)..1, V n x) =ᶠ[atTop] fun _ => 1 := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    have a : 0 < s n := hn.trans_le (hs.id_le _)
    have d := hs (Nat.lt_succ_self n)
    have w (x) : V n x = harmonic (s n) x*harmonic (s n) x +
        harmonic (s (n+1)) x*harmonic (s (n+1)) x - 2*(harmonic (s n) x*harmonic (s (n+1)) x) := by
      unfold V; ring
    simp_rw [w]
    rw [intervalIntegral.integral_sub,intervalIntegral.integral_add,intervalIntegral.integral_const_mul,
      sineProduct _ _ a le_rfl,sineProduct _ _ (a.trans d) le_rfl,sineProduct _ _ a d.le]
    · norm_num [d.ne]
    all_goals apply Continuous.intervalIntegrable; unfold harmonic; fun_prop
  have u := tendsto_nhds_unique (t.congr' e) tendsto_const_nhds
  norm_num at u
abbrev SinesDefeatPointwiseExtraction := example_11_6_2 -- 172:32-35 Distinct positive frequencies have unit squared distance, contradicting dominated convergence for adjacent terms of any pointwise convergent subsequence.

open Cardinal in
theorem remark_11_7_3_counterexample : #(Icc (0:ℝ) 0 → ℂ) = 𝔠 := by
  rw [Icc_self,mk_arrow,mk_singleton,mk_complex,lift_id,lift_id,power_one]
abbrev SingletonFunctionCardinality := remark_11_7_3_counterexample -- 182:100-104 On a point interval all complex functions are specified by just one value.

open Cardinal in
theorem remark_11_7_3_corrected {a b : ℝ} (h : a < b) :
    #(C(Icc a b,ℂ)) = 𝔠 ∧ #(Icc a b → ℂ) = 2^𝔠 ∧ 𝔠 < #(Icc a b → ℂ) := by
  let x : Icc a b := ⟨a,le_rfl,h.le⟩
  letI : Nonempty (Icc a b) := ⟨x⟩
  obtain ⟨s,hs⟩ := TopologicalSpace.exists_dense_seq (Icc a b)
  have k : Function.Injective (fun f : C(Icc a b,ℂ) => (⇑f) ∘ s) :=
    fun f g e => DFunLike.coe_injective (hs.equalizer f.continuous g.continuous e)
  have j : Function.Injective (ContinuousMap.const (Icc a b) : ℂ → C(Icc a b,ℂ)) :=
    fun z w e => congrArg (fun f => f x) e
  have l : #(Icc a b → ℂ) = 2^𝔠 := by
    rw [mk_arrow,mk_Icc_real h,mk_complex,lift_id]
    conv_lhs => lhs; rw [← two_power_aleph0]
    rw [← power_mul,aleph0_mul_continuum]
  refine ⟨le_antisymm ?_ ?_,l,by rw [l]; exact cantor _⟩
  · simpa [mk_arrow,mk_complex,continuum_power_aleph0] using mk_le_of_injective k
  simpa [mk_complex] using mk_le_of_injective j
abbrev CardinalityOfCurves := @remark_11_7_3_corrected -- 182:100-104 On a nondegenerate interval, constants and restriction to a dense sequence squeeze the continuous maps to continuum cardinality, below all maps.

private def rounded (n : ℕ) (t : ℝ) := Real.sqrt ((t-1/2)^2 + precision n ^ 2)
private theorem radius (n : ℕ) (t : ℝ) : 0 < rounded n t :=
  Real.sqrt_pos.2 (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos (sharp n)))
private theorem approximation (n : ℕ) (t : ℝ) :
    |t-1/2| ≤ rounded n t ∧ rounded n t ≤ |t-1/2| + precision n := by
  have e : rounded n t ^ 2 = (t-1/2)^2 + precision n ^ 2 :=
    Real.sq_sqrt (by positivity)
  constructor <;> nlinarith [radius n t,sq_abs (t-1/2),sharp n,sq_nonneg (precision n),
    abs_nonneg (t-1/2),mul_nonneg (abs_nonneg (t-1/2)) (sharp n).le]
private def ramp (n : ℕ) : Curves :=
  ⟨fun x => (((x.val-1/2)/rounded n x:ℝ):ℂ),by
    apply Complex.continuous_ofReal.comp
    exact (continuous_subtype_val.sub continuous_const).div
      (by unfold rounded; fun_prop) (fun t => (radius n t).ne')⟩
private def corner : Curves := ⟨fun x => ((|x.val-1/2|-|(0:ℝ)-1/2|:ℝ):ℂ),by fun_prop⟩

theorem exercise_11_6_4_b : ¬ IsClosed (Volterra '' closedBall (0:Curves) 1) ∧
    IsCompact (closure (Volterra '' closedBall (0:Curves) 1)) := by
  have q (n) : ramp n ∈ closedBall (0:Curves) 1 := by
    rw [mem_closedBall,dist_zero_right,ContinuousMap.norm_le _ zero_le_one]
    intro x
    change ‖(((x.val-1/2)/rounded n x:ℝ):ℂ)‖ ≤ 1
    rw [Complex.norm_real,Real.norm_eq_abs]
    simpa [abs_div,abs_of_pos (radius n x),div_le_one (radius n x)] using
      (approximation n x).1
  have v (n) (x : Segment) : Volterra (ramp n) x = ((rounded n x-rounded n 0:ℝ):ℂ) := by
    let d := fun t : ℝ => ((t-1/2)/rounded n t:ℝ)
    have c : Continuous d := (continuous_id.sub continuous_const).div
      (by unfold rounded; fun_prop) (fun t => (radius n t).ne')
    have e (t : ℝ) : HasDerivAt (rounded n) (d t) t := by
      convert! (((((hasDerivAt_id' t).sub_const (1/2)).pow 2).add_const (precision n^2)).sqrt
        (by simp only [Pi.pow_apply]; have := sharp n; positivity)) using 1
      simp only [d,rounded,Pi.pow_apply]; field_simp <;> ring
    change (∫ t in (0:ℝ)..x.val, pad (ramp n) t) = _
    rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => e t)
      (c.intervalIntegrable 0 x.val),← intervalIntegral.integral_ofReal]
    apply intervalIntegral.integral_congr_Ioo_of_le x.property.1
    intro t ht
    have k : t ∈ Icc (0:ℝ) 1 := ⟨ht.1.le,ht.2.le.trans x.property.2⟩
    simp [pad,ramp,clamp,Set.projIcc_of_mem _ k,d]
  have l : Tendsto (fun n => Volterra (ramp n)) atTop (𝓝 corner) := by
    rw [ContinuousMap.tendsto_iff_tendstoUniformly,Metric.tendstoUniformly_iff]
    intro ε e
    filter_upwards [fade.eventually (gt_mem_nhds e)] with n hn x
    rw [v,dist_eq_norm]
    change ‖((|x.val-1/2|-|(0:ℝ)-1/2|:ℝ):ℂ)-_‖ < ε
    rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_lt]
    constructor <;> linarith [(approximation n x).1,(approximation n x).2,
      (approximation n 0).1,(approximation n 0).2]
  constructor
  · intro closed
    obtain ⟨f,_,hf⟩ := closed.mem_of_tendsto l (Eventually.of_forall fun n =>
      mem_image_of_mem Volterra (q n))
    let H := fun t => ∫ y in (0:ℝ)..t, pad f y
    have d : DifferentiableAt ℝ H (0+1/2) :=
      (intervalIntegral.integral_hasDerivAt_right ((padCont f).intervalIntegrable _ _)
        (padCont f).aestronglyMeasurable.stronglyMeasurableAtFilter
        (padCont f).continuousAt).differentiableAt
    have w : (abs : ℝ → ℝ) =ᶠ[𝓝 0] fun t => (H (t+1/2)).re + |(0:ℝ)-1/2| := by
      filter_upwards [Ioo_mem_nhds (by norm_num : -(1/2:ℝ) < 0) (by norm_num : (0:ℝ) < 1/2)]
        with t ht
      let x : Segment := ⟨t+1/2,by constructor <;> linarith [ht.1,ht.2]⟩
      have j : H (t+1/2) = corner x := congrArg (fun u : Curves => u x) hf
      rw [j]; simp [corner,x]
    exact not_differentiableAt_abs_zero (w.differentiableAt_iff.mpr
      ((Complex.reCLM.differentiableAt.comp 0 (d.comp 0 (differentiableAt_id.add_const _))).add_const _))
  have s : Volterra '' closedBall (0:Curves) 1 ⊆
      (fun g : Curves => (2:ℂ) • g) '' closure (Volterra '' ball 0 1) := by
    rintro _ ⟨f,hf,rfl⟩
    rw [mem_closedBall,dist_zero_right] at hf
    refine ⟨Volterra ((1/2:ℂ) • f),subset_closure (mem_image_of_mem _ ?_),?_⟩
    · rw [mem_ball,dist_zero_right,norm_smul]; norm_num; linarith
    dsimp only
    rw [(p177_l12 f f _).2,smul_smul]; norm_num
  have k := exercise_11_6_4_a.image (show Continuous (fun g : Curves => (2:ℂ) • g) by fun_prop)
  exact k.of_isClosed_subset isClosed_closure (closure_minimal s k.isClosed)
abbrev NonclosedVolterraImage := exercise_11_6_4_b -- 177:17-19 Rounded absolute values have velocities in the closed unit ball and converge after anchoring to a nondifferentiable corner.

end Lebl.BasicAnalysis2.Chapter11
