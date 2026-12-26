import Lebl.GuideToCultivatingComplexAnalysis.Chapter07.Traces
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence

noncomputable section
namespace Lebl.GuideToCultivatingComplexAnalysis.Chapter07
open Set Filter MeasureTheory
open scoped Topology

def p176_l45 (q : ℕ → ℝ) (x : ℝ) := ∫ t in (0:ℝ)..x, JumpSeries q t
abbrev JumpPrimitive := p176_l45

/-- The primitive in Exercise 7.2.10(b) agrees on every initial
interval with the Guide's Riemann area. Compare the two integrals
between the same lower and upper step functions. -/
theorem p176_l47 (q : ℕ → ℝ) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    Chapter01.Riemann.area (JumpSeries q) 0 x = JumpPrimitive q x := by
  have increasing := (exercise_7_2_10_a q).1
  have riemann := monotoneRiemannIntegrable increasing hx.1
  exact Chapter01.Riemann.area_eq_intervalIntegral riemann increasing.intervalIntegrable
abbrev RiemannJumpPrimitive := @p176_l47

private lemma gap (q : ℕ → ℝ) (n : ℕ) {x : ℝ} (h : x < q n) :
    1/2/2^n ≤ JumpSeries q (q n) - JumpSeries q x := by
  have t (i : ℕ) : stepTerm q x i ≤ stepTerm q (q n) i := by
    unfold stepTerm
    by_cases k : q i ≤ x
    · simp [k,k.trans h.le]
    rw [if_neg k]; split <;> positivity
  have l := ((stepSum q (q n)).sub (stepSum q x)).le_tsum n
    (fun i _ => sub_nonneg.mpr (t i))
  rw [(stepSum q (q n)).tsum_sub (stepSum q x)] at l
  simpa [stepTerm,h.not_ge,JumpSeries,p176_l41] using l

private lemma corners (q : ℕ → ℝ) (n : ℕ) : ¬DifferentiableAt ℝ (JumpPrimitive q) (q n) := by
  intro d
  have m := (exercise_7_2_10_a q).1
  have t (a b : ℝ) : IntervalIntegrable (JumpSeries q) volume a b := m.intervalIntegrable
  obtain ⟨l,r⟩ := hasDerivAt_iff_tendsto_slope_left_right.mp d.hasDerivAt
  have A : deriv (JumpPrimitive q) (q n) ≤ JumpSeries q (q n) - 1/2/2^n := by
    apply le_of_tendsto l
    filter_upwards [self_mem_nhdsWithin] with x hx
    have k : x < q n := hx
    rw [_root_.slope_comm,slope_def_field,div_le_iff₀ (sub_pos.mpr k)]
    unfold JumpPrimitive p176_l45
    rw [intervalIntegral.integral_interval_sub_left (t _ _) (t _ _),mul_comm]
    simpa only [intervalIntegral.integral_const,smul_eq_mul] using
      intervalIntegral.integral_mono_on_of_le_Ioo k.le (t _ _)
        (intervalIntegrable_const (c := JumpSeries q (q n) - 1/2/2^n))
        (fun y hy => by linarith [gap q n hy.2])
  have B : JumpSeries q (q n) ≤ deriv (JumpPrimitive q) (q n) := by
    apply ge_of_tendsto r
    filter_upwards [self_mem_nhdsWithin] with x hx
    have k : q n < x := hx
    rw [slope_def_field,le_div_iff₀ (sub_pos.mpr k)]
    unfold JumpPrimitive p176_l45
    rw [intervalIntegral.integral_interval_sub_left (t _ _) (t _ _),mul_comm]
    simpa only [intervalIntegral.integral_const,smul_eq_mul] using
      intervalIntegral.integral_mono_on k.le (intervalIntegrable_const (c := JumpSeries q (q n)))
        (t _ _) (fun y hy => m hy.1)
  linarith [show (0:ℝ) < 1/2/2^n by positivity]

private def wave (t : ℝ) := (Real.sin t + 2)/4

private lemma waveDense (q : ℕ → ℝ)
    (e : ∀ a : ℚ, (a:ℝ) ∈ Icc (0:ℝ) 1 → ∃ n, q n = a) :
    Dense {t | ¬DifferentiableAt ℝ (JumpPrimitive q ∘ wave) t} := by
  intro x
  apply mem_closure_iff_nhds.mpr
  intro U hU
  obtain ⟨z,hz,k⟩ : ∃ z ∈ interior U, Real.cos z ≠ 0 := by
    by_contra! h
    have t : Real.cos =ᶠ[𝓝 x] fun _ => 0 :=
      (isOpen_interior.eventually_mem (mem_interior_iff_mem_nhds.mpr hU)).mono h
    have s := (Real.hasDerivAt_cos x).unique ((hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq t)
    have l := Real.sin_sq_add_cos_sq x
    rw [h _ (mem_interior_iff_mem_nhds.mpr hU),neg_eq_zero.mp s] at l
    norm_num at l
  have D (t) : HasStrictDerivAt wave (Real.cos t/4) t :=
    ((Real.hasStrictDerivAt_sin t).add_const 2).div_const 4
  have a : 0 < wave z := by unfold wave; linarith [Real.neg_one_le_sin z]
  have b : wave z < 1 := by unfold wave; linarith [Real.sin_le_one z]
  have t : ∀ᶠ y in 𝓝 (wave z), ∃ u ∈ U, Real.cos u ≠ 0 ∧ wave u = y := by
    rw [← (D z).map_nhds_eq (div_ne_zero k (by norm_num)),eventually_map]
    filter_upwards [mem_interior_iff_mem_nhds.mp hz,Real.continuous_cos.continuousAt.eventually_ne k]
      with u hu l
    exact ⟨u,hu,l,rfl⟩
  obtain ⟨δ,d,j⟩ := Metric.mem_nhds_iff.mp t
  obtain ⟨y,v,w⟩ := exists_rat_btwn (lt_min b (lt_add_of_pos_right (wave z) d))
  obtain ⟨n,en⟩ := e y ⟨(a.trans v).le,(lt_min_iff.mp w).1.le⟩
  obtain ⟨u,hu,c,eu⟩ := j (show (y:ℝ) ∈ Metric.ball (wave z) δ by
    rw [Metric.mem_ball,Real.dist_eq,abs_of_pos (sub_pos.mpr v)]
    linarith [(lt_min_iff.mp w).2])
  refine ⟨u,hu,fun H => corners q n ?_⟩
  rw [en,← eu]
  have N := div_ne_zero c (by norm_num : (4:ℝ) ≠ 0)
  have J := (D u).to_localInverse N
  have I := ((D u).eventually_left_inverse N).self_of_nhds
  have L : DifferentiableAt ℝ (JumpPrimitive q ∘ wave)
      ((D u).localInverse wave _ _ N (wave u)) := by rwa [I]
  apply (L.comp (wave u) J.hasDerivAt.differentiableAt).congr_of_eventuallyEq
  filter_upwards [(D u).eventually_right_inverse N] with v hv
  simp only [Function.comp_apply,hv]

theorem exercise_7_2_10_b (q : ℕ → ℝ)
    (e : ∀ a : ℚ, (a:ℝ) ∈ Icc (0:ℝ) 1 → ∃ n, q n = a) :
    StrictMonoOn (JumpPrimitive q) (Icc 0 1) ∧ Continuous (JumpPrimitive q) ∧
    Icc (0:ℝ) 1 ⊆ closure {x | ¬DifferentiableAt ℝ (JumpPrimitive q) x} ∧
    ∃ ψ : ℝ → ℝ, Function.Periodic ψ (2*Real.pi) ∧ Continuous ψ ∧
      Dense {x | ¬DifferentiableAt ℝ ψ x} := by
  have m := (exercise_7_2_10_a q).1
  have t (a b : ℝ) : IntervalIntegrable (JumpSeries q) volume a b := m.intervalIntegrable
  have k : Continuous (JumpPrimitive q) := intervalIntegral.continuous_primitive t 0
  refine ⟨?_,k,?_,JumpPrimitive q ∘ wave,fun x => by simp [wave,Real.sin_add_two_pi],
    k.comp (by unfold wave; fun_prop),waveDense q e⟩
  · intro x hx y _ h
    obtain ⟨n,j⟩ := e 0 (by simp)
    have l : 0 < JumpSeries q x := by
      have b := (stepSum q x).le_tsum n (fun i _ => by unfold stepTerm; split <;> positivity)
      have p : q n ≤ x := by simpa [j] using hx.1
      exact lt_of_lt_of_le (by rw [stepTerm,if_pos p]; positivity) b
    apply sub_pos.mp
    unfold JumpPrimitive p176_l45
    rw [intervalIntegral.integral_interval_sub_left (t _ _) (t _ _)]
    apply lt_of_lt_of_le _ (intervalIntegral.integral_mono_on h.le
      (intervalIntegrable_const (c := JumpSeries q x)) (t _ _) (fun z hz => m hz.1))
    rw [intervalIntegral.integral_const,smul_eq_mul]
    exact mul_pos (sub_pos.mpr h) l
  intro x hx
  apply Metric.mem_closure_iff.mpr
  intro ε h
  obtain ⟨a,l,r⟩ := exists_rat_btwn (show max 0 (x-ε) < min 1 (x+ε) by
    rw [max_lt_iff,lt_min_iff,lt_min_iff]; constructor <;> constructor <;> linarith [hx.1,hx.2])
  obtain ⟨n,j⟩ := e a ⟨(max_lt_iff.mp l).1.le,(lt_min_iff.mp r).1.le⟩
  refine ⟨q n,corners q n,?_⟩
  rw [j,Real.dist_eq,abs_lt]
  constructor <;> linarith [(max_lt_iff.mp l).2,(lt_min_iff.mp r).2]
abbrev PeriodicDenseCorners := @exercise_7_2_10_b

end Lebl.GuideToCultivatingComplexAnalysis.Chapter07
