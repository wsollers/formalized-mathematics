import Bridger.RealAnalysisConstructive.Chapter08.Coordinates
import Bridger.RealAnalysisConstructive.Chapter07.Uniform
import Mathlib.Analysis.SpecialFunctions.Exponential

namespace Bridger.RealAnalysisConstructive.Chapter08
noncomputable section
open Complex Filter Topology Finset Chapter07

theorem proposition_8_1_4_1 {z : ℕ → ℂ} {x : ℂ} :
    Tendsto z atTop (𝓝 x) ↔ Tendsto (fun n => (z n).re) atTop (𝓝 x.re) ∧
    Tendsto (fun n => (z n).im) atTop (𝓝 x.im) := by
  refine ⟨fun h => ⟨(continuous_re.tendsto x).comp h,(continuous_im.tendsto x).comp h⟩,?_⟩
  rintro ⟨r,i⟩
  simpa only [Function.comp_def,re_add_im] using
    ((continuous_ofReal.tendsto _).comp r).add (((continuous_ofReal.tendsto _).comp i).mul_const I)

theorem proposition_8_1_4_2 (z : ℕ → ℂ) : CauchySeq z ↔
    CauchySeq (fun n => (z n).re) ∧ CauchySeq (fun n => (z n).im) := by
  simp only [Metric.cauchySeq_iff,dist_eq_norm,Real.norm_eq_abs]
  constructor
  · intro h
    constructor <;> intro e p <;> obtain ⟨N,w⟩ := h e p <;> refine ⟨N,fun i u j v => ?_⟩
    · exact (lemma_8_1_3_1 (w i u j v)).1
    exact (lemma_8_1_3_1 (w i u j v)).2
  rintro ⟨h,k⟩ e p
  obtain ⟨N,r⟩ := h (1/2*e) (by positivity)
  obtain ⟨M,s⟩ := k (1/2*e) (by positivity)
  refine ⟨max N M,fun i u j v => ?_⟩
  exact lemma_8_1_3_2 (a := 1/2) (b := 1/2) (by norm_num) (by norm_num) (by norm_num)
    (r i (le_max_left .. |>.trans u) j (le_max_left .. |>.trans v))
    (s i (le_max_right .. |>.trans u) j (le_max_right .. |>.trans v))

def orderedZ (z : ℕ → ℂ) (x : ℂ) := Tendsto (fun n => ∑ k ∈ range n, z k) atTop (𝓝 x)
theorem proposition_8_1_4_3 (z : ℕ → ℂ) (x : ℂ) : orderedZ z x ↔
    Tendsto (fun n => ∑ k ∈ range n, (z k).re) atTop (𝓝 x.re) ∧
    Tendsto (fun n => ∑ k ∈ range n, (z k).im) atTop (𝓝 x.im) := by
  unfold orderedZ; rw [proposition_8_1_4_1]; simp

def p294_l25 (z : ℕ → ℂ) := Summable fun n => ‖z n‖
theorem proposition_8_1_4_3_abs (z : ℕ → ℂ) : p294_l25 z ↔
    Summable (fun n => |(z n).re|) ∧ Summable (fun n => |(z n).im|) :=
  ⟨fun h => ⟨Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun _ => abs_re_le_norm _) h,
    Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun _ => abs_im_le_norm _) h⟩,
    fun h => Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun _ => norm_le_abs_re_add_abs_im _) (h.1.add h.2)⟩

lemma boundedTerms {z : ℕ → ℂ} {x : ℂ} (h : orderedZ z x) :
    ∃ M : ℝ, ∀ k, ‖z k‖ ≤ M := by
  unfold orderedZ at h
  have t := (h.comp (tendsto_add_atTop_nat 1)).sub h
  simp only [Function.comp_def,sum_range_succ,add_sub_cancel_left,sub_self] at t
  obtain ⟨M,w⟩ := t.norm.isBoundedUnder_le.bddAbove_range
  exact ⟨M,fun k => w (Set.mem_range_self k)⟩

theorem proposition_8_1_4_4 {s : ℕ → ℂ} {x L : ℂ} {r : ℝ}
    (h : orderedZ (fun k => s k*x^k) L) (p : 0 ≤ r) (q : r < ‖x‖) :
    ∃ M : ℝ, ∀ y : ℂ, ‖y‖ ≤ r → (∀ k, ‖s k*y^k‖ ≤ M*(r/‖x‖)^k) ∧
      p294_l25 (fun k => s k*y^k) ∧ ∃ a, orderedZ (fun k => s k*y^k) a := by
  obtain ⟨M,m⟩ := boundedTerms h
  have w := p.trans_lt q
  refine ⟨M,fun y i => ?_⟩
  have d (k : ℕ) : ‖s k*y^k‖ ≤ M*(r/‖x‖)^k := by
    calc
      _ ≤ ‖s k‖*r^k := by rw [norm_mul,norm_pow]; gcongr
      _ = ‖s k*x^k‖*(r/‖x‖)^k := by rw [norm_mul,norm_pow,div_pow]; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (m k) (by positivity)
  have a : Summable (fun k => ‖s k*y^k‖) := Summable.of_nonneg_of_le
    (fun _ => norm_nonneg _) d ((summable_geometric_of_lt_one (by positivity)
      ((div_lt_one w).mpr q)).mul_left M)
  exact ⟨d,a,_,a.of_norm.hasSum.tendsto_sum_nat⟩

def expTerm (z : ℂ) (k : ℕ) := z^k/k.factorial
theorem theorem_8_1_5_abs (z : ℂ) : HasSum (expTerm z) (exp z) ∧ p294_l25 (expTerm z) := by
  rw [Complex.exp_eq_exp_ℂ]
  exact ⟨NormedSpace.expSeries_div_hasSum_exp z,NormedSpace.norm_expSeries_div_summable z⟩

theorem p294_l37 (z : ℂ) {M N : ℕ} (h : M < N) :
    ‖(∑ k ∈ range (N+1), expTerm z k) - ∑ k ∈ range (M+1), expTerm z k‖ ≤
      ∑ k ∈ Ico (M+1) (N+1), ‖z‖^k/k.factorial := by
  rw [← sum_Ico_eq_sub _ (by omega : M+1 ≤ N+1)]
  apply (norm_sum_le ..).trans
  simp [expTerm,norm_div,norm_pow]

theorem p294_l62 {z : ℂ} {R : ℝ} {n : ℕ} (i : ‖z‖ ≤ R) (h : 2*R ≤ (n.succ:ℝ)) :
    ‖exp z-∑ k ∈ range n, expTerm z k‖ ≤ R^n/n.factorial*2 := by
  apply (Complex.exp_bound' (x := z) (n := n) ((div_le_iff₀ (by positivity)).mpr
    (by linarith))).trans
  gcongr

theorem theorem_8_1_5 (R : ℝ) :
    TendstoUniformlyOn (fun n z => ∑ k ∈ range n, expTerm z k) exp atTop {z : ℂ | ‖z‖ ≤ R} := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro e p
  have t := (FloorSemiring.tendsto_pow_div_factorial_atTop R).mul_const 2
  rw [zero_mul] at t
  filter_upwards [t.eventually (gt_mem_nhds p),tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (2*R))] with n j k z i
  rw [dist_eq_norm]
  exact (p294_l62 i (by push_cast; linarith)).trans_lt j

abbrev exercise_8_1_2 := @proposition_8_1_4_1

theorem exercise_8_1_3 (u : ℕ → ℝ → ℂ) (f : ℝ → ℂ) (J : Set ℝ) :
    TendstoUniformlyOn (fun n x => ∑ j ∈ range n, u j x) f atTop J ↔
    U (fun n x => ∑ j ∈ range n, (u j x).re) (fun x => (f x).re) J ∧
    U (fun n x => ∑ j ∈ range n, (u j x).im) (fun x => (f x).im) J := by
  rw [uniform_iff,uniform_iff]
  simp only [Metric.tendstoUniformlyOn_iff,dist_eq_norm,Real.norm_eq_abs]
  constructor
  · intro h
    constructor <;> intro e p <;> filter_upwards [h e p] with n m x i
    · simpa using (lemma_8_1_3_1 (m x i)).1
    simpa using (lemma_8_1_3_1 (m x i)).2
  rintro ⟨r,s⟩ e p
  filter_upwards [r (1/2*e) (by positivity),s (1/2*e) (by positivity)] with n a b x i
  exact lemma_8_1_3_2 (a := 1/2) (b := 1/2) (by norm_num) (by norm_num) (by norm_num)
    (by simpa using a x i) (by simpa using b x i)

theorem p295_l16 (a z : ℂ) (h : ‖z‖ < 1) : HasSum (fun n : ℕ => a*z^n) (a/(1-z)) := by
  simpa [div_eq_mul_inv] using (hasSum_geometric_of_norm_lt_one h).mul_left a

theorem exercise_8_1_4_corrected (a : ℂ) {R : ℝ} (p : 0 ≤ R) (q : R < 1) :
    TendstoUniformlyOn (fun n z => ∑ k ∈ range n, a*z^k) (fun z => a/(1-z)) atTop
      {z : ℂ | ‖z‖ ≤ R} := by
  have t := tendstoUniformlyOn_tsum_nat (f := fun k z => a*z^k) (s := {z : ℂ | ‖z‖ ≤ R})
    ((summable_geometric_of_lt_one p q).mul_left ‖a‖) fun k z i => by
      rw [norm_mul,norm_pow]; exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg z) i k) (norm_nonneg a)
  rw [Metric.tendstoUniformlyOn_iff] at t ⊢
  intro e h; filter_upwards [t e h] with n m z i
  simpa [(p295_l16 a z (lt_of_le_of_lt i q)).tsum_eq] using m z i

theorem p295_l20 (a : ℂ) {R : ℝ} (p : 0 ≤ R) (q : R < 1) :
    TendstoUniformlyOn (fun n (x : ℝ) => ∑ k ∈ range n, a*(x:ℂ)^k)
      (fun x => a/(1-(x:ℂ))) atTop (Set.Icc (-R) R) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro e h
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp (exercise_8_1_4_corrected a p q) e h] with n m x i
  exact m x (by simpa [Set.mem_setOf_eq,Real.norm_eq_abs] using abs_le.mpr i)

theorem exercise_8_1_4_counterexample :
    (∀ z : ℂ, ‖z‖ < 1 → HasSum (fun k : ℕ => (1:ℂ)*z^k) (1/(1-z))) ∧
    ¬ TendstoUniformlyOn (fun n z => ∑ k ∈ range n, (1:ℂ)*z^k)
      (fun z => 1/(1-z)) atTop {z : ℂ | ‖z‖ < 1} := by
  refine ⟨p295_l16 1,fun t => ?_⟩
  obtain ⟨N,w⟩ := eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp t (1/4) (by norm_num))
  have k : (1:ℝ)^N ≤ 1/2 := by
    apply le_of_tendsto ((continuousAt_id.pow N).continuousWithinAt (s := Set.Iio (1:ℝ)))
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds one_pos)] with x i p
    have r : ‖(x:ℂ)‖ < 1 := by simpa [Real.norm_eq_abs,abs_of_pos p] using (show x < 1 from i)
    have d := dist_triangle_left (∑ j ∈ range (N+1), (1:ℂ)*(x:ℂ)^j)
      (∑ j ∈ range N, (1:ℂ)*(x:ℂ)^j) (1/(1-(x:ℂ)))
    have b := d.trans (add_le_add (w _ (Nat.le_succ N) _ r).le (w N le_rfl _ r).le)
    rw [dist_eq_norm,sum_range_succ,add_sub_cancel_left,one_mul,norm_pow,norm_real,Real.norm_eq_abs,
      abs_of_pos p] at b
    change x^N ≤ 1/2
    linarith
  norm_num at k

abbrev ComplexSequenceLimit := @proposition_8_1_4_1
abbrev ComplexCauchyCriterion := @proposition_8_1_4_2
abbrev OrderedComplexSum := @proposition_8_1_4_3
abbrev AbsoluteComplexSum := @p294_l25
abbrev AbsoluteCoordinateSums := @proposition_8_1_4_3_abs
abbrev InteriorDiskConvergence := @proposition_8_1_4_4
abbrev ExponentialExpansion := @theorem_8_1_5_abs
abbrev FactorialBlock := @p294_l37
abbrev DiskErrorBound := @p294_l62
abbrev DiskExponentialUniform := @theorem_8_1_5
abbrev CoordinateConvergencePractice := @exercise_8_1_2
abbrev ComplexUniformSeries := @exercise_8_1_3
abbrev ComplexGeometricPointwise := @p295_l16
abbrev SmallerGeometricDisks := @exercise_8_1_4_corrected
abbrev GeometricInterval := @p295_l20
abbrev GeometricOpenDiskFailure := @exercise_8_1_4_counterexample

end
end Bridger.RealAnalysisConstructive.Chapter08
