import Lebl.BasicAnalysis2.Chapter11.Complex
import Lebl.BasicAnalysis1.Chapter06.Derivatives
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.MeasureTheory.Integral.DominatedConvergence

noncomputable section
namespace Lebl.BasicAnalysis2.Chapter11
open Set Filter Lebl.BasicAnalysis1.Chapter05
open scoped Topology ENNReal Classical
variable {X Y : Type*} [MetricSpace Y] {F : ℕ → X → Y} {f : X → Y}

def p144_l08 (F : ℕ → X → Y) (f : X → Y) := ∀ x, Tendsto (fun n => F n x) atTop (𝓝 (f x))
abbrev Pointwise := @p144_l08 -- 144:8-15 Each argument has its own limit test.
def «prefix» {E : Type*} [AddCommMonoid E] (u : ℕ → X → E) (n : ℕ) (x : X) :=
  ∑ j ∈ Finset.range n, u j x
def p144_l16 (u : ℕ → X → ℂ) := p144_l08 («prefix» u)
abbrev PointwiseSeries := @p144_l16 -- 144:16-26 Use ordered partial sums for pointwise convergence of series.

theorem example_11_2_1 :
    let g := fun n : ℕ => fun x : ℝ => 1 / (1+n*x^2)
    let v := fun x : ℝ => if x = 0 then (1 : ℝ) else 0
    (∀ n, Continuous (g n)) ∧ p144_l08 g v ∧ ¬ ContinuousAt v 0 ∧
      Tendsto v (𝓝[≠] 0) (𝓝 0) := by
  dsimp
  have t : Tendsto (fun x : ℝ => if x = 0 then (1 : ℝ) else 0) (𝓝[≠] 0) (𝓝 0) :=
    tendsto_const_nhds.congr' (by filter_upwards [self_mem_nhdsWithin] with x hx using (if_neg hx).symm)
  refine ⟨fun n => by apply Continuous.div <;> first | fun_prop | intro x; positivity,fun x => ?_,?_,t⟩
  · by_cases h : x = 0
    · simp [h]
    dsimp only; rw [if_neg h]
    simp only [one_div]
    exact (tendsto_atTop_add_const_left atTop 1
      (tendsto_natCast_atTop_atTop.atTop_mul_const (sq_pos_of_ne_zero h))).inv_tendsto_atTop
  · intro c
    have e := tendsto_nhds_unique t (c.tendsto.mono_left nhdsWithin_le_nhds)
    simp at e
abbrev SpikeSwapsLimits := example_11_2_1 -- 144:27-48 Rational spikes have punctured limit zero after pointwise convergence but value one at the origin.

theorem p144_l27 : ∃ g : ℕ → ℝ → ℝ, (∀ n, Continuous (g n)) ∧
    Pointwise g (fun x => x⁻¹) ∧ ¬ RI (fun x => x⁻¹) 0 1 := by
  refine ⟨fun n x => x/(x^2+1/(n+1:ℝ)),fun n => by apply Continuous.div <;> first | fun_prop | intro x; positivity,fun x => ?_,?_⟩
  · by_cases h : x = 0
    · simp [h]
    have e : Tendsto (fun n : ℕ => 1/(n+1:ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
    have t := (tendsto_const_nhds (x := x)).div
      ((tendsto_const_nhds (x := x^2)).add e) (by simp [h])
    simpa [sq,div_mul_eq_div_div,h] using! t
  intro h
  obtain ⟨_,M,b⟩ := h.2.1
  let q := |M|+1
  have p : 1 ≤ q := le_add_of_nonneg_left (abs_nonneg _)
  have k := (b q⁻¹ ⟨by unfold q; positivity,inv_le_one_of_one_le₀ p⟩).2
  dsimp only at k; rw [inv_inv] at k
  exact (lt_of_le_of_lt (le_abs_self M) (lt_add_one _)).not_ge k
abbrev PointwiseLosesProperIntegrability := p144_l27 -- 144:27-27 Continuous regularizations of the total reciprocal have a pointwise limit unbounded on the unit interval.

theorem p144_l49 : (∀ n : ℕ, BddAbove (range (fun k : ℕ => (min n k : ℝ)))) ∧
    p144_l08 (fun n k : ℕ => (min n k : ℝ)) (fun k => (k : ℝ)) ∧
    ¬ BddAbove (range (fun k : ℕ => (k : ℝ))) := by
  refine ⟨fun n => ⟨n,forall_mem_range.mpr fun k => min_le_left ..⟩,
    fun k => tendsto_const_nhds.congr' ?_,?_⟩
  · filter_upwards [eventually_ge_atTop k] with n h using (min_eq_right (by exact_mod_cast h)).symm
  · rintro ⟨M,h⟩
    obtain ⟨n,hn⟩ := exists_nat_gt M
    exact hn.not_ge (h (mem_range_self n))
abbrev PointwiseLosesBounds := p144_l49 -- 144:49-49 Truncated integers converge to the unbounded inclusion.

abbrev p144_l50 := @Metric.tendstoUniformly_iff
abbrev UniformCriterion := @p144_l50 -- 144:50-55 A common index works at every argument.
def p145_l03 (u : ℕ → X → ℂ) (g : X → ℂ) := TendstoUniformly («prefix» u) g atTop
abbrev UniformSeries := @p145_l03 -- 145:3-24 Uniform convergence of the ordered prefixes.

theorem proposition_11_2_2 (b : ∀ n, Bornology.IsBounded (range (F n)))
    (h : TendstoUniformly F f atTop) : Bornology.IsBounded (range f) := by
  obtain ⟨n,u⟩ := (Metric.tendstoUniformly_iff.mp h 1 one_pos).exists
  obtain ⟨M,t⟩ := Metric.isBounded_iff.mp (b n)
  refine Metric.isBounded_iff.mpr ⟨M+2,?_⟩
  rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩
  linarith [dist_triangle (f x) (F n x) (f y),dist_triangle (F n x) (F n y) (f y),
    t (mem_range_self x) (mem_range_self y),u x,u y,dist_comm (f y) (F n y)]
abbrev UniformLimitBounded := @proposition_11_2_2 -- 145:25-29 One bounded approximant bounds the limit.

abbrev p145_l30 := @Metric.uniformCauchySeqOn_iff
abbrev UniformCauchyCriterion := @p145_l30 -- 145:30-35 Tail pairs are close at every argument simultaneously.

theorem proposition_11_2_3 (F : ℕ → X → Y) :
    ((∃ f, TendstoUniformly F f atTop) → UniformCauchySeqOn F atTop univ) ∧
    (CompleteSpace Y → UniformCauchySeqOn F atTop univ → ∃ f, TendstoUniformly F f atTop) := by
  refine ⟨fun ⟨_,h⟩ => (tendstoUniformlyOn_univ.mpr h).uniformCauchySeqOn,?_⟩
  intro c h
  choose f t using fun x => cauchySeq_tendsto_of_complete (h.cauchySeq (mem_univ x))
  exact ⟨f,tendstoUniformlyOn_univ.mp (h.tendstoUniformlyOn_of_tendsto fun x _ => t x)⟩
abbrev UniformCauchyEquivalence := @proposition_11_2_3 -- 145:36-43 Only the converse uses completeness.

def p145_l44 (f : X → ℂ) := ⨆ x, ‖f x‖ₑ
abbrev UniformSize := @p145_l44 -- 145:44-53 Extended supremum, also meaningful for unbounded functions.

theorem p145_l54 (F : ℕ → X → ℂ) (f : X → ℂ) :
    TendstoUniformly F f atTop ↔ Tendsto (fun n => p145_l44 (F n-f)) atTop (𝓝 0) := by
  rw [EMetric.tendstoUniformly_iff]
  constructor
  · intro h
    refine tendsto_order.mpr ⟨fun ε he => (not_lt_of_ge bot_le he).elim,fun ε he => ?_⟩
    obtain ⟨d,hd,k⟩ := exists_between he
    filter_upwards [h d hd] with n hn
    exact lt_of_le_of_lt (iSup_le fun x => by
      simpa [edist_comm (f x),edist_eq_enorm_sub] using (hn x).le) k
  · intro h ε he
    filter_upwards [h.eventually (gt_mem_nhds he)] with n hn x
    rw [edist_comm,edist_eq_enorm_sub]
    exact lt_of_le_of_lt (le_iSup (fun y => ‖F n y - f y‖ₑ) x) hn
abbrev UniformErrorTendsToZero := @p145_l54 -- 145:53-57 Uniform convergence amounts to vanishing supremum error.

theorem p145_l58 (f g : X → ℂ) : p145_l44 (f+g) ≤ p145_l44 f + p145_l44 g :=
  iSup_le fun x => (enorm_add_le (f x) (g x)).trans
    (add_le_add (le_iSup (fun y => ‖f y‖ₑ) x) (le_iSup (fun y => ‖g y‖ₑ) x))
abbrev SupremumTriangle := @p145_l58 -- 145:58-78 Take suprema of pointwise triangles.

theorem p145_l79 [MetricSpace X] [CompactSpace X] (F : ℕ → C(X,ℂ)) (f : C(X,ℂ)) :
    ‖f‖ₑ = p145_l44 f ∧ (Tendsto F atTop (𝓝 f) ↔ TendstoUniformly (fun n => F n) f atTop) :=
  ⟨ContinuousMap.enorm_eq_iSup_enorm f,ContinuousMap.tendsto_iff_tendstoUniformly⟩
abbrev CompactUniformMetric := @p145_l79 -- 145:79-82 Compact continuous maps carry the uniform norm topology.

theorem theorem_11_2_4 {u : ℕ → X → ℂ} {M : ℕ → ℝ}
    (b : ∀ n x, ‖u n x‖ ≤ M n) (h : Summable M) :
    p145_l03 u (fun x => ∑' n, u n x) ∧
    TendstoUniformly («prefix» (fun n x => ‖u n x‖)) (fun x => ∑' n, ‖u n x‖) atTop ∧
    ∀ x, AbsoluteSum (fun n => u n x) :=
  ⟨tendstoUniformly_tsum_nat h b,tendstoUniformly_tsum_nat h
    (fun n x => by simpa using b n x),fun x => (p142_l30 _).mpr
      (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => b n x) h)⟩
abbrev WeierstrassMajorant := @theorem_11_2_4 -- 146:3-36 A summable majorant gives uniform convergence also for the absolute series.

theorem p146_l23 [MetricSpace X] [CompactSpace X] (u : ℕ → C(X,ℂ))
    (s : Summable fun n => ‖u n‖) :
    p145_l03 (fun n => u n) (fun x => ∑' n, u n x) :=
  (theorem_11_2_4 (fun n x => (u n).norm_coe_le_norm x) s).1
abbrev SummableSuprema := @p146_l23 -- 146:21-27 Summable sup norms provide the majorant.

theorem p146_l45 (u : ℕ → X → ℂ) (M : ℕ → ℝ) (b : ∀ n x, ‖u n x‖ ≤ M n)
    (s : Summable M) (x : X) (k : ℕ) :
    ‖(∑' n, u n x)-«prefix» u k x‖ ≤ ∑' n, M (n+k) := by
  have h : Summable (fun n => u n x) := Summable.of_norm_bounded s (fun n => b n x)
  rw [← h.sum_add_tsum_nat_add k,«prefix»,add_sub_cancel_left]
  exact tsum_of_norm_bounded ((summable_nat_add_iff k).mpr s).hasSum (fun n => b (n+k) x)
abbrev MajorantTail := @p146_l45 -- 146:37-114 Bound the infinite remainder independently of the argument.

def harmonicMode (g : ℝ → ℝ) (n : ℕ) (x : ℝ) := g ((n+1 : ℝ)*x)/(n+1 : ℝ)^2
theorem trigMajorant (g : ℝ → ℝ) (h : ∀ x, |g x| ≤ 1) :
    TendstoUniformly («prefix» (harmonicMode g)) (fun x => ∑' n, harmonicMode g n x) atTop := by
  have s := (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr (show 1 < 2 by decide))
  apply tendstoUniformly_tsum_nat s
  intro n x
  simp only [harmonicMode,Real.norm_eq_abs,abs_div,abs_pow,Nat.cast_add,Nat.cast_one,
    abs_of_nonneg (show (0 : ℝ) ≤ n+1 by positivity)]
  exact div_le_div_of_nonneg_right (h _) (sq_nonneg _)

theorem example_11_2_5 :
    TendstoUniformly («prefix» (harmonicMode Real.sin)) (fun x => ∑' n, harmonicMode Real.sin n x) atTop :=
  trigMajorant _ Real.abs_sin_le_one
abbrev UniformSineSeries := example_11_2_5 -- 146:115-147:19 The positive-frequency inverse-square sine series converges uniformly on the line.

theorem p147_l28 {s : Set ℝ} (h : Bornology.IsBounded s) :
    ∃ r : ℝ, 0 ≤ r ∧ s ⊆ Icc (-r) r ∧ Summable (fun n : ℕ => r^n/(n.factorial:ℝ)) ∧
      ∀ n : ℕ, ∀ x ∈ Icc (-r) r, ‖x^n/(n.factorial:ℝ)‖ ≤ r^n/(n.factorial:ℝ) := by
  obtain ⟨R,b⟩ := isBounded_iff_forall_norm_le.mp h
  refine ⟨|R|,abs_nonneg _,fun x hx => abs_le.mp ?_,Real.summable_pow_div_factorial _,?_⟩
  · simpa [Real.norm_eq_abs] using (b x hx).trans (le_abs_self R)
  intro n x hx
  rw [norm_div,norm_pow,Real.norm_natCast,Real.norm_eq_abs]
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr hx) _) (by positivity)
abbrev SymmetricFactorialMajorant := @p147_l28 -- 147:27-48 Enclose a bounded set symmetrically and use the summable endpoint values on the whole interval.

theorem example_11_2_6 {s : Set ℝ} (h : Bornology.IsBounded s) :
    TendstoUniformlyOn («prefix» (fun n x => x^n/(n.factorial : ℝ)))
      (fun x => ∑' n : ℕ, x^n/(n.factorial : ℝ)) atTop s := by
  obtain ⟨r,_,i,m,k⟩ := p147_l28 h
  exact tendstoUniformlyOn_tsum_nat m fun n x hx => k n x (i hx)
abbrev UniformFactorialSeries := @example_11_2_6 -- 147:20-48 Factorial denominators give uniform convergence on every bounded real set.

theorem proposition_11_2_7 [CompleteSpace Y] (h : TendstoUniformly F f atTop)
    (x : ℕ → X) {a : ℕ → Y} (t : ∀ n, Tendsto (F n ∘ x) atTop (𝓝 (a n))) :
    ∃ y, Tendsto a atTop (𝓝 y) ∧ Tendsto (f ∘ x) atTop (𝓝 y) := by
  have ca : CauchySeq a := by
    rw [Metric.cauchySeq_iff]
    intro ε he
    obtain ⟨N,u⟩ := Metric.uniformCauchySeqOn_iff.mp
      ((tendstoUniformlyOn_univ.mpr h).uniformCauchySeqOn) _ (half_pos he)
    exact ⟨N,fun n hn m hm => lt_of_le_of_lt
      (le_of_tendsto ((t n).dist (t m)) (Eventually.of_forall fun k =>
        (u n hn m hm (x k) trivial).le)) (half_lt_self he)⟩
  obtain ⟨y,l⟩ := cauchySeq_tendsto_of_complete ca
  refine ⟨y,l,Metric.tendsto_nhds.mpr fun ε he => ?_⟩
  have p : 0 < ε/3 := by positivity
  obtain ⟨n,u,v⟩ := ((Metric.tendstoUniformly_iff.mp h _ p).and (Metric.tendsto_nhds.mp l _ p)).exists
  filter_upwards [Metric.tendsto_nhds.mp (t n) _ p] with k hk
  simp only [Function.comp_apply] at *
  linarith [u (x k),dist_triangle (f (x k)) (F n (x k)) y,dist_triangle (F n (x k)) (a n) y]
abbrev InterchangeSequentialLimits := @proposition_11_2_7 -- 147:50-148:27 Uniform convergence and row limits give equal iterated limits, even without convergence of arguments.

theorem corollary_11_2_8 [MetricSpace X] (c : ∀ n, Continuous (F n))
    (h : TendstoUniformly F f atTop) : Continuous f := h.continuous (Eventually.of_forall c).frequently
abbrev ContinuousUniformLimit := @corollary_11_2_8 -- 148:28-34 No completeness is needed for continuity.

theorem p148_l35 : (∀ x ∈ Ioo (0 : ℝ) 1, Tendsto (fun n : ℕ => x^n) atTop (𝓝 0)) ∧
    ¬ TendstoUniformlyOn (fun n : ℕ => fun x : ℝ => x^n) (fun _ => 0) atTop (Ioo 0 1) := by
  refine ⟨fun x hx => tendsto_pow_atTop_nhds_zero_of_lt_one hx.1.le hx.2,fun h => ?_⟩
  obtain ⟨n,u⟩ := (Metric.tendstoUniformlyOn_iff.mp h (1/2) (by norm_num)).exists
  have k : (1 : ℝ)^n ≤ 1/2 := by
    apply le_of_tendsto ((continuousAt_id.pow n).continuousWithinAt (s := Iio (1 : ℝ)))
    filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with x hx
    simpa [Real.dist_eq,abs_of_pos (pow_pos hx.1 n)] using (u x hx).le
  norm_num at k
abbrev ContinuousLimitNotUniform := p148_l35 -- 148:35-37 Powers on the open unit interval.
abbrev p148_l38 := @Lebl.BasicAnalysis1.Chapter06.exercise_6_2_10
abbrev DiniConverse := @p148_l38 -- 148:38-38 Volume I, Exercise 6.2.10: monotone decrease to zero on a compact interval gives uniform convergence.

theorem corollary_11_2_9 [MetricSpace X] [CompactSpace X] : CompleteSpace C(X,ℂ) := inferInstance
abbrev CompactFunctionSpaceComplete := @corollary_11_2_9 -- 148:39-48 The uniform metric on continuous functions is complete.
theorem example_11_2_10 : Continuous (fun x => ∑' n, harmonicMode Real.sin n x) :=
  corollary_11_2_8 (fun n => by unfold «prefix» harmonicMode; fun_prop) example_11_2_5
abbrev ContinuousSineSeries := example_11_2_10 -- 148:49-58 The sine series is continuous.

abbrev exercise_11_2_1 := @proposition_11_2_2
abbrev InheritBoundedness := @exercise_11_2_1 -- 151:182-183 Uniform limits of bounded maps are bounded.
abbrev exercise_11_2_2 := @proposition_11_2_3
abbrev InheritUniformCauchy := @exercise_11_2_2 -- 151:184-185 Uniform Cauchy necessity and sufficiency.
theorem exercise_11_2_3 [MetricSpace X] [CompactSpace X] (f g : C(X,ℂ)) (a : ℂ) :
    ‖f‖ = (⨆ x, ‖f x‖) ∧ 0 ≤ ‖f‖ ∧ (‖f‖ = 0 ↔ f = 0) ∧
    ‖a • f‖ = ‖a‖*‖f‖ ∧ ‖f+g‖ ≤ ‖f‖+‖g‖ :=
  ⟨f.norm_eq_iSup_norm,norm_nonneg _,norm_eq_zero,norm_smul ..,norm_add_le ..⟩
abbrev CompactComplexNorm := @exercise_11_2_3 -- 151:186-187 The supremum satisfies all complex norm laws.

end Lebl.BasicAnalysis2.Chapter11
