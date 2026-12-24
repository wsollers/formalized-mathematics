import Tao.Analysis2.Chapter03.CompleteFunctions
import Tao.Analysis2.Chapter02.UniformArithmetic
import Tao.Analysis2.Chapter02.Arithmetic

/-! §3.5. Finite sums, series, and pointwise convergence (PDF 65–66). -/

namespace Tao.Analysis2.Chapter03

noncomputable section

open Chapter01 Chapter02 Set Filter Topology

variable {X : Type*} {d : X → X → ℝ} {F : ℕ → X → ℝ} {f : X → ℝ}

def p065_l12 (F : ℕ → X → ℝ) (N : ℕ) (x : X) := ∑ i ∈ Finset.range N, F (i+1) x

abbrev FunctionSum := @p065_l12

theorem functionSumSucc (F : ℕ → X → ℝ) (N : ℕ) :
    FunctionSum F (N+1) = fun x => FunctionSum F N x + F (N+1) x :=
  funext fun x => Finset.sum_range_succ (fun i => F (i+1) x) N

theorem example_3_5_1 :
    FunctionSum (fun n (x : ℝ) => x^n) 3 = fun x => x + x^2 + x^3 := by
  funext x
  norm_num [FunctionSum,p065_l12,Finset.sum_range_succ]

abbrev SumFirstThreePowers := example_3_5_1

theorem boundedByConstant {M : ℝ} (hM : 0 ≤ M) (h : ∀ x, |f x| ≤ M) :
    BoundedRangeIn RealDistance f := by
  refine ((p061_l26_corrected example_1_1_4).mp ?_).2
  exact ⟨0,M+1,by positivity,fun x => by
    change |f x - 0| < M+1
    rw [sub_zero]
    exact (h x).trans_lt (by linarith)⟩

theorem exercise_3_5_1_bounded (N : ℕ) (h : ∀ n, 0 < n → n ≤ N → BoundedRangeIn RealDistance (F n)) :
    BoundedRangeIn RealDistance (FunctionSum F N) := by
  induction N with
  | zero =>
    exact boundedByConstant (M := 0) le_rfl (by simp [FunctionSum,p065_l12])
  | succ N ih =>
    obtain ⟨R,hR,hr⟩ := ih (fun n hn hn' => h n hn (by omega)) 0
    obtain ⟨S,hS,hs⟩ := h (N+1) (by omega) le_rfl 0
    refine boundedByConstant (add_nonneg hR.le hS.le) fun x => ?_
    have ha : |FunctionSum F N x - 0| < R := hr (mem_range_self x)
    have hb : |F (N+1) x - 0| < S := hs (mem_range_self x)
    rw [sub_zero] at ha hb
    rw [functionSumSucc]
    exact (abs_add_le ..).trans (add_le_add ha.le hb.le)

abbrev FiniteSumsBounded := @exercise_3_5_1_bounded

theorem exercise_3_5_1_continuous (hd : MetricLaws d) (N : ℕ)
    (h : ∀ n, 0 < n → n ≤ N → ContinuousIn d RealDistance (F n)) :
    ContinuousIn d RealDistance (FunctionSum F N) := by
  induction N with
  | zero =>
    intro x ε hε
    exact ⟨1,zero_lt_one,fun y _ => by simpa [FunctionSum,p065_l12,RealDistance,p016_l14] using hε⟩
  | succ N ih =>
    rw [functionSumSucc]
    exact (corollary_2_2_3_b hd (ih fun n hn hn' => h n hn (by omega))
      (h (N+1) (by omega) le_rfl) 0).1

abbrev FiniteSumsContinuous := @exercise_3_5_1_continuous

theorem exercise_3_5_1_uniform (N : ℕ) (h : ∀ n, 0 < n → n ≤ N → UniformIn d RealDistance (F n)) :
    UniformIn d RealDistance (FunctionSum F N) := by
  induction N with
  | zero =>
    intro ε hε
    exact ⟨1,zero_lt_one,fun x y _ => by simpa [FunctionSum,p065_l12,RealDistance,p016_l14] using hε⟩
  | succ N ih =>
    rw [functionSumSucc]
    exact (exercise_2_3_6_sum (ih fun n hn hn' => h n hn (by omega))
      (h (N+1) (by omega) le_rfl)).1

abbrev FiniteSumsUniformlyContinuous := @exercise_3_5_1_uniform

def definition_3_5_2_pointwise (F : ℕ → X → ℝ) (f : X → ℝ) :=
  PointwiseIn RealDistance (FunctionSum F) f
abbrev PointwiseSeries := @definition_3_5_2_pointwise

def definition_3_5_2_uniform (F : ℕ → X → ℝ) (f : X → ℝ) :=
  UniformLimitIn RealDistance (FunctionSum F) f
abbrev UniformSeries := @definition_3_5_2_uniform

theorem remark_3_5_3 : PointwiseSeries F f ↔
    ∀ x, Tendsto (fun n => ∑ i ∈ Finset.range n, F (i+1) x) atTop (𝓝 (f x)) :=
  forall_congr' fun _ => convergenceBridge

abbrev PointwiseSeriesByValues := @remark_3_5_3

def NumericalSeriesConverges (a : ℕ → ℝ) : Prop :=
  ∃ L, Tendsto (fun n => ∑ i ∈ Finset.range n, a i) atTop (𝓝 L)

theorem p065_l55 :
    ¬ (∃ f, PointwiseSeries (fun n (x : ℝ) => x ^ n) f) ∧
    NumericalSeriesConverges (fun i : ℕ => (0 : ℝ)^(i+1)) ∧
    ¬ NumericalSeriesConverges (fun i : ℕ => (1 : ℝ)^(i+1)) := by
  have h₁ : ¬ NumericalSeriesConverges (fun i : ℕ => (1 : ℝ)^(i+1)) := by
    rintro ⟨L,h⟩
    exact exercise_3_2_2_c_closed.1 1 abs_one ⟨L,convergenceBridge.mpr h⟩
  refine ⟨fun ⟨f,h⟩ => h₁ ⟨f 1,remark_3_5_3.mp h 1⟩,⟨0,?_⟩,h₁⟩
  have hz := convergenceBridge.mp (exercise_3_2_2_c.1 ⟨0,by norm_num [openSegment]⟩)
  change Tendsto (fun n => geometricPartial n 0) atTop (𝓝 (0 / (1 - 0))) at hz
  rw [zero_div] at hz
  exact hz

abbrev GeometricConvergenceDependsOnArgument := p065_l55

theorem p065_l59 (h : UniformSeries F f) : PointwiseSeries F f :=
  exercise_3_2_2_a example_1_1_4 h

abbrev UniformSeriesConvergesPointwise := @p065_l59

theorem example_3_5_4 :
    PointwiseSeries openPower (fun x => (x : ℝ)/(1-x)) ∧ ¬ ∃ f, UniformSeries openPower f :=
  exercise_3_2_2_c

abbrev OpenGeometricSeries := example_3_5_4

end

end Tao.Analysis2.Chapter03
