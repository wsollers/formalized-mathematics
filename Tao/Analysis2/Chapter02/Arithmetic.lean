import Tao.Analysis2.Chapter02.Pairing

/-! §2.2. Arithmetic of continuous functions (PDF 41–42).
The quotient in (a) and the addition step in its proof are local. -/

namespace Tao.Analysis2.Chapter02

noncomputable section

open Chapter01 Set
open scoped Classical

variable {X : Type*} {d : X → X → ℝ} {f g : X → ℝ} {x : X}

theorem corollary_2_2_3_a (hd : MetricLaws d) (hf : ContinuousAtIn d RealDistance f x)
    (hg : ContinuousAtIn d RealDistance g x) (c : ℝ) :
    ContinuousAtIn d RealDistance (fun t => f t + g t) x ∧
    ContinuousAtIn d RealDistance (fun t => f t - g t) x ∧
    ContinuousAtIn d RealDistance (fun t => f t * g t) x ∧
    ContinuousAtIn d RealDistance (fun t => max (f t) (g t)) x ∧
    ContinuousAtIn d RealDistance (fun t => min (f t) (g t)) x ∧
    ContinuousAtIn d RealDistance (fun t => c * f t) x := by
  have hp := (lemma_2_2_1_a hd f g x).mp ⟨hf, hg⟩
  obtain ⟨ha, hs, hm, hmax, hmin, _, hc⟩ := lemma_2_2_2 c
  exact ⟨corollary_2_1_7_a hd (example_1_1_6 _) example_1_1_4 hp (ha _),
    corollary_2_1_7_a hd (example_1_1_6 _) example_1_1_4 hp (hs _),
    corollary_2_1_7_a hd (example_1_1_6 _) example_1_1_4 hp (hm _),
    corollary_2_1_7_a hd (example_1_1_6 _) example_1_1_4 hp (hmax _),
    corollary_2_1_7_a hd (example_1_1_6 _) example_1_1_4 hp (hmin _),
    corollary_2_1_7_a hd example_1_1_4 example_1_1_4 hf (hc _)⟩

abbrev ArithmeticContinuousAt := @corollary_2_2_3_a

theorem corollary_2_2_3_a_div_corrected (hd : MetricLaws d)
    (hf : ContinuousAtIn d RealDistance f x) (hg : ContinuousAtIn d RealDistance g x)
    (h : ∀ t, g t ≠ 0) :
    ContinuousAtIn d RealDistance (fun t => f t / g t) x := by
  -- Restrict the second coordinate in the pair, retaining its Euclidean metric.
  have hp := (lemma_2_2_1_a hd f g x).mp ⟨hf, hg⟩
  have hr := (exercise_2_1_7_at d euclideanDistance DivisionDomain
    (f := realPair f g) (fun t => h t) x).mp hp
  have hdiv := (lemma_2_2_2 1).2.2.2.2.2.1
  exact corollary_2_1_7_a hd (example_1_1_5 (example_1_1_6 _) DivisionDomain)
    example_1_1_4 hr (hdiv _)

abbrev QuotientContinuousAt := @corollary_2_2_3_a_div_corrected

theorem p041_l21_counterexample :
    ∃ (f g : ℝ → ℝ) (x : ℝ), ContinuousAtIn RealDistance RealDistance f x ∧
      ContinuousAtIn RealDistance RealDistance g x ∧ (∀ t, g t ≠ 0) ∧
      ¬ ContinuousIn RealDistance RealDistance (fun t => f t / g t) ∧
      ¬ ContinuousIn RealDistance RealDistance (fun t => f t + g t) := by
  refine ⟨spike 1, fun _ => 1, 0, ?_, continuousAtBridge.mpr continuousAt_const,
    fun _ => one_ne_zero, ?_, ?_⟩
  · intro ε hε
    refine ⟨1, zero_lt_one, fun y hy => ?_⟩
    have hne : y ≠ 1 := by
      rintro rfl
      norm_num [RealDistance, p016_l14] at hy
    simpa [RealDistance, p016_l14, spike, hne] using hε
  · simpa using spike_discontinuous 1
  · intro h
    have hc : Continuous (fun t => spike 1 t + 1) := continuousBridge.mp h
    apply spike_discontinuous 1
    apply continuousBridge.mpr
    have ht : Continuous (fun t => (spike 1 t + 1) - 1) := hc.sub continuous_const
    simpa using ht

abbrev GlobalArithmeticCounterexample := p041_l21_counterexample

theorem corollary_2_2_3_b (hd : MetricLaws d) (hf : ContinuousIn d RealDistance f)
    (hg : ContinuousIn d RealDistance g) (c : ℝ) :
    ContinuousIn d RealDistance (fun t => f t + g t) ∧
    ContinuousIn d RealDistance (fun t => f t - g t) ∧
    ContinuousIn d RealDistance (fun t => f t * g t) ∧
    ContinuousIn d RealDistance (fun t => max (f t) (g t)) ∧
    ContinuousIn d RealDistance (fun t => min (f t) (g t)) ∧
    ContinuousIn d RealDistance (fun t => c * f t) ∧
    ((∀ t, g t ≠ 0) → ContinuousIn d RealDistance (fun t => f t / g t)) := by
  have h := fun x => corollary_2_2_3_a hd (hf x) (hg x) c
  exact ⟨fun x => (h x).1, fun x => (h x).2.1, fun x => (h x).2.2.1,
    fun x => (h x).2.2.2.1, fun x => (h x).2.2.2.2.1, fun x => (h x).2.2.2.2.2,
    fun hn x => corollary_2_2_3_a_div_corrected hd (hf x) (hg x) hn⟩

abbrev ArithmeticContinuous := @corollary_2_2_3_b

theorem exercise_2_2_3 (hd : MetricLaws d) (hf : ContinuousIn d RealDistance f) :
    ContinuousIn d RealDistance (fun t => |f t|) := by
  have hneg := (corollary_2_2_3_b hd hf hf (-1)).2.2.2.2.2.1
  have hmax := (corollary_2_2_3_b hd hf hneg 1).2.2.2.1
  simpa only [neg_one_mul, abs_eq_max_neg] using hmax

abbrev AbsoluteValueContinuous := @exercise_2_2_3

theorem projectionContinuous {n : ℕ} (i : Fin n) :
    ContinuousIn euclideanDistance RealDistance (fun z : Coordinates n => z i) :=
  (coordinateContinuity (example_1_1_6 n) id).mp
    (fun _ ε hε => ⟨ε, hε, fun _ h => h⟩) i

theorem exercise_2_2_4 (hd : MetricLaws d) {h : ℝ → X} (hh : ContinuousIn RealDistance d h) :
    ∀ i : Fin 2, ContinuousIn euclideanDistance RealDistance (fun z : Coordinates 2 => z i) ∧
      ContinuousIn euclideanDistance d (fun z : Coordinates 2 => h (z i)) :=
  fun i => ⟨projectionContinuous i,
    corollary_2_1_7_b (example_1_1_6 2) example_1_1_4 hd (projectionContinuous i) hh⟩

abbrev CoordinateComposites := @exercise_2_2_4

end

end Tao.Analysis2.Chapter02
