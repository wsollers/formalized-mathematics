import Abbott.UnderstandingAnalysis.Chapter04.Continuity
import Abbott.UnderstandingAnalysis.Chapter04.Dirichlet
import Mathlib.Analysis.Real.Cardinality

namespace Abbott.UnderstandingAnalysis.Chapter04
open Set Filter Metric
open scoped Topology

variable {f g : ℝ → ℝ} {c p q r : ℝ}
def OneAt (f : ℝ → ℝ) (c : ℝ) := ∀ ε > 0, ∀ x : ℝ, |x-c| < 1 → |f x-f c| < ε
def EqualAt (f : ℝ → ℝ) (c : ℝ) := ∀ ε > 0, ∀ x : ℝ, |x-c| < ε → |f x-f c| < ε
def LessAt (f : ℝ → ℝ) (c : ℝ) :=
  ∀ ε > 0, ∃ δ ∈ Ioo (0:ℝ) ε, ∀ x : ℝ, |x-c| < δ → |f x-f c| < ε

theorem exercise_4_3_2_a (c : ℝ) : OneAt (fun _ => 0) c := by intro ε he _ _; simpa
abbrev ConstantOneRadius := @exercise_4_3_2_a

theorem exercise_4_3_2_b (c : ℝ) : EqualAt id c ∧ ¬ OneAt id c := by
  refine ⟨fun _ _ _ h => h,fun h => ?_⟩
  have := h (1/2) (by norm_num) (c+1/2) (by norm_num)
  norm_num at this
abbrev IdentityEqualRadius := @exercise_4_3_2_b

theorem exercise_4_3_2_d : LessAt f c ↔ ContinuousAt f c := by
  rw [Metric.continuousAt_iff]
  simp only [Real.dist_eq]
  constructor
  · intro h ε he
    obtain ⟨d,hd,h⟩ := h ε he
    exact ⟨d,hd.1,fun x => h x⟩
  · intro h ε he
    obtain ⟨d,hd,h⟩ := h ε he
    exact ⟨min d (ε/2),⟨by positivity,(min_le_right _ _).trans_lt (by linarith)⟩,
      fun _ hx => h (lt_min_iff.mp hx).1⟩
abbrev SmallerRadiusEquivalent := @exercise_4_3_2_d

theorem exercise_4_3_2_c (c : ℝ) : LessAt (fun x => 2*x) c ∧ ¬ EqualAt (fun x => 2*x) c := by
  refine ⟨exercise_4_3_2_d.mpr (continuousAt_const.mul continuousAt_id),fun h => ?_⟩
  have h' := h 1 one_pos (c+1/2) (by norm_num)
  rw [abs_lt] at h'; linarith
abbrev DoubleSmallerRadius := @exercise_4_3_2_c

theorem exercise_4_3_4_a : ∃ f g : ℝ → ℝ, Continuous f ∧ Tendsto f (𝓝[≠] 0) (𝓝 0) ∧
    Tendsto g (𝓝[≠] 0) (𝓝 0) ∧ ¬ Tendsto (g ∘ f) (𝓝[≠] 0) (𝓝 0) := by
  refine ⟨fun _ => 0,spike 0,continuous_const,tendsto_const_nhds,(exercise_4_2_6_b 0).1,fun h => ?_⟩
  exact (exercise_4_2_6_b 0).2 (tendsto_nhds_unique tendsto_const_nhds h)
abbrev CompositionFailure := @exercise_4_3_4_a

theorem exercise_4_3_4_c (h : Tendsto f (𝓝[≠] p) (𝓝 q)) (k : Tendsto g (𝓝[≠] q) (𝓝 r))
    (hg : ContinuousAt g q) : Tendsto (g ∘ f) (𝓝[≠] p) (𝓝 r) := by
  rw [tendsto_nhds_unique k (hg.tendsto.mono_left nhdsWithin_le_nhds)]
  exact hg.tendsto.comp h
abbrev OuterContinuitySuffices := @exercise_4_3_4_c

theorem exercise_4_3_4_b (h : Tendsto f (𝓝[≠] p) (𝓝 q)) (k : Tendsto g (𝓝[≠] q) (𝓝 r))
    (_ : Continuous f) (hg : Continuous g) : Tendsto (g ∘ f) (𝓝[≠] p) (𝓝 r) :=
  exercise_4_3_4_c h k hg.continuousAt
abbrev ContinuousCompositionLimit := @exercise_4_3_4_b

theorem exercise_4_3_5 {A : Set ℝ} {δ : ℝ} (hd : 0 < δ) (h : A ∩ ball c δ ⊆ {c}) :
    ContinuousWithinAt f A c := by
  refine theorem_4_3_2_i.mpr fun ε he => ⟨δ,hd,fun x hx ht => ?_⟩
  rw [show x = c from h ⟨hx,ht⟩,dist_self]; exact he
abbrev IsolatedContinuity := @exercise_4_3_5

theorem exercise_4_3_6_a : ∃ f g : ℝ → ℝ, ¬ ContinuousAt f 0 ∧ ¬ ContinuousAt g 0 ∧
    ContinuousAt (f*g) 0 ∧ ContinuousAt (f+g) 0 := by
  let u := mix (fun _ => 1) (fun _ => -1)
  have h : ¬ ContinuousAt u 0 := by
    rw [show ContinuousAt u 0 ↔ (1:ℝ) = -1 from mixContinuous continuousAt_const continuousAt_const]
    norm_num
  have e : u * (-u) = fun _ => -1 := by
    ext x; simp only [Pi.mul_apply,Pi.neg_apply,u,mix]; split <;> norm_num
  exact ⟨u,-u,h,fun k => h (by simpa using k.neg),by rw [e]; exact continuousAt_const,
    by rw [add_neg_cancel]; exact continuousAt_const⟩
abbrev CancellingDiscontinuities := @exercise_4_3_6_a

theorem exercise_4_3_6_b (hf : ContinuousAt f 0) (h : ContinuousAt (f+g) 0) : ContinuousAt g 0 := by
  simpa using h.sub hf
abbrev SumForcesContinuity := @exercise_4_3_6_b

theorem exercise_4_3_6_c : ¬ ContinuousAt dirichlet 0 ∧ ContinuousAt (fun _ : ℝ => (0:ℝ)) 0 ∧
    ContinuousAt (fun x => 0 * dirichlet x) 0 :=
  ⟨theorem_P124L025 0,continuousAt_const,by simp; exact continuousAt_const⟩
abbrev ZeroProduct := @exercise_4_3_6_c

theorem exercise_4_3_6_d : ∃ f : ℝ → ℝ, (∀ x, f x ≠ 0) ∧ ¬ ContinuousAt f 0 ∧
    ContinuousAt (fun x => f x + 1/f x) 0 := by
  let u := mix (fun _ => 2) (fun _ => 1/2)
  refine ⟨u,fun x => by unfold u mix; split <;> norm_num,?_,?_⟩
  · rw [show ContinuousAt u 0 ↔ (2:ℝ) = 1/2 from mixContinuous continuousAt_const continuousAt_const]
    norm_num
  · rw [show (fun x => u x+1/u x) = fun _ => 5/2 by funext x; unfold u mix; split <;> norm_num]
    exact continuousAt_const
abbrev ReciprocalCancellation := @exercise_4_3_6_d

theorem exercise_4_3_6_e (h : ContinuousAt (fun x => f x ^ 3) 0) : ContinuousAt f 0 := by
  simpa [Function.comp_def,cubeInverse] using exercise_4_3_1_b.continuousAt.comp h
abbrev ContinuousCubeReflects := @exercise_4_3_6_e

theorem exercise_4_3_7_a : ∀ c, ¬ ContinuousAt dirichlet c := theorem_P124L025
abbrev DirichletDiscontinuous := @exercise_4_3_7_a

theorem exercise_4_3_7_b (q : ℚ) : ¬ ContinuousAt thomae q := (theorem_P125L054 q).2
abbrev ThomaeAtRationals := @exercise_4_3_7_b

theorem exercise_4_3_7_c (h : Irrational c) (u : ℕ → ℝ) (hu : Tendsto u atTop (𝓝 c)) :
    Tendsto (thomae ∘ u) atTop (𝓝 (thomae c)) := ((theorem_P126L036 c).mpr h).tendsto.comp hu
abbrev ThomaeSequential := @exercise_4_3_7_c

theorem exercise_4_3_8_a (h : Continuous g) (hp : ∀ x < 1, 0 ≤ g x) : 0 ≤ g 1 :=
  ge_of_tendsto (h.continuousWithinAt (s := Iio 1) (x := 1)).tendsto
    (Eventually.mono self_mem_nhdsWithin fun x hx => hp x hx)
abbrev NonnegativeEndpoint := @exercise_4_3_8_a

theorem exercise_4_3_8_b (h : Continuous g) (hz : ∀ q : ℚ, g q = 0) : ∀ x, g x = 0 := by
  intro x
  obtain ⟨u,hu,a⟩ := Chapter03.theorem_3_2_10 x
  apply tendsto_nhds_unique (h.continuousAt.tendsto.comp a)
  refine tendsto_const_nhds.congr fun n => ?_
  obtain ⟨q,hq⟩ := (hu n).1
  exact (congrArg g hq.symm |>.trans (hz q)).symm
abbrev RationalDetermination := @exercise_4_3_8_b

theorem exercise_4_3_8_c (h : Continuous g) (hp : 0 < g c) : ¬ {x | 0 < g x}.Countable := by
  obtain ⟨ε,he,hs⟩ := Metric.mem_nhds_iff.mp (h.continuousAt.preimage_mem_nhds (lt_mem_nhds hp))
  rw [Real.ball_eq_Ioo] at hs
  intro k
  have := Cardinal.Real.Ioo_countable_iff.mp (k.mono hs)
  linarith
abbrev PositiveUncountablyOften := @exercise_4_3_8_c

theorem exercise_4_3_9 (h : Continuous f) : IsClosed {x | f x = 0} := isClosed_eq h continuous_const
abbrev ClosedZeroSet := @exercise_4_3_9

end Abbott.UnderstandingAnalysis.Chapter04
