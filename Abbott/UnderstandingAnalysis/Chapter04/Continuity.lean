import Abbott.UnderstandingAnalysis.Chapter04.Oscillation
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Algebra.Order.Floor

namespace Abbott.UnderstandingAnalysis.Chapter04
open Set Filter Metric
open scoped Topology

variable {f g : ℝ → ℝ} {A B : Set ℝ} {c : ℝ}

theorem exercise_4_2_5_a (ε : ℝ) (he : 0 < ε) : ∃ δ > 0, ∀ x : ℝ, |x-2| < δ → |3*x+4-10| < ε := by
  refine ⟨ε/3,by positivity,fun x hx => ?_⟩
  rw [abs_lt] at *; constructor <;> linarith
abbrev LinearChallenge := @exercise_4_2_5_a

theorem exercise_4_2_5_b (ε : ℝ) (he : 0 < ε) : ∃ δ > 0, ∀ x : ℝ, |x| < δ → |x^3| < ε := by
  refine ⟨min 1 ε,lt_min one_pos he,fun x hx => ?_⟩
  obtain ⟨a,b⟩ := lt_min_iff.mp hx
  rw [abs_pow]
  nlinarith [abs_nonneg x,mul_nonneg (sub_nonneg.mpr a.le) (sq_nonneg |x|)]
abbrev CubeChallenge := @exercise_4_2_5_b

theorem exercise_4_2_5_c (ε : ℝ) (he : 0 < ε) : ∃ δ > 0, ∀ x : ℝ, |x-2| < δ → |x^2+x-1-5| < ε := by
  refine ⟨min 1 (ε/6),by positivity,fun x hx => ?_⟩
  obtain ⟨a,b⟩ := lt_min_iff.mp hx
  rw [abs_lt] at a
  rw [show x^2+x-1-5 = (x-2)*(x+3) by ring,abs_mul,abs_of_pos (show 0 < x+3 by linarith)]
  nlinarith [abs_nonneg (x-2)]
abbrev QuadraticChallenge := @exercise_4_2_5_c

theorem exercise_4_2_5_d (ε : ℝ) (he : 0 < ε) : ∃ δ > 0, ∀ x : ℝ, |x-3| < δ → |1/x-1/3| < ε := by
  refine ⟨min 1 ε,lt_min one_pos he,fun x hx => ?_⟩
  obtain ⟨a,b⟩ := lt_min_iff.mp hx
  rw [abs_lt] at *
  have : 0 < x := by linarith
  constructor <;> field_simp <;> nlinarith
abbrev ReciprocalChallenge := @exercise_4_2_5_d

theorem definition_4_3_1 : ContinuousWithinAt f A c ↔
    ∀ ε > 0, ∃ δ > 0, ∀ ⦃x⦄, x ∈ A → |x-c| < δ → |f x-f c| < ε :=
  exercise_4_2_10_a f c (f c) A
abbrev ContinuityDefinition := @definition_4_3_1

theorem theorem_4_3_2_i : ContinuousWithinAt f A c ↔
    ∀ ε > 0, ∃ δ > 0, ∀ ⦃x⦄, x ∈ A → dist x c < δ → dist (f x) (f c) < ε :=
  tendsto_nhdsWithin_nhds
abbrev MetricContinuity := @theorem_4_3_2_i

theorem theorem_4_3_2_ii : ContinuousWithinAt f A c ↔
    ∀ ε > 0, ∃ δ > 0, MapsTo f (A ∩ ball c δ) (ball (f c) ε) := by
  rw [theorem_4_3_2_i]; simp only [MapsTo, mem_inter_iff, mem_ball, and_imp]
abbrev BallContinuity := @theorem_4_3_2_ii

theorem theorem_4_3_2_iii : ContinuousWithinAt f A c ↔
    ∀ u : ℕ → ℝ, Tendsto u atTop (𝓝[A] c) → Tendsto (f ∘ u) atTop (𝓝 (f c)) :=
  theorem_4_2_3
abbrev SequenceContinuity := @theorem_4_3_2_iii

theorem theorem_4_3_2_iv : ContinuousWithinAt f A c ↔ Tendsto f (𝓝[A \ {c}] c) (𝓝 (f c)) :=
  continuousWithinAt_sdiff_self.symm
abbrev PuncturedContinuity := @theorem_4_3_2_iv

theorem corollary_4_3_3 : ¬ ContinuousWithinAt f A c ↔
    ∃ u : ℕ → ℝ, Tendsto u atTop (𝓝[A] c) ∧ ¬ Tendsto (f ∘ u) atTop (𝓝 (f c)) := by
  rw [theorem_4_3_2_iii]; simp only [not_forall,exists_prop]
abbrev BadSequence := @corollary_4_3_3

theorem theorem_4_3_4_i (k : ℝ) (hf : ContinuousWithinAt f A c) :
    ContinuousWithinAt (fun x => k*f x) A c := continuousWithinAt_const.mul hf
abbrev ScalarContinuity := @theorem_4_3_4_i

theorem theorem_4_3_4_ii (hf : ContinuousWithinAt f A c) (hg : ContinuousWithinAt g A c) :
    ContinuousWithinAt (fun x => f x+g x) A c := hf.add hg
abbrev SumContinuity := @theorem_4_3_4_ii

theorem theorem_4_3_4_iii (hf : ContinuousWithinAt f A c) (hg : ContinuousWithinAt g A c) :
    ContinuousWithinAt (fun x => f x*g x) A c := hf.mul hg
abbrev ProductContinuity := @theorem_4_3_4_iii

theorem theorem_4_3_4_iv (hf : ContinuousWithinAt f A c) (hg : ContinuousWithinAt g A c) (h : g c ≠ 0) :
    ContinuousWithinAt (fun x => f x/g x) A c := hf.div hg h
abbrev QuotientContinuity := @theorem_4_3_4_iv

theorem example_4_3_5 (p q : Polynomial ℝ) : Continuous (fun x => p.eval x) ∧
    ContinuousOn (fun x => p.eval x/q.eval x) {x | q.eval x ≠ 0} :=
  ⟨p.continuous,p.continuous.continuousOn.div q.continuous.continuousOn fun _ h => h⟩
abbrev PolynomialAndRational := @example_4_3_5

theorem example_4_3_6 : Continuous (fun x : ℝ => x * Real.sin (1/x)) := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases h : x = 0
  · subst x
    rw [ContinuousAt,zero_mul]
    exact exercise_4_2_7 tendsto_id (M := 1) (Eventually.of_forall fun _ => Real.abs_sin_le_one _)
  · exact continuousAt_id.mul (Real.continuous_sin.continuousAt.comp (continuousAt_const.div continuousAt_id h))
abbrev DampedSine := @example_4_3_6

theorem example_4_3_7 (x : ℝ) : ContinuousAt floorReal x ↔ x ∉ range ((↑) : ℤ → ℝ) := by
  constructor
  · rintro h ⟨z,rfl⟩
    have := tendsto_nhds_unique (h.tendsto.mono_left nhdsWithin_le_nhds)
      (tendsto_floor_left' (α := ℝ) z)
    simp [floorReal] at this
    linarith
  · intro h
    have lo := (Int.floor_le x).lt_of_ne (fun e => h ⟨_,e⟩)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhds lo (Int.lt_floor_add_one x)] with y hy
    exact congrArg (fun n : ℤ => (n:ℝ)) (Int.floor_eq_iff.mpr ⟨hy.1.le,hy.2⟩).symm
abbrev FloorContinuity := @example_4_3_7

theorem example_4_3_8 : ContinuousOn Real.sqrt (Ici 0) := Real.continuous_sqrt.continuousOn
abbrev SquareRootContinuity := @example_4_3_8

theorem theorem_P137L008 : Continuous (fun x : ℝ => Real.sqrt (3*x^2+5)) :=
  (continuous_const.mul (continuous_id.pow 2) |>.add continuous_const).sqrt
abbrev ComposedRoot := @theorem_P137L008

theorem theorem_4_3_9 (hf : ContinuousWithinAt f A c) (hg : ContinuousWithinAt g B (f c)) (h : MapsTo f A B) :
    ContinuousWithinAt (g ∘ f) A c := hg.comp hf h
abbrev CompositionContinuity := @theorem_4_3_9

theorem exercise_4_3_3_a (hf : ContinuousWithinAt f A c) (hg : ContinuousWithinAt g B (f c)) (h : MapsTo f A B) :
    ContinuousWithinAt (g ∘ f) A c := by
  refine theorem_4_3_2_i.mpr fun ε he => ?_
  obtain ⟨r,hr,u⟩ := theorem_4_3_2_i.mp hg ε he
  obtain ⟨d,hd,v⟩ := theorem_4_3_2_i.mp hf r hr
  exact ⟨d,hd,fun _ hx ht => u (h hx) (v hx ht)⟩
abbrev EpsilonComposition := @exercise_4_3_3_a

theorem exercise_4_3_3_b (hf : ContinuousWithinAt f A c) (hg : ContinuousWithinAt g B (f c)) (h : MapsTo f A B) :
    ContinuousWithinAt (g ∘ f) A c :=
  theorem_4_3_2_iii.mpr fun u hu => theorem_4_3_2_iii.mp hg (f ∘ u)
    (((hf.tendsto_nhdsWithin h)).comp hu)
abbrev SequentialComposition := @exercise_4_3_3_b

end Abbott.UnderstandingAnalysis.Chapter04
