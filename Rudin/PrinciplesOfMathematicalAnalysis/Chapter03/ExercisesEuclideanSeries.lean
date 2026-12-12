import Rudin.PrinciplesOfMathematicalAnalysis.Chapter03.ExercisesCesaro
namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter03
open Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 800000

noncomputable def helper_euclidean_axis (k : ℕ) (hk : 0<k) : ℝ →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin k) where
  toFun := PiLp.single (β := fun _ : Fin k => ℝ) 2 (⟨0,hk⟩ : Fin k)
  map_add' := fun _ _ => PiLp.single_add (β := fun _ : Fin k => ℝ) 2 (⟨0,hk⟩ : Fin k)
  map_smul' := by
    intro r x
    ext j
    simp [PiLp.single_apply]
  norm_map' := by
    intro x
    change ‖PiLp.single (β := fun _ : Fin k => ℝ) 2 (⟨0,hk⟩ : Fin k) x‖ = ‖x‖
    exact PiLp.norm_single 2 (fun _ : Fin k => ℝ) ⟨0,hk⟩ x
noncomputable abbrev IsometricEmbeddingIntoFirstEuclideanCoordinate := @helper_euclidean_axis

theorem helper_axis_series_iff (k : ℕ) (hk : 0<k) (a : ℕ → ℝ) :
    definition_3_21_converges (fun n => helper_euclidean_axis k hk (a n)) ↔ definition_3_21_converges a := by
  rw [helper_series_cauchy_iff,helper_series_cauchy_iff,Metric.cauchySeq_iff,Metric.cauchySeq_iff]
  simp only [← map_sum,dist_eq_norm,← map_sub,LinearIsometry.norm_map]
abbrev CoordinateEmbeddingPreservesOrderedSeriesConvergence := @helper_axis_series_iff

def exercise_3_15_series (k : ℕ) (a : ℕ → EuclideanSpace ℝ (Fin k)) (s : EuclideanSpace ℝ (Fin k)) : Prop :=
  definition_3_21 a s
abbrev EuclideanSeriesAsLimitsOfPartialSums := @exercise_3_15_series

def exercise_3_15_absolute (k : ℕ) (a : ℕ → EuclideanSpace ℝ (Fin k)) : Prop := absolute_convergence a
abbrev AbsoluteConvergenceOfEuclideanSeries := @exercise_3_15_absolute

theorem exercise_3_15_cauchy (k : ℕ) (a : ℕ → EuclideanSpace ℝ (Fin k)) :
    definition_3_21_converges a ↔ ∀ ε>(0:ℝ),∃ N,∀ n m : ℕ,N≤n → n≤m → ‖∑ i ∈ Finset.Ico n m,a i‖≤ε :=
  theorem_3_22 a
abbrev EuclideanSeriesCauchyCriterion := @exercise_3_15_cauchy

theorem exercise_3_15_terms (k : ℕ) (a : ℕ → EuclideanSpace ℝ (Fin k))
    (ha : definition_3_21_converges a) : definition_3_1 a 0 := theorem_3_23_terms a ha
abbrev ConvergentEuclideanSeriesTermsVanish := @exercise_3_15_terms

theorem exercise_3_15_comparison (k : ℕ) (a : ℕ → EuclideanSpace ℝ (Fin k)) (c : ℕ → ℝ)
    (hc : definition_3_21_converges c) (h : ∀ᶠ n in atTop,‖a n‖≤c n) : definition_3_21_converges a :=
  theorem_3_25a a c hc h
abbrev EuclideanSeriesComparisonTest := @exercise_3_15_comparison

theorem exercise_3_15_root (k : ℕ) (a : ℕ → EuclideanSpace ℝ (Fin k)) :
    (definition_3_16_upper (theorem_3_33_roots a)<1 → definition_3_21_converges a ∧ Summable (fun n => ‖a n‖)) ∧
    (1<definition_3_16_upper (theorem_3_33_roots a) → definition_3_21_diverges a) :=
  ⟨theorem_3_33_converges a,theorem_3_33_diverges a⟩
abbrev EuclideanSeriesRootTest := @exercise_3_15_root

theorem exercise_3_15_ratio (k : ℕ) (a : ℕ → EuclideanSpace ℝ (Fin k)) (hne : ∀ᶠ n in atTop,a n ≠ 0) :
    (definition_3_16_upper (fun n => ‖a (n+1)‖/‖a n‖)<1 → definition_3_21_converges a ∧ Summable (fun n => ‖a n‖)) ∧
    ((∀ᶠ n in atTop,1≤‖a (n+1)‖/‖a n‖) → definition_3_21_diverges a) :=
  ⟨theorem_3_34_converges a hne,theorem_3_34_diverges a hne⟩
abbrev EuclideanSeriesRatioTest := @exercise_3_15_ratio

theorem exercise_3_15_dirichlet (k : ℕ) (a : ℕ → EuclideanSpace ℝ (Fin k)) (b : ℕ → ℝ)
    (hA : sequence_bounded (fun n => ∑ i ∈ Finset.range n,a i))
    (hb : Antitone b) (hb0 : definition_3_1 b 0) : definition_3_21_converges (fun n => b n • a n) := by
  have hbounded := (Chapter02.helper_bounded_iff _).mp hA
  obtain ⟨M,hM⟩ := hbounded.exists_norm_le
  apply (helper_series_cauchy_iff _).mpr
  exact hb.cauchySeq_series_mul_of_tendsto_zero_of_bounded ((helper_limit_iff _ _).mp hb0)
    (fun n => hM _ ⟨n,rfl⟩)
abbrev EuclideanSeriesDirichletTest := @exercise_3_15_dirichlet

theorem exercise_3_15_absolute_implies (k : ℕ) (a : ℕ → EuclideanSpace ℝ (Fin k))
    (ha : absolute_convergence a) : definition_3_21_converges a := theorem_3_45 a ha
abbrev AbsoluteEuclideanConvergenceImpliesConvergence := @exercise_3_15_absolute_implies

theorem exercise_3_15_algebra (k : ℕ) (a b : ℕ → EuclideanSpace ℝ (Fin k))
    (A B : EuclideanSpace ℝ (Fin k)) (c : ℝ) (ha : definition_3_21 a A) (hb : definition_3_21 b B) :
    definition_3_21 (fun n => a n+b n) (A+B) ∧ definition_3_21 (fun n => c • a n) (c • A) := by
  constructor
  · apply (helper_series_limit_iff _ _).mpr
    simpa only [Finset.sum_add_distrib] using ((helper_series_limit_iff _ _).mp ha).add ((helper_series_limit_iff _ _).mp hb)
  · apply (helper_series_limit_iff _ _).mpr
    simpa only [← Finset.smul_sum] using ((helper_series_limit_iff _ _).mp ha).const_smul c
abbrev AdditionAndScalingOfEuclideanSeries := @exercise_3_15_algebra

theorem exercise_3_15_rearrangements (k : ℕ) (a : ℕ → EuclideanSpace ℝ (Fin k))
    (s : EuclideanSpace ℝ (Fin k)) (ha : absolute_convergence a) (hs : definition_3_21 a s) (e : Equiv.Perm ℕ) :
    absolute_convergence (definition_3_52 a e) ∧ definition_3_21 (definition_3_52 a e) s := theorem_3_55 a s ha hs e
abbrev AbsoluteEuclideanRearrangementsPreserveTheSum := @exercise_3_15_rearrangements

theorem exercise_3_15_root_boundary (k : ℕ) (hk : 0 < k) :
    ∃ u v : ℕ → EuclideanSpace ℝ (Fin k),
      definition_3_16_upper (theorem_3_33_roots u) = 1 ∧
      definition_3_16_upper (theorem_3_33_roots v) = 1 ∧
      definition_3_21_converges u ∧ definition_3_21_diverges v := by
  have he (a : ℕ → ℝ) : theorem_3_33_roots (fun n => helper_euclidean_axis k hk (a n)) = theorem_3_33_roots a := by
    funext n
    simp only [theorem_3_33_roots,LinearIsometry.norm_map]
  refine ⟨(fun n => helper_euclidean_axis k hk (1/((n:ℝ)+1)^(2:ℝ))),
    (fun n => helper_euclidean_axis k hk ((1:ℝ)/(n+1))), ?_, ?_, ?_, ?_⟩
  · simpa only [he] using theorem_3_33_boundary.2.1
  · simpa only [he] using theorem_3_33_boundary.1.1
  · exact (helper_axis_series_iff k hk _).mpr theorem_3_33_boundary.2.2
  · exact fun h => theorem_3_33_boundary.1.2 ((helper_axis_series_iff k hk _).mp h)
abbrev EuclideanRootTestBoundaryIsInconclusive := @exercise_3_15_root_boundary

theorem exercise_3_15_ratio_boundary (k : ℕ) (hk : 0 < k) :
    ∃ u v : ℕ → EuclideanSpace ℝ (Fin k),
      (∀ n, u n ≠ 0 ∧ v n ≠ 0) ∧
      definition_3_1 (fun n => ‖u (n+1)‖/‖u n‖) 1 ∧
      definition_3_1 (fun n => ‖v (n+1)‖/‖v n‖) 1 ∧
      definition_3_21_converges u ∧ definition_3_21_diverges v := by
  obtain ⟨u,v,hne,hu,hv,hcu,hdv⟩ := theorem_3_34_boundary
  refine ⟨(fun n => helper_euclidean_axis k hk (u n)),
    (fun n => helper_euclidean_axis k hk (v n)), ?_, ?_, ?_,
    (helper_axis_series_iff k hk _).mpr hcu,
    fun h => hdv ((helper_axis_series_iff k hk _).mp h)⟩
  · intro n
    constructor
    · exact fun h => (hne n).1 ((helper_euclidean_axis k hk).injective (by simpa using h))
    · exact fun h => (hne n).2 ((helper_euclidean_axis k hk).injective (by simpa using h))
  · simpa only [LinearIsometry.norm_map] using hu
  · simpa only [LinearIsometry.norm_map] using hv
abbrev EuclideanRatioTestBoundaryIsInconclusive := @exercise_3_15_ratio_boundary

theorem exercise_3_15_terms_converse (k : ℕ) (hk : 0 < k) :
    ∃ a : ℕ → EuclideanSpace ℝ (Fin k), definition_3_1 a 0 ∧ definition_3_21_diverges a := by
  refine ⟨fun n => helper_euclidean_axis k hk ((1:ℝ)/(n+1)), ?_, ?_⟩
  · apply (helper_limit_iff _ _).mpr
    simpa only [Function.comp_def,map_zero] using
      ((helper_euclidean_axis k hk).continuous.tendsto 0).comp
        ((helper_limit_iff _ _).mp theorem_3_23_harmonic.1)
  · exact fun h => theorem_3_23_harmonic.2 ((helper_axis_series_iff k hk _).mp h)
abbrev VanishingEuclideanTermsDoNotEnsureConvergence := @exercise_3_15_terms_converse

theorem exercise_3_15 (k : ℕ) (a b : ℕ → EuclideanSpace ℝ (Fin k))
    (c : ℕ → ℝ) (A B : EuclideanSpace ℝ (Fin k)) (r : ℝ) (e : Equiv.Perm ℕ) :
    (definition_3_21_converges a ↔ ∀ ε > (0:ℝ), ∃ N, ∀ n m : ℕ, N ≤ n → n ≤ m → ‖∑ i ∈ Finset.Ico n m,a i‖ ≤ ε) ∧
    (definition_3_21_converges a → definition_3_1 a 0) ∧
    (definition_3_21_converges c → (∀ᶠ n in atTop, ‖a n‖ ≤ c n) → definition_3_21_converges a) ∧
    (definition_3_16_upper (theorem_3_33_roots a) < 1 → definition_3_21_converges a ∧ Summable (fun n => ‖a n‖)) ∧
    (1 < definition_3_16_upper (theorem_3_33_roots a) → definition_3_21_diverges a) ∧
    ((∀ᶠ n in atTop,a n ≠ 0) → definition_3_16_upper (fun n => ‖a (n+1)‖/‖a n‖) < 1 → definition_3_21_converges a ∧ Summable (fun n => ‖a n‖)) ∧
    ((∀ᶠ n in atTop,a n ≠ 0) → (∀ᶠ n in atTop,1 ≤ ‖a (n+1)‖/‖a n‖) → definition_3_21_diverges a) ∧
    (sequence_bounded (fun n => ∑ i ∈ Finset.range n,a i) → Antitone c → definition_3_1 c 0 → definition_3_21_converges (fun n => c n • a n)) ∧
    (absolute_convergence a → definition_3_21_converges a) ∧
    (definition_3_21 a A → definition_3_21 b B → definition_3_21 (fun n => a n+b n) (A+B) ∧ definition_3_21 (fun n => r • a n) (r • A)) ∧
    (absolute_convergence a → definition_3_21 a A → absolute_convergence (definition_3_52 a e) ∧ definition_3_21 (definition_3_52 a e) A) := by
  exact ⟨exercise_3_15_cauchy k a,exercise_3_15_terms k a,
    exercise_3_15_comparison k a c,(exercise_3_15_root k a).1,(exercise_3_15_root k a).2,
    (fun h => (exercise_3_15_ratio k a h).1),(fun h => (exercise_3_15_ratio k a h).2),
    exercise_3_15_dirichlet k a c,exercise_3_15_absolute_implies k a,
    exercise_3_15_algebra k a b A B r,fun h hs => exercise_3_15_rearrangements k a A h hs e⟩
abbrev SeriesTestsExtendToEuclideanSpaces := @exercise_3_15

end Rudin.PrinciplesOfMathematicalAnalysis.Chapter03

