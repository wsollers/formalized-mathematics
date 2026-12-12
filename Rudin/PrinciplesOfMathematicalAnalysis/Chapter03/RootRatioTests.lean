import Rudin.PrinciplesOfMathematicalAnalysis.Chapter03.EulerNumber
import Rudin.PrinciplesOfMathematicalAnalysis.Chapter03.SpecialSequences

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter03
open Filter Topology
variable {E : Type*} [NormedAddCommGroup E]

noncomputable def theorem_3_33_roots (a : ℕ → E) (n : ℕ) : ℝ := ‖a n‖^(1/((n:ℝ)+1))
noncomputable abbrev SequenceOfPositiveIndexTermRoots := @theorem_3_33_roots

theorem theorem_3_33_converges [CompleteSpace E] (a : ℕ → E)
    (ha : definition_3_16_upper (theorem_3_33_roots a) < 1) :
    definition_3_21_converges a ∧ Summable (fun n => ‖a n‖) := by
  obtain ⟨q,hq,hq1⟩ := EReal.exists_between_coe_real (max_lt ha (by norm_num : (0:EReal)<1))
  have hq0 : (0:ℝ)<q := EReal.coe_lt_coe_iff.mp ((le_max_right _ _).trans_lt hq)
  have hq1R : q<1 := by exact_mod_cast hq1
  have hroot := (theorem_3_17 (theorem_3_33_roots a)).1.2 q ((le_max_left _ _).trans_lt hq)
  have hbound : ∀ᶠ n in atTop, ‖a n‖ ≤ q^(n+1) := by
    obtain ⟨N,hN⟩ := hroot
    filter_upwards [eventually_ge_atTop N] with n hn
    have h := pow_le_pow_left₀ (Real.rpow_nonneg (norm_nonneg _) _) (EReal.coe_lt_coe_iff.mp (hN n hn)).le (n+1)
    have he := helper_root_power ‖a n‖ (norm_nonneg _) (n+1) (Nat.succ_pos n)
    simp only [Nat.cast_add,Nat.cast_one] at he
    rwa [he] at h
  have hg : Summable (fun n : ℕ => q^(n+1)) := (summable_nat_add_iff 1).mpr
    (summable_geometric_of_lt_one hq0.le hq1R)
  have habs : Summable (fun n => ‖a n‖) := hg.of_norm_bounded_eventually_nat
    (hbound.mono (fun n hn => by simpa only [norm_norm] using hn))
  obtain ⟨s,hs⟩ := habs.of_norm
  exact ⟨⟨s,(helper_series_limit_iff _ _).mpr hs.tendsto_sum_nat⟩,habs⟩
abbrev RootTestBelowOneGivesAbsoluteConvergence := @theorem_3_33_converges

theorem theorem_3_33_diverges (a : ℕ → E)
    (ha : 1 < definition_3_16_upper (theorem_3_33_roots a)) : definition_3_21_diverges a := by
  intro hc
  have ht := ((helper_limit_iff _ _).mp (theorem_3_23_terms a hc)).norm
  simp only [norm_zero] at ht
  have hb : ∀ᶠ n in atTop, (theorem_3_33_roots a n:EReal) ≤ 1 := by
    filter_upwards [ht.eventually_lt_const (by norm_num : (0:ℝ)<1)] with n hn
    have hh := (Real.rpow_lt_one (norm_nonneg _) hn (by positivity : (0:ℝ)<1/((n:ℝ)+1))).le
    simpa only [theorem_3_33_roots,EReal.coe_one] using (EReal.coe_le_coe_iff.mpr hh)
  rw [helper_upper_eq_limsup] at ha
  exact (not_le_of_gt ha) (limsup_le_of_le (by isBoundedDefault) hb)
abbrev RootTestAboveOneGivesDivergence := @theorem_3_33_diverges

theorem helper_p_series_roots (p : ℝ) :
    definition_3_1 (theorem_3_33_roots (fun n : ℕ => 1/((n:ℝ)+1)^p)) 1 := by
  have ht := (helper_limit_iff _ _).mp theorem_3_20c
  have h := (Real.continuousAt_rpow_const 1 (-p) (Or.inl one_ne_zero)).tendsto.comp ht
  apply (helper_limit_iff _ _).mpr
  convert h using 1
  · ext n
    dsimp [theorem_3_33_roots]
    rw [abs_of_pos (by positivity),one_div,← Real.rpow_neg (by positivity)]
    rw [← Real.rpow_mul (by positivity),← Real.rpow_mul (by positivity)]
    congr 1
    ring
  · simp
abbrev PowerSeriesTermRootsConvergeToOne := @helper_p_series_roots

theorem theorem_3_33_boundary :
    (definition_3_16_upper (theorem_3_33_roots (fun n : ℕ => (1:ℝ)/(n+1))) = 1 ∧
      definition_3_21_diverges (fun n : ℕ => (1:ℝ)/(n+1))) ∧
    (definition_3_16_upper (theorem_3_33_roots (fun n : ℕ => 1/((n:ℝ)+1)^(2:ℝ))) = 1 ∧
      definition_3_21_converges (fun n : ℕ => 1/((n:ℝ)+1)^(2:ℝ))) := by
  have h1 := ((examples_3_18c _ _).mp (helper_p_series_roots 1)).1
  have h2 := ((examples_3_18c _ _).mp (helper_p_series_roots 2)).1
  refine ⟨⟨?_,theorem_3_23_harmonic.2⟩,⟨?_,(theorem_3_28 2).mpr (by norm_num)⟩⟩
  · simpa only [Real.rpow_one,EReal.coe_one] using h1
  · simpa only [EReal.coe_one] using h2
abbrev RootTestAtOneIsInconclusive := @theorem_3_33_boundary

theorem theorem_3_33 (a : ℕ → ℂ) :
    (definition_3_16_upper (theorem_3_33_roots a) < 1 → definition_3_21_converges a) ∧
    (1 < definition_3_16_upper (theorem_3_33_roots a) → definition_3_21_diverges a) ∧
    (∃ u v : ℕ → ℝ, definition_3_16_upper (theorem_3_33_roots u) = 1 ∧
      definition_3_16_upper (theorem_3_33_roots v) = 1 ∧
      definition_3_21_converges u ∧ definition_3_21_diverges v) := by
  refine ⟨fun h => (theorem_3_33_converges a h).1,theorem_3_33_diverges a,?_⟩
  exact ⟨_,_,theorem_3_33_boundary.2.1,theorem_3_33_boundary.1.1,
    theorem_3_33_boundary.2.2,theorem_3_33_boundary.1.2⟩
abbrev RootTestForComplexSeries := @theorem_3_33

theorem theorem_3_34_converges [CompleteSpace E] (a : ℕ → E)
    (hne : ∀ᶠ n in atTop, a n ≠ 0)
    (ha : definition_3_16_upper (fun n => ‖a (n+1)‖/‖a n‖) < 1) :
    definition_3_21_converges a ∧ Summable (fun n => ‖a n‖) := by
  obtain ⟨q,hq,hq1⟩ := EReal.exists_between_coe_real ha
  have hq1R : q<1 := by exact_mod_cast hq1
  obtain ⟨N,hN⟩ := (theorem_3_17 (fun n => ‖a (n+1)‖/‖a n‖)).1.2 q hq
  have hbound : ∀ᶠ n in atTop, ‖a (n+1)‖ ≤ q*‖a n‖ := by
    filter_upwards [hne,eventually_ge_atTop N] with n hn hnN
    exact ((div_le_iff₀ (norm_pos_iff.mpr hn)).mp (EReal.coe_lt_coe_iff.mp (hN n hnN)).le)
  have habs : Summable (fun n => ‖a n‖) := summable_of_ratio_norm_eventually_le hq1R
    (hbound.mono (fun n hn => by simpa only [norm_norm] using hn))
  obtain ⟨s,hs⟩ := habs.of_norm
  exact ⟨⟨s,(helper_series_limit_iff _ _).mpr hs.tendsto_sum_nat⟩,habs⟩
abbrev RatioUpperLimitBelowOneGivesAbsoluteConvergence := @theorem_3_34_converges

theorem theorem_3_34_diverges (a : ℕ → E) (hne : ∀ᶠ n in atTop, a n ≠ 0)
    (ha : ∀ᶠ n in atTop, 1 ≤ ‖a (n+1)‖/‖a n‖) : definition_3_21_diverges a := by
  intro hc
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hne.and ha)
  have hmon : Monotone (fun n => ‖a (N+n)‖) := by
    apply monotone_nat_of_le_succ
    intro n
    have h := (le_div_iff₀ (norm_pos_iff.mpr (hN (N+n) (by omega)).1)).mp (hN (N+n) (by omega)).2
    simpa only [one_mul,Nat.add_assoc] using h
  have ht := (((helper_limit_iff _ _).mp (theorem_3_23_terms a hc)).norm).comp
    (tendsto_add_atTop_nat N)
  have ht' : Tendsto (fun n => ‖a (N+n)‖) atTop (𝓝 0) := by
    simpa only [Function.comp_def,norm_zero,Nat.add_comm] using ht
  have hb : ‖a N‖ ≤ 0 := ge_of_tendsto' ht' (fun n => by simpa using hmon (Nat.zero_le n))
  exact (not_le_of_gt (norm_pos_iff.mpr (hN N le_rfl).1)) hb
abbrev EventuallyNondecreasingNonzeroTermsForceDivergence := @theorem_3_34_diverges

theorem helper_p_series_ratios (p : ℝ) :
    definition_3_1 (fun n : ℕ => ‖1/((n:ℝ)+2)^p‖/‖1/((n:ℝ)+1)^p‖) 1 := by
  have hrec := (tendsto_one_div_add_atTop_nhds_zero_nat : Tendsto (fun n : ℕ => (1:ℝ)/(n+1)) atTop (𝓝 0)).comp
    (tendsto_add_atTop_nat 1)
  have hq : Tendsto (fun n : ℕ => ((n:ℝ)+1)/((n:ℝ)+2)) atTop (𝓝 1) := by
    have hh := (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1:ℝ)) atTop (𝓝 1)).sub hrec
    simp only [sub_zero,Function.comp_def,Nat.cast_add,Nat.cast_one] at hh
    apply hh.congr
    intro n
    field_simp
    ring
  have ht := (Real.continuousAt_rpow_const 1 p (Or.inl one_ne_zero)).tendsto.comp hq
  apply (helper_limit_iff _ _).mpr
  convert ht using 1
  · ext n
    dsimp
    rw [abs_of_pos (by positivity),abs_of_pos (by positivity),
      Real.div_rpow (by positivity) (by positivity)]
    field_simp
  · simp
abbrev PowerSeriesTermRatiosConvergeToOne := @helper_p_series_ratios

theorem theorem_3_34_boundary :
    ∃ u v : ℕ → ℝ,
      (∀ n, u n ≠ 0 ∧ v n ≠ 0) ∧
      definition_3_1 (fun n => ‖u (n+1)‖/‖u n‖) 1 ∧
      definition_3_1 (fun n => ‖v (n+1)‖/‖v n‖) 1 ∧
      definition_3_21_converges u ∧ definition_3_21_diverges v := by
  refine ⟨(fun n : ℕ => 1/((n:ℝ)+1)^(2:ℝ)),(fun n : ℕ => 1/((n:ℝ)+1)),?_,?_,?_,
    (theorem_3_28 2).mpr (by norm_num),theorem_3_23_harmonic.2⟩
  · intro n; constructor <;> positivity
  · simpa only [Nat.cast_add,Nat.cast_one,add_assoc,one_add_one_eq_two] using helper_p_series_ratios 2
  · simpa only [Nat.cast_add,Nat.cast_one,add_assoc,one_add_one_eq_two,Real.rpow_one] using helper_p_series_ratios 1
abbrev RatioTestAtOneIsInconclusive := @theorem_3_34_boundary

theorem theorem_3_34 (a : ℕ → ℂ) (hne : ∀ᶠ n in atTop, a n ≠ 0) :
    (definition_3_16_upper (fun n => ‖a (n+1)‖/‖a n‖) < 1 → definition_3_21_converges a) ∧
    ((∀ᶠ n in atTop, 1 ≤ ‖a (n+1)‖/‖a n‖) → definition_3_21_diverges a) ∧
    (∃ u v : ℕ → ℝ, (∀ n, u n ≠ 0 ∧ v n ≠ 0) ∧
      definition_3_1 (fun n => ‖u (n+1)‖/‖u n‖) 1 ∧
      definition_3_1 (fun n => ‖v (n+1)‖/‖v n‖) 1 ∧
      definition_3_21_converges u ∧ definition_3_21_diverges v) :=
  ⟨fun h => (theorem_3_34_converges a hne h).1,theorem_3_34_diverges a hne,theorem_3_34_boundary⟩
abbrev RatioTestForComplexSeries := @theorem_3_34

theorem helper_ratio_majorant_initial_equality (a : ℕ → E) (β : ℝ) (hβ : 0 < β) (N : ℕ) :
    ‖a N‖/β^N*β^N = ‖a N‖ ∧ ¬ ‖a N‖ < ‖a N‖/β^N*β^N := by
  have h : ‖a N‖/β^N*β^N = ‖a N‖ := div_mul_cancel₀ _ (ne_of_gt (pow_pos hβ N))
  exact ⟨h,by rw [h]; exact lt_irrefl _⟩
abbrev RatioGeometricMajorantIsEqualityAtInitialIndex := @helper_ratio_majorant_initial_equality

theorem theorem_3_34_majorant (a : ℕ → E) (β : ℝ) (hβ : 0 < β) (N : ℕ)
    (hstep : ∀ n ≥ N, ‖a (n+1)‖ < β*‖a n‖) :
    (∀ n ≥ N, ‖a n‖ ≤ ‖a N‖/β^N*β^n) ∧
    (∀ n > N, ‖a n‖ < ‖a N‖/β^N*β^n) := by
  have hb : ∀ n ≥ N, ‖a n‖ ≤ ‖a N‖/β^N*β^n := by
    intro n hn
    induction n,hn using Nat.le_induction with
    | base => rw [(helper_ratio_majorant_initial_equality a β hβ N).1]
    | succ n hn ih =>
      calc
        _ ≤ β*‖a n‖ := (hstep n hn).le
        _ ≤ β*(‖a N‖/β^N*β^n) := mul_le_mul_of_nonneg_left ih hβ.le
        _ = _ := by rw [pow_succ]; ring
  refine ⟨hb,fun n hn => ?_⟩
  have hn1 : N ≤ n-1 := by omega
  have he : n-1+1=n := by omega
  have hh := (hstep (n-1) hn1).trans_le (mul_le_mul_of_nonneg_left (hb (n-1) hn1) hβ.le)
  rw [he] at hh
  calc
    _ < β*(‖a N‖/β^N*β^(n-1)) := hh
    _ = _ := by
      rw [show β^n = β^(n-1)*β by rw [← pow_succ,he]]
      ring
abbrev CorrectedRatioGeometricMajorant := @theorem_3_34_majorant

end Rudin.PrinciplesOfMathematicalAnalysis.Chapter03
