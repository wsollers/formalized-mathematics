import Rudin.PrinciplesOfMathematicalAnalysis.Chapter03.RootExamples
namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter03
open Filter Topology

theorem helper_weighted_geometric_root_limit (C β : ℝ) (hC : 0<C) (hβ : 0<β) :
    definition_3_1 (fun n : ℕ => (C*β^n)^(1/((n:ℝ)+1))) β := by
  have ht := (tendsto_one_div_add_atTop_nhds_zero_nat : Tendsto (fun n : ℕ => (1:ℝ)/((n:ℝ)+1)) atTop (𝓝 0))
  have hCroot := (Real.continuousAt_const_rpow (b := 0) (ne_of_gt hC)).tendsto.comp ht
  have hq : Tendsto (fun n : ℕ => (n:ℝ)/((n:ℝ)+1)) atTop (𝓝 1) := by
    have hh := (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1:ℝ)) atTop (𝓝 1)).sub ht
    simp only [sub_zero] at hh
    apply hh.congr
    intro n
    field_simp
    ring
  have hβroot := (Real.continuousAt_const_rpow (b := 1) (ne_of_gt hβ)).tendsto.comp hq
  have hh := hCroot.mul hβroot
  simp only [Real.rpow_zero,Real.rpow_one,one_mul] at hh
  apply (helper_limit_iff _ _).mpr
  apply hh.congr
  intro n
  dsimp only [Function.comp_def]
  rw [Real.mul_rpow hC.le (pow_nonneg hβ.le n),← Real.rpow_natCast_mul hβ.le]
  congr 2
  ring
abbrev NthRootsOfWeightedGeometricSequences := @helper_weighted_geometric_root_limit

theorem helper_nonnegative_upper_lower_limits (u : ℕ → ℝ) (hu : ∀ n, 0 ≤ u n) :
    (0:EReal) ≤ definition_3_16_lower u ∧ (0:EReal) ≤ definition_3_16_upper u := by
  have h := theorem_3_19 (fun _ => 0) u 0 (fun n _ => hu n)
  have hz := (examples_3_18c (fun _ => 0) 0).mp ((helper_limit_iff _ _).mpr tendsto_const_nhds)
  simpa only [hz.1,hz.2,EReal.coe_zero] using h
abbrev NonnegativeSequencesHaveNonnegativeExtendedLimits := @helper_nonnegative_upper_lower_limits

theorem theorem_3_37_minorant (c : ℕ → ℝ) (_hc : ∀ n, 0<c n) (β : ℝ) (hβ : 0<β) (N : ℕ)
    (hstep : ∀ n ≥ N, β*c n ≤ c (n+1)) :
    ∀ n ≥ N, c N/β^N*β^n ≤ c n := by
  intro n hn
  induction n,hn using Nat.le_induction with
  | base => rw [div_mul_cancel₀ _ (ne_of_gt (pow_pos hβ N))]
  | succ n hn ih =>
    calc
      _ = β*(c N/β^N*β^n) := by rw [pow_succ]; ring
      _ ≤ β*c n := mul_le_mul_of_nonneg_left ih hβ.le
      _ ≤ _ := hstep n hn
abbrev EventualRatioLowerBoundGivesGeometricMinorant := @theorem_3_37_minorant

theorem theorem_3_37_upper (c : ℕ → ℝ) (hc : ∀ n, 0<c n) :
    definition_3_16_upper (theorem_3_33_roots c) ≤ definition_3_16_upper (fun n => c (n+1)/c n) := by
  by_contra! h
  obtain ⟨β,hlo,hhi⟩ := EReal.exists_between_coe_real h
  have hβ : 0<β := EReal.coe_lt_coe_iff.mp
    ((helper_nonnegative_upper_lower_limits _ (fun n => div_nonneg (hc _).le (hc _).le)).2.trans_lt hlo)
  obtain ⟨N,hN⟩ := (theorem_3_17 (fun n => c (n+1)/c n)).1.2 β hlo
  have hstep : ∀ n ≥ N, ‖c (n+1)‖ < β*‖c n‖ := by
    intro n hn
    simpa only [Real.norm_eq_abs,abs_of_pos (hc _)] using
      (div_lt_iff₀ (hc n)).mp (EReal.coe_lt_coe_iff.mp (hN n hn))
  have hcN := hc N
  have hb := (theorem_3_34_majorant c β hβ N hstep).1
  have hcmp := theorem_3_19 (theorem_3_33_roots c)
    (fun n => (c N/β^N*β^n)^(1/((n:ℝ)+1))) N (fun n hn =>
      Real.rpow_le_rpow (norm_nonneg _) (by simpa only [Real.norm_eq_abs,abs_of_pos (hc N)] using hb n hn) (by positivity))
  have ht := helper_weighted_geometric_root_limit (c N/β^N) β (by positivity) hβ
  have he := ((examples_3_18c _ _).mp ht).1
  rw [he] at hcmp
  exact (not_le_of_gt hhi) hcmp.2
abbrev RootUpperLimitBoundedByRatioUpperLimit := @theorem_3_37_upper

theorem theorem_3_37_lower (c : ℕ → ℝ) (hc : ∀ n, 0<c n) :
    definition_3_16_lower (fun n => c (n+1)/c n) ≤ definition_3_16_lower (theorem_3_33_roots c) := by
  by_contra! h
  obtain ⟨β,hlo,hhi⟩ := EReal.exists_between_coe_real h
  have hβ : 0<β := EReal.coe_lt_coe_iff.mp
    ((helper_nonnegative_upper_lower_limits _ (fun n => Real.rpow_nonneg (norm_nonneg _) _)).1.trans_lt hlo)
  obtain ⟨N,hN⟩ := (theorem_3_17 (fun n => c (n+1)/c n)).2.2 β hhi
  have hstep : ∀ n ≥ N, β*c n ≤ c (n+1) := by
    intro n hn
    exact ((lt_div_iff₀ (hc n)).mp (EReal.coe_lt_coe_iff.mp (hN n hn))).le
  have hcN := hc N
  have hb := theorem_3_37_minorant c hc β hβ N hstep
  have hcmp := theorem_3_19 (fun n => (c N/β^N*β^n)^(1/((n:ℝ)+1))) (theorem_3_33_roots c) N (fun n hn =>
    Real.rpow_le_rpow (by positivity) (by simpa only [Real.norm_eq_abs,abs_of_pos (hc n)] using hb n hn) (by positivity))
  have ht := helper_weighted_geometric_root_limit (c N/β^N) β (by positivity) hβ
  have he := ((examples_3_18c _ _).mp ht).2
  rw [he] at hcmp
  exact (not_le_of_gt hlo) hcmp.1
abbrev RatioLowerLimitBoundedByRootLowerLimit := @theorem_3_37_lower

theorem theorem_3_37 (c : ℕ → ℝ) (hc : ∀ n, 0<c n) :
    definition_3_16_lower (fun n => c (n+1)/c n) ≤ definition_3_16_lower (theorem_3_33_roots c) ∧
    definition_3_16_upper (theorem_3_33_roots c) ≤ definition_3_16_upper (fun n => c (n+1)/c n) :=
  ⟨theorem_3_37_lower c hc,theorem_3_37_upper c hc⟩
abbrev RatioAndRootUpperLowerLimitInequalities := @theorem_3_37

theorem helper_eventual_nonzero_root_ratio (a : ℕ → ℂ) (ha : ∀ᶠ n in atTop, a n ≠ 0) :
    definition_3_16_upper (theorem_3_33_roots a) ≤ definition_3_16_upper (fun n => ‖a (n+1)‖/‖a n‖) := by
  let c : ℕ → ℝ := fun n => if a n = 0 then 1 else ‖a n‖
  have hc : ∀ n, 0<c n := by
    intro n
    dsimp [c]
    split_ifs with hn
    · norm_num
    · exact norm_pos_iff.mpr hn
  have hr : definition_3_16_upper (theorem_3_33_roots c) = definition_3_16_upper (theorem_3_33_roots a) := by
    simp only [helper_upper_eq_limsup]
    apply limsup_congr
    filter_upwards [ha] with n hn
    simp only [theorem_3_33_roots,c,if_neg hn,norm_norm]
  have hq : definition_3_16_upper (fun n => c (n+1)/c n) = definition_3_16_upper (fun n => ‖a (n+1)‖/‖a n‖) := by
    simp only [helper_upper_eq_limsup]
    apply limsup_congr
    filter_upwards [ha,(tendsto_add_atTop_nat 1).eventually ha] with n hn hn1
    simp only [c,if_neg hn,if_neg hn1]
  simpa only [hr,hq] using theorem_3_37_upper c hc
abbrev EventualNonzeroComplexRatioRootComparison := @helper_eventual_nonzero_root_ratio

theorem remarks_3_36_convergence (a : ℕ → ℂ) (ha : ∀ᶠ n in atTop, a n ≠ 0) :
    (definition_3_16_upper (fun n => ‖a (n+1)‖/‖a n‖) < 1 →
      definition_3_16_upper (theorem_3_33_roots a) < 1) ∧
    (definition_3_16_upper (theorem_3_33_roots a) = 1 →
      ¬ definition_3_16_upper (fun n => ‖a (n+1)‖/‖a n‖) < 1) := by
  have h := helper_eventual_nonzero_root_ratio a ha
  exact ⟨fun hq => h.trans_lt hq,fun he hq => by rw [he] at h; exact not_le_of_gt hq h⟩
abbrev RootTestDominatesRatioConvergenceCriterion := @remarks_3_36_convergence

theorem remarks_3_36_root_nonvanishing (a : ℕ → ℂ)
    (ha : 1 < definition_3_16_upper (theorem_3_33_roots a)) : ¬ definition_3_1 a 0 := by
  intro hc
  have ht := ((helper_limit_iff _ _).mp hc).norm
  simp only [norm_zero] at ht
  have hb : ∀ᶠ n in atTop, (theorem_3_33_roots a n:EReal) ≤ 1 := by
    filter_upwards [ht.eventually_lt_const (by norm_num : (0:ℝ)<1)] with n hn
    have hh := (Real.rpow_lt_one (norm_nonneg _) hn (by positivity : (0:ℝ)<1/((n:ℝ)+1))).le
    simpa only [theorem_3_33_roots,EReal.coe_one] using (EReal.coe_le_coe_iff.mpr hh)
  rw [helper_upper_eq_limsup] at ha
  exact (not_le_of_gt ha) (limsup_le_of_le (by isBoundedDefault) hb)
abbrev RootDivergenceCriterionPreventsTermsVanishing := @remarks_3_36_root_nonvanishing

theorem remarks_3_36_ratio_nonvanishing (a : ℕ → ℂ) (hne : ∀ᶠ n in atTop, a n ≠ 0)
    (ha : ∀ᶠ n in atTop, 1 ≤ ‖a (n+1)‖/‖a n‖) : ¬ definition_3_1 a 0 := by
  intro hc
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hne.and ha)
  have hmon : Monotone (fun n => ‖a (N+n)‖) := by
    apply monotone_nat_of_le_succ
    intro n
    have h := (le_div_iff₀ (norm_pos_iff.mpr (hN (N+n) (by omega)).1)).mp (hN (N+n) (by omega)).2
    simpa only [one_mul,Nat.add_assoc] using h
  have ht := (((helper_limit_iff _ _).mp hc).norm).comp (tendsto_add_atTop_nat N)
  have ht' : Tendsto (fun n => ‖a (N+n)‖) atTop (𝓝 0) := by
    simpa only [Function.comp_def,norm_zero,Nat.add_comm] using ht
  have hb : ‖a N‖ ≤ 0 := ge_of_tendsto' ht' (fun n => by simpa using hmon (Nat.zero_le n))
  exact (not_le_of_gt (norm_pos_iff.mpr (hN N le_rfl).1)) hb
abbrev RatioDivergenceCriterionPreventsTermsVanishing := @remarks_3_36_ratio_nonvanishing

theorem helper_root_inconclusive_ratio_diverges :
    definition_3_16_upper (theorem_3_33_roots (fun _ : ℕ => (1:ℂ))) = 1 ∧
    (∀ _n : ℕ, 1 ≤ ‖(1:ℂ)‖/‖(1:ℂ)‖) ∧ definition_3_21_diverges (fun _ : ℕ => (1:ℂ)) := by
  have ht : definition_3_1 (theorem_3_33_roots (fun _ : ℕ => (1:ℂ))) 1 := by
    apply (helper_limit_iff _ _).mpr
    change Tendsto (fun n : ℕ => ‖(1:ℂ)‖^(1/((n:ℝ)+1))) atTop (𝓝 1)
    simpa only [norm_one,Real.one_rpow] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1:ℝ)) atTop (𝓝 1))
  refine ⟨?_,fun n => by norm_num,?_⟩
  · simpa only [EReal.coe_one] using ((examples_3_18c _ _).mp ht).1
  · apply theorem_3_34_diverges
    · exact Eventually.of_forall (fun _ => one_ne_zero)
    · exact Eventually.of_forall (fun _ => by norm_num)
abbrev RootInconclusiveButRatioDivergentCounterexample := @helper_root_inconclusive_ratio_diverges

theorem remarks_3_36 (a : ℕ → ℂ) (ha : ∀ᶠ n in atTop, a n ≠ 0) :
    (definition_3_16_upper (fun n => ‖a (n+1)‖/‖a n‖) < 1 →
      definition_3_16_upper (theorem_3_33_roots a) < 1) ∧
    (1 < definition_3_16_upper (theorem_3_33_roots a) → ¬ definition_3_1 a 0) ∧
    ((∀ᶠ n in atTop, 1 ≤ ‖a (n+1)‖/‖a n‖) → ¬ definition_3_1 a 0) :=
  ⟨(remarks_3_36_convergence a ha).1,remarks_3_36_root_nonvanishing a,remarks_3_36_ratio_nonvanishing a ha⟩
abbrev RootTestDominatesRatioTestAndDivergenceObstructsVanishing := @remarks_3_36

end Rudin.PrinciplesOfMathematicalAnalysis.Chapter03
