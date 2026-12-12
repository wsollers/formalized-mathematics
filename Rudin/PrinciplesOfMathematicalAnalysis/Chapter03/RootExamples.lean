import Rudin.PrinciplesOfMathematicalAnalysis.Chapter03.RootRatioTests
namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter03
open Filter Topology

theorem helper_eventually_even_odd (P : ℕ → Prop)
    (he : ∀ᶠ n in atTop, P (2*n)) (ho : ∀ᶠ n in atTop, P (2*n+1)) : ∀ᶠ n in atTop, P n := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp he
  obtain ⟨M,hM⟩ := eventually_atTop.mp ho
  filter_upwards [eventually_ge_atTop (2*max N M)] with n hn
  rcases Nat.mod_two_eq_zero_or_one n with h | h
  · have he : n = 2*(n/2) := by omega
    rw [he]
    exact hN (n/2) (by omega)
  · have he : n = 2*(n/2)+1 := by omega
    rw [he]
    exact hM (n/2) (by omega)
abbrev EventualBoundsMergeAcrossParity := @helper_eventually_even_odd

theorem helper_tendsto_even_odd {X : Type*} [TopologicalSpace X] (u : ℕ → X) (x : X)
    (he : Tendsto (fun n => u (2*n)) atTop (𝓝 x))
    (ho : Tendsto (fun n => u (2*n+1)) atTop (𝓝 x)) : Tendsto u atTop (𝓝 x) := by
  rw [Filter.tendsto_def]
  intro s hs
  exact helper_eventually_even_odd (fun n => u n ∈ s) (he.eventually hs) (ho.eventually hs)
abbrev MatchingParityLimitsGiveSequenceLimit := @helper_tendsto_even_odd

theorem helper_parity_upper_lower (u : ℕ → ℝ) (a b : EReal)
    (he : Tendsto (fun n => (u (2*n):EReal)) atTop (𝓝 a))
    (ho : Tendsto (fun n => (u (2*n+1):EReal)) atTop (𝓝 b)) :
    definition_3_16_lower u = min a b ∧ definition_3_16_upper u = max a b := by
  have hec : a ∈ definition_3_16 u :=
    ⟨fun n => 2*n,by intro i j hij; dsimp; omega,he⟩
  have hoc : b ∈ definition_3_16 u :=
    ⟨fun n => 2*n+1,by intro i j hij; dsimp; omega,ho⟩
  have hcmin : min a b ∈ definition_3_16 u := by
    rcases le_total a b with h | h
    · simpa only [min_eq_left h] using hec
    · simpa only [min_eq_right h] using hoc
  have hcmax : max a b ∈ definition_3_16 u := by
    rcases le_total a b with h | h
    · simpa only [max_eq_right h] using hoc
    · simpa only [max_eq_left h] using hec
  constructor
  · symm
    apply theorem_3_17_lower_unique u (min a b) hcmin
    intro x hx
    exact eventually_atTop.mp (helper_eventually_even_odd (fun n => x < (u n:EReal))
      (he.eventually (lt_mem_nhds (hx.trans_le (min_le_left a b)))) (ho.eventually (lt_mem_nhds (hx.trans_le (min_le_right a b)))))
  · symm
    apply theorem_3_17_upper_unique u (max a b) hcmax
    intro x hx
    exact eventually_atTop.mp (helper_eventually_even_odd (fun n => (u n:EReal) < x)
      (he.eventually (gt_mem_nhds ((le_max_left a b).trans_lt hx))) (ho.eventually (gt_mem_nhds ((le_max_right a b).trans_lt hx))))
abbrev ParityLimitsDetermineUpperAndLowerLimits := @helper_parity_upper_lower


noncomputable def helper_geometric_interleave (A B r s : ℝ) (n : ℕ) : ℝ :=
  if n%2=0 then A*r^(n/2) else B*s^(n/2)
noncomputable abbrev InterleavedWeightedGeometricTerms := @helper_geometric_interleave

theorem helper_geometric_interleave_even (A B r s : ℝ) (n : ℕ) :
    helper_geometric_interleave A B r s (2*n) = A*r^n := by
  simp [helper_geometric_interleave]
abbrev InterleavedGeometricEvenTerms := @helper_geometric_interleave_even

theorem helper_geometric_interleave_odd (A B r s : ℝ) (n : ℕ) :
    helper_geometric_interleave A B r s (2*n+1) = B*s^n := by
  have he : (2*n+1)/2=n := by omega
  simp [helper_geometric_interleave,he]
abbrev InterleavedGeometricOddTerms := @helper_geometric_interleave_odd

theorem helper_geometric_root_limit (A r : ℝ) (hA : 0<A) (hr : 0<r) (j : ℕ) :
    Tendsto (fun n : ℕ => (A*r^n)^(1/(((2*n+j:ℕ):ℝ)+1))) atTop (𝓝 (r^(1/(2:ℝ)))) := by
  have hmono : StrictMono (fun n : ℕ => 2*n+j) := by intro n m h; dsimp; omega
  have ht := (tendsto_one_div_add_atTop_nhds_zero_nat :
    Tendsto (fun n : ℕ => (1:ℝ)/((n:ℝ)+1)) atTop (𝓝 0)).comp hmono.tendsto_atTop
  have htA := (Real.continuousAt_const_rpow (b := 0) (ne_of_gt hA)).tendsto.comp ht
  have hq : Tendsto (fun n : ℕ => (n:ℝ)/(((2*n+j:ℕ):ℝ)+1)) atTop (𝓝 (1/2:ℝ)) := by
    have hh := ((tendsto_const_nhds : Tendsto (fun _ : ℕ => (1:ℝ)) atTop (𝓝 1)).sub
      (((tendsto_const_nhds : Tendsto (fun _ : ℕ => (j:ℝ)+1) atTop (𝓝 ((j:ℝ)+1)))).mul ht)).div_const 2
    simp only [mul_zero,sub_zero] at hh
    apply hh.congr
    intro n
    dsimp only [Function.comp_def]
    push_cast
    field_simp
    ring
  have htr := (Real.continuousAt_const_rpow (b := (1/2:ℝ)) (ne_of_gt hr)).tendsto.comp hq
  have h := htA.mul htr
  simp only [Real.rpow_zero,one_mul] at h
  apply h.congr
  intro n
  dsimp only [Function.comp_def]
  rw [Real.mul_rpow hA.le (pow_nonneg hr.le n),← Real.rpow_natCast_mul hr.le]
  congr 2
  ring
abbrev RootsOfWeightedGeometricParityTerms := @helper_geometric_root_limit


theorem helper_geometric_interleave_positive (A B r s : ℝ)
    (hA : 0<A) (hB : 0<B) (hr : 0<r) (hs : 0<s) (n : ℕ) :
    0 < helper_geometric_interleave A B r s n := by
  unfold helper_geometric_interleave
  split_ifs <;> positivity
abbrev InterleavedGeometricTermsArePositive := @helper_geometric_interleave_positive

theorem helper_geometric_interleave_roots (A B r s : ℝ)
    (hA : 0<A) (hB : 0<B) (hr : 0<r) (hs : 0<s) :
    definition_3_16_lower (theorem_3_33_roots (helper_geometric_interleave A B r s)) =
      min ((r^(1/(2:ℝ)):ℝ):EReal) ((s^(1/(2:ℝ)):ℝ):EReal) ∧
    definition_3_16_upper (theorem_3_33_roots (helper_geometric_interleave A B r s)) =
      max ((r^(1/(2:ℝ)):ℝ):EReal) ((s^(1/(2:ℝ)):ℝ):EReal) := by
  apply helper_parity_upper_lower
  · apply EReal.tendsto_coe.mpr
    simpa only [theorem_3_33_roots,helper_geometric_interleave_even,Real.norm_eq_abs,
      abs_of_pos (mul_pos hA (pow_pos hr _)),Nat.add_zero] using helper_geometric_root_limit A r hA hr 0
  · apply EReal.tendsto_coe.mpr
    simpa only [theorem_3_33_roots,helper_geometric_interleave_odd,Real.norm_eq_abs,
      abs_of_pos (mul_pos hB (pow_pos hs _))] using helper_geometric_root_limit B s hB hs 1
abbrev UpperLowerRootLimitsOfInterleavedGeometricTerms := @helper_geometric_interleave_roots

theorem helper_geometric_interleave_ratios (A B r s : ℝ)
    (hA : 0<A) (hB : 0<B) (hr : 0<r) (hs : 0<s) (n : ℕ) :
    (helper_geometric_interleave A B r s (2*n+1)/helper_geometric_interleave A B r s (2*n)) =
      (B/A)*(s/r)^n ∧
    (helper_geometric_interleave A B r s (2*n+1+1)/helper_geometric_interleave A B r s (2*n+1)) =
      (A*r/B)*(r/s)^n := by
  constructor
  · rw [helper_geometric_interleave_even,helper_geometric_interleave_odd,div_pow]
    field_simp
  · rw [show 2*n+1+1=2*(n+1) by omega,helper_geometric_interleave_even,helper_geometric_interleave_odd,
      pow_succ,div_pow]
    field_simp
abbrev RatiosOfInterleavedGeometricTerms := @helper_geometric_interleave_ratios

noncomputable def examples_3_35a_sequence : ℕ → ℝ := helper_geometric_interleave (1/2) (1/3) (1/2) (1/3)
noncomputable abbrev FirstInterleavedGeometricSeries := @examples_3_35a_sequence

noncomputable def examples_3_35b_sequence : ℕ → ℝ := helper_geometric_interleave (1/2) 1 (1/4) (1/4)
noncomputable abbrev SecondInterleavedGeometricSeries := @examples_3_35b_sequence

theorem examples_3_35a_roots :
    definition_3_16_lower (theorem_3_33_roots examples_3_35a_sequence) = ((1/Real.sqrt 3:ℝ):EReal) ∧
    definition_3_16_upper (theorem_3_33_roots examples_3_35a_sequence) = ((1/Real.sqrt 2:ℝ):EReal) := by
  have h := helper_geometric_interleave_roots (1/2) (1/3) (1/2) (1/3)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have he : (((1/3:ℝ)^(1/(2:ℝ)):ℝ):EReal) ≤ (((1/2:ℝ)^(1/(2:ℝ)):ℝ):EReal) :=
    EReal.coe_le_coe_iff.mpr (Real.rpow_le_rpow (by norm_num) (by norm_num) (by norm_num))
  rw [min_eq_right he,max_eq_left he] at h
  rw [← Real.sqrt_eq_rpow,← Real.sqrt_eq_rpow] at h
  norm_num only [Real.sqrt_div,Real.sqrt_one] at h
  exact h
abbrev FirstInterleavedSeriesRootLimits := @examples_3_35a_roots

theorem examples_3_35b_roots :
    definition_3_1 (theorem_3_33_roots examples_3_35b_sequence) (1/2) := by
  apply (examples_3_18c _ _).mpr
  have h := helper_geometric_interleave_roots (1/2) 1 (1/4) (1/4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num [← Real.sqrt_eq_rpow,Real.sqrt_div] at h
  exact ⟨h.2,h.1⟩
abbrev SecondInterleavedSeriesRootLimit := @examples_3_35b_roots


theorem helper_geometric_interleave_norm_ratio (A B r s : ℝ)
    (hA : 0<A) (hB : 0<B) (hr : 0<r) (hs : 0<s) (n : ℕ) :
    ‖helper_geometric_interleave A B r s (n+1)‖/‖helper_geometric_interleave A B r s n‖ =
      helper_geometric_interleave A B r s (n+1)/helper_geometric_interleave A B r s n := by
  rw [Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_pos (helper_geometric_interleave_positive A B r s hA hB hr hs (n+1)),
    abs_of_pos (helper_geometric_interleave_positive A B r s hA hB hr hs n)]
abbrev PositiveInterleavedSeriesNormRatios := @helper_geometric_interleave_norm_ratio

theorem examples_3_35a_ratios :
    definition_3_16_lower (fun n => ‖examples_3_35a_sequence (n+1)‖/‖examples_3_35a_sequence n‖) = 0 ∧
    definition_3_16_upper (fun n => ‖examples_3_35a_sequence (n+1)‖/‖examples_3_35a_sequence n‖) = ⊤ := by
  have he : Tendsto (fun n => ‖examples_3_35a_sequence (2*n+1)‖/‖examples_3_35a_sequence (2*n)‖)
      atTop (𝓝 0) := by
    have hh := (tendsto_pow_atTop_nhds_zero_of_abs_lt_one (by norm_num : |(2/3:ℝ)|<1)).const_mul (2/3:ℝ)
    simp only [mul_zero] at hh
    apply hh.congr
    intro n
    rw [examples_3_35a_sequence,
      helper_geometric_interleave_norm_ratio _ _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    rw [(helper_geometric_interleave_ratios (1/2) (1/3) (1/2) (1/3)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) n).1]
    norm_num
  have ho : Tendsto (fun n => ‖examples_3_35a_sequence (2*n+1+1)‖/‖examples_3_35a_sequence (2*n+1)‖)
      atTop atTop := by
    have hh := (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<3/2)).const_mul_atTop
      (r := (3/4:ℝ)) (by norm_num)
    apply hh.congr
    intro n
    rw [examples_3_35a_sequence,
      helper_geometric_interleave_norm_ratio _ _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    rw [(helper_geometric_interleave_ratios (1/2) (1/3) (1/2) (1/3)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) n).2]
    norm_num
  have h := helper_parity_upper_lower (fun n => ‖examples_3_35a_sequence (n+1)‖/‖examples_3_35a_sequence n‖)
    0 ⊤ (by simpa only [EReal.coe_zero] using EReal.tendsto_coe.mpr he) (EReal.tendsto_coe_nhds_top_iff.mpr ho)
  simpa using h
abbrev FirstInterleavedSeriesRatioLimits := @examples_3_35a_ratios

theorem examples_3_35b_ratios :
    definition_3_16_lower (fun n => ‖examples_3_35b_sequence (n+1)‖/‖examples_3_35b_sequence n‖) = ((1/8:ℝ):EReal) ∧
    definition_3_16_upper (fun n => ‖examples_3_35b_sequence (n+1)‖/‖examples_3_35b_sequence n‖) = 2 := by
  have he (n : ℕ) : ‖examples_3_35b_sequence (2*n+1)‖/‖examples_3_35b_sequence (2*n)‖ = 2 := by
    rw [examples_3_35b_sequence,
      helper_geometric_interleave_norm_ratio _ _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    rw [(helper_geometric_interleave_ratios (1/2) 1 (1/4) (1/4)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) n).1]
    norm_num
  have ho (n : ℕ) : ‖examples_3_35b_sequence (2*n+1+1)‖/‖examples_3_35b_sequence (2*n+1)‖ = 1/8 := by
    rw [examples_3_35b_sequence,
      helper_geometric_interleave_norm_ratio _ _ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    rw [(helper_geometric_interleave_ratios (1/2) 1 (1/4) (1/4)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) n).2]
    norm_num
  have h := helper_parity_upper_lower (fun n => ‖examples_3_35b_sequence (n+1)‖/‖examples_3_35b_sequence n‖)
    (2:ℝ) (1/8:ℝ) (by simpa only [he] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => ((2:ℝ):EReal)) atTop (𝓝 ((2:ℝ):EReal))))
      (by simpa only [ho] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => ((1/8:ℝ):EReal)) atTop (𝓝 ((1/8:ℝ):EReal))))
  norm_num at h ⊢
  exact h
abbrev SecondInterleavedSeriesRatioLimits := @examples_3_35b_ratios


theorem examples_3_35b_initial_terms :
    (List.range 8).map examples_3_35b_sequence = [(1/2:ℝ),1,1/8,1/4,1/32,1/16,1/128,1/64] := by
  norm_num [List.range_succ,examples_3_35b_sequence,helper_geometric_interleave]
abbrev SecondDisplayedSeriesInitialTerms := @examples_3_35b_initial_terms

theorem examples_3_35_converge :
    definition_3_21_converges examples_3_35a_sequence ∧ definition_3_21_converges examples_3_35b_sequence := by
  constructor
  · apply (theorem_3_33_converges _ ?_).1
    rw [examples_3_35a_roots.2]
    have hs : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have hsq : (Real.sqrt 2)^2=2 := Real.sq_sqrt (by norm_num)
    have hlt : (1:ℝ)<Real.sqrt 2 := by nlinarith
    have hi : (1:ℝ)/Real.sqrt 2 < 1 := (div_lt_one hs).mpr hlt
    exact_mod_cast hi
  · apply (theorem_3_33_converges _ ?_).1
    rw [((examples_3_18c _ _).mp examples_3_35b_roots).1]
    exact_mod_cast (by norm_num : (1/2:ℝ)<1)
abbrev BothInterleavedSeriesConvergeByRootTest := @examples_3_35_converge

theorem examples_3_35 :
    (definition_3_21_converges examples_3_35a_sequence ∧ definition_3_21_converges examples_3_35b_sequence) ∧
    (definition_3_16_lower (theorem_3_33_roots examples_3_35a_sequence) = ((1/Real.sqrt 3:ℝ):EReal) ∧
      definition_3_16_upper (theorem_3_33_roots examples_3_35a_sequence) = ((1/Real.sqrt 2:ℝ):EReal)) ∧
    (definition_3_16_lower (fun n => ‖examples_3_35a_sequence (n+1)‖/‖examples_3_35a_sequence n‖) = 0 ∧
      definition_3_16_upper (fun n => ‖examples_3_35a_sequence (n+1)‖/‖examples_3_35a_sequence n‖) = ⊤) ∧
    definition_3_1 (theorem_3_33_roots examples_3_35b_sequence) (1/2) ∧
    (definition_3_16_lower (fun n => ‖examples_3_35b_sequence (n+1)‖/‖examples_3_35b_sequence n‖) = ((1/8:ℝ):EReal) ∧
      definition_3_16_upper (fun n => ‖examples_3_35b_sequence (n+1)‖/‖examples_3_35b_sequence n‖) = 2) :=
  ⟨examples_3_35_converge,examples_3_35a_roots,examples_3_35a_ratios,examples_3_35b_roots,examples_3_35b_ratios⟩
abbrev RootTestSucceedsWhereRatioTestDoesNot := @examples_3_35

end Rudin.PrinciplesOfMathematicalAnalysis.Chapter03
