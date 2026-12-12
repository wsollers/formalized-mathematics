import Abbott.UnderstandingAnalysis.Chapter04.Challenges

namespace Abbott.UnderstandingAnalysis.Chapter04
open Set Filter Metric
open scoped Topology

open Real
noncomputable def phase (a b : ℝ) (n : ℕ) := (a + n*b)⁻¹
theorem phaseLimit (a : ℝ) {b : ℝ} (hb : 0 < b) :
    Tendsto (phase a b) atTop (𝓝[>] 0) :=
  tendsto_inv_atTop_nhdsGT_zero.comp (tendsto_atTop_add_const_left _ a
    (tendsto_natCast_atTop_atTop.atTop_mul_const hb))
theorem phaseSine (a : ℝ) (n : ℕ) :
    sin (1 / phase a (2*π) n) = sin a := by simp [phase,sin_add_nat_mul_two_pi]

theorem example_4_2_6 : ¬ ∃ L, Tendsto (fun x : ℝ => sin (1/x)) (𝓝[≠] 0) (𝓝 L) := by
  have h : 0 < 2*π := by positivity
  rw [← nhdsLT_sup_nhdsGT]
  refine corollary_4_2_5 ((phaseLimit 0 h).mono_right le_sup_right)
    ((phaseLimit (π/2) h).mono_right le_sup_right) ?_ ?_ (zero_ne_one (α := ℝ))
  · exact tendsto_const_nhds.congr fun n => by rw [Function.comp_apply,phaseSine]; simp
  · exact tendsto_const_nhds.congr fun n => by rw [Function.comp_apply,phaseSine]; simp
abbrev SineOscillation := @example_4_2_6

noncomputable def signRatio (x : ℝ) := |x-2|/(x-2)

theorem exercise_4_2_8_a : ¬ ∃ L, Tendsto signRatio (𝓝[≠] 2) (𝓝 L) := by
  have a : Tendsto signRatio (𝓝[<] 2) (𝓝 (-1)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hn := sub_neg.mpr (show x < 2 from hx)
    rw [signRatio,abs_of_neg hn,neg_div,div_self hn.ne]
  have b : Tendsto signRatio (𝓝[>] 2) (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hn := sub_pos.mpr (show 2 < x from hx)
    simp [signRatio,abs_of_pos hn,hn.ne']
  rintro ⟨L,h⟩
  rw [← nhdsLT_sup_nhdsGT,tendsto_sup] at h
  have := (tendsto_nhds_unique a h.1).trans (tendsto_nhds_unique h.2 b)
  norm_num at this
abbrev SignJump := @exercise_4_2_8_a

theorem exercise_4_2_8_b : Tendsto signRatio (𝓝[≠] (7/4)) (𝓝 (-1)) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by norm_num : (7:ℝ)/4 < 2))] with x hx
  have hn := sub_neg.mpr (show x < 2 from hx)
  rw [signRatio,abs_of_neg hn,neg_div,div_self hn.ne]
abbrev SignBelow := @exercise_4_2_8_b

noncomputable def alternate (x : ℝ) := (-1 : ℝ)^⌊1/x⌋
theorem phaseParity (k n : ℕ) : alternate (phase k 2 n) = (-1 : ℝ)^k := by
  rw [alternate,phase,one_div,inv_inv,show (k:ℝ)+n*2 = ((↑(k+n*2 : ℕ) : ℤ) : ℝ) by push_cast; ring,
    Int.floor_intCast,zpow_natCast,pow_add,mul_comm n,pow_mul]
  norm_num

theorem exercise_4_2_8_c : ¬ ∃ L, Tendsto alternate (𝓝[≠] 0) (𝓝 L) := by
  rw [← nhdsLT_sup_nhdsGT]
  refine corollary_4_2_5 ((phaseLimit (0:ℕ) (by norm_num : (0:ℝ)<2)).mono_right le_sup_right)
    ((phaseLimit (1:ℕ) (by norm_num : (0:ℝ)<2)).mono_right le_sup_right)
    (L := 1) (M := -1) ?_ ?_ (by norm_num)
  · exact tendsto_const_nhds.congr fun n => by rw [Function.comp_apply,phaseParity,pow_zero]
  · exact tendsto_const_nhds.congr fun n => by rw [Function.comp_apply,phaseParity,pow_one]
abbrev AlternatingFloor := @exercise_4_2_8_c

noncomputable def cubeIso : ℝ ≃o ℝ := by
  have hm : StrictMono (fun x : ℝ => x^3) := Odd.strictMono_pow (by decide)
  refine hm.orderIsoOfSurjective _ fun y => ?_
  let a := |y|+1
  have ha : 1 ≤ a := by unfold a; linarith [abs_nonneg y]
  have h : |y| ≤ a^3 := by
    have : a ≤ a^3 := by nlinarith [mul_nonneg (sub_nonneg.mpr ha) (show 0 ≤ a^2+a by nlinarith)]
    unfold a at *; linarith
  obtain ⟨x,_,e⟩ := intermediate_value_Icc (f := fun x : ℝ => x^3)
    (show -a ≤ a by linarith) (continuous_id.pow 3).continuousOn
    (show y ∈ Icc ((-a)^3) (a^3) by rw [abs_le] at h; constructor <;> linarith)
  exact ⟨x,e⟩
noncomputable def cubeRoot (x : ℝ) := cubeIso.symm x
theorem cubeInverse (x : ℝ) : cubeRoot (x^3) = x := cubeIso.symm_apply_apply x

theorem exercise_4_3_1_a : ContinuousAt cubeRoot 0 ∧ cubeRoot 0 = 0 :=
  ⟨cubeIso.symm.continuous.continuousAt,by simpa using cubeInverse 0⟩
abbrev CubeRootOrigin := @exercise_4_3_1_a

theorem exercise_4_3_1_b : Continuous cubeRoot := cubeIso.symm.continuous
abbrev CubeRootContinuous := @exercise_4_3_1_b

theorem exercise_4_2_8_d : Tendsto (fun x => cubeRoot x * alternate x) (𝓝[≠] 0) (𝓝 0) := by
  have h := exercise_4_3_1_a.1.tendsto
  rw [exercise_4_3_1_a.2] at h
  exact exercise_4_2_7 (h.mono_left nhdsWithin_le_nhds)
    (M := 1) (Eventually.of_forall fun _ => (abs_neg_one_zpow _).le)
abbrev DampedAlternation := @exercise_4_2_8_d

theorem exercise_4_2_9_a : Tendsto (fun x : ℝ => 1/x^2) (𝓝[≠] 0) atTop := by
  have h : Tendsto (fun x : ℝ => x^2) (𝓝[≠] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa [Pi.pow_def] using ((continuous_id.pow 2).continuousAt (x := (0:ℝ))).tendsto.mono_left
        (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℝ)))
    · filter_upwards [self_mem_nhdsWithin] with x hx using sq_pos_of_ne_zero (show x ≠ 0 from hx)
  simpa [Function.comp_def] using tendsto_inv_nhdsGT_zero.comp h
abbrev InverseSquareInfinite := @exercise_4_2_9_a

theorem exercise_4_2_9_b : Tendsto (fun x : ℝ => 1/x) atTop (𝓝 0) := by simpa using (tendsto_inv_atTop_zero (𝕜 := ℝ))
abbrev ReciprocalInfinity := @exercise_4_2_9_b

theorem exercise_4_2_9_c (f : ℝ → ℝ) : (Tendsto f atTop atTop ↔ ∀ M, ∃ N, ∀ x ≥ N, M ≤ f x) ∧
    Tendsto (fun x : ℝ => x^2) atTop atTop :=
  ⟨by simp only [Filter.tendsto_atTop,eventually_atTop],tendsto_pow_atTop (by decide)⟩
abbrev InfiniteAtInfinity := @exercise_4_2_9_c

theorem exercise_4_2_10_a (f : ℝ → ℝ) (c L : ℝ) (A : Set ℝ) :
    Tendsto f (𝓝[A] c) (𝓝 L) ↔
      ∀ ε > 0, ∃ δ > 0, ∀ ⦃x⦄, x ∈ A → |x-c| < δ → |f x-L| < ε := by
  simp only [← Real.dist_eq]; exact tendsto_nhdsWithin_nhds
abbrev OneSidedLimits := @exercise_4_2_10_a

theorem exercise_4_2_10_b (f : ℝ → ℝ) (c L : ℝ) :
    Tendsto f (𝓝[≠] c) (𝓝 L) ↔ Tendsto f (𝓝[<] c) (𝓝 L) ∧ Tendsto f (𝓝[>] c) (𝓝 L) := by
  rw [← nhdsLT_sup_nhdsGT,tendsto_sup]
abbrev TwoSides := @exercise_4_2_10_b

end Abbott.UnderstandingAnalysis.Chapter04
