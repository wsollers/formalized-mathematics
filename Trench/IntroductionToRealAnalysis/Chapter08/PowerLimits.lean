import Trench.IntroductionToRealAnalysis.Chapter08.PowerNorms

noncomputable section
namespace Trench.IntroductionToRealAnalysis.Chapter08
open Filter Set Topology
variable {I : Type*} {x : I → ℝ} {p r : ℝ}

def powerSize (x : I → ℝ) (p : ℝ) := (∑' i, |x i|^p) ^ p⁻¹

theorem p532_l21_counterexample (hp : 0 < p) :
    (∑ i : Fin 2, (0:ℝ)^p) = 0 ∧ ¬ ∃ c : ℝ, (∑ i : Fin 2, (0:ℝ)^p)*c = 1 := by
  simp [Real.zero_rpow hp.ne']
abbrev VanishingHolderDenominator := @p532_l21_counterexample

theorem p533_l41_counterexample (hp : 0 < p) :
    powerSize (fun _ : Fin 2 => 0) p = 0 ∧
    ¬ ∃ c : ℝ, powerSize (fun _ : Fin 2 => 0) p * c = 1 := by
  simp [powerSize,Real.zero_rpow hp.ne',Real.zero_rpow (inv_ne_zero hp.ne')]
abbrev ZeroPowerSizeCannotNormalize := @p533_l41_counterexample

lemma size_lower (hp : 0 < p) (h : Summable fun i => |x i|^p) (i : I) :
    |x i| ≤ powerSize x p := by
  apply (Real.le_rpow_inv_iff_of_pos (abs_nonneg _) (tsum_nonneg fun _ => by positivity) hp).2
  exact h.le_tsum i (fun _ _ => by positivity)

lemma majorize (hp : 0 < p) (hr : p < r) {B : ℝ} (b : ∀ i, |x i| ≤ B) (i : I) :
    |x i|^r ≤ |x i|^p * B^(r-p) := by
  calc
    _ = |x i|^p * |x i|^(r-p) := by
      rw [← Real.rpow_add' (abs_nonneg _) (by linarith : p+(r-p) ≠ 0),show p+(r-p) = r by ring]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (abs_nonneg _) (b i) (by linarith)) (by positivity)

theorem exercise_8_1_21_a (hp : 0 < p) (h : Summable fun i => |x i|^p) (hr : p < r) :
    Summable fun i => |x i|^r :=
  Summable.of_nonneg_of_le (fun _ => by positivity)
    (majorize hp hr (size_lower hp h)) (h.mul_right _)
abbrev InclusionForLargerPowers := @exercise_8_1_21_a

theorem exercise_8_1_21_b (hp : 0 < p) (h : Summable fun i => |x i|^p) (hr : p < r) :
    powerSize x r ≤ powerSize x p := by
  have k : 0 ≤ powerSize x p := Real.rpow_nonneg (tsum_nonneg fun _ => by positivity) _
  have m := (exercise_8_1_21_a hp h hr).tsum_le_tsum (majorize hp hr (size_lower hp h))
    (h.mul_right _)
  rw [tsum_mul_right] at m
  apply (Real.rpow_inv_le_iff_of_pos (tsum_nonneg fun _ => by positivity) k (hp.trans hr)).2
  have e : (∑' i, |x i|^p) = (powerSize x p)^p :=
    ((Real.rpow_inv_eq (tsum_nonneg fun _ => by positivity) k hp.ne').mp rfl)
  exact m.trans_eq (by rw [e,← Real.rpow_add' k (by linarith : p+(r-p) ≠ 0),show p+(r-p) = r by ring])
abbrev LargerPowerSmallerNorm := @exercise_8_1_21_b

theorem exercise_8_1_21_c [Nonempty I] (hp : 0 < p) (h : Summable fun i => |x i|^p) :
    Tendsto (powerSize x) atTop (𝓝 (⨆ i, |x i|)) := by
  let M := ⨆ i, |x i|
  have b : BddAbove (range fun i => |x i|) := ⟨powerSize x p, by
    rintro _ ⟨i,rfl⟩; exact size_lower hp h i⟩
  have mb (i : I) : |x i| ≤ M := le_ciSup b i
  by_cases z : ∀ i, x i = 0
  · have e : x = 0 := funext z
    subst x
    simp only [Pi.zero_apply,abs_zero,ciSup_const]
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    simp [powerSize,Real.zero_rpow ht.ne',Real.zero_rpow (inv_ne_zero ht.ne')]
  push Not at z
  obtain ⟨j,hj⟩ := z
  have m : 0 < M := (abs_pos.mpr hj).trans_le (mb j)
  let A := ∑' i, |x i|^p
  have a : 0 < A := (Real.rpow_pos_of_pos (abs_pos.mpr hj) _).trans_le
    (h.le_tsum j (fun _ _ => by positivity))
  have u : Tendsto (fun t : ℝ => (A / M^p)^t⁻¹ * M) atTop (𝓝 M) := by
    have k := (Real.continuousAt_const_rpow (by positivity : A/M^p ≠ 0)
      (b := 0)).tendsto.comp (tendsto_inv_atTop_zero (𝕜 := ℝ))
    simpa [Function.comp_def] using k.mul_const M
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds u ?_ ?_
  · filter_upwards [eventually_gt_atTop p] with t ht
    exact ciSup_le (size_lower (hp.trans ht) (exercise_8_1_21_a hp h ht))
  filter_upwards [eventually_gt_atTop p] with t ht
  have k := (exercise_8_1_21_a hp h ht).tsum_le_tsum (majorize hp ht mb) (h.mul_right _)
  rw [tsum_mul_right] at k
  have h0 := hp.trans ht
  calc
    powerSize x t ≤ (A * M^(t-p))^t⁻¹ :=
      Real.rpow_le_rpow (tsum_nonneg fun _ => by positivity) k (by positivity)
    _ = (A/M^p)^t⁻¹ * M := by
      rw [Real.rpow_sub m,show A * (M^t / M^p) = A / M^p * M^t by ring,
        Real.mul_rpow (by positivity) (by positivity),← Real.rpow_mul m.le,
        mul_inv_cancel₀ h0.ne',Real.rpow_one]
abbrev PowerNormLimitIsSupremum := @exercise_8_1_21_c

theorem theorem_8_1_9 [Fintype I] [Nonempty I] (x : I → ℝ) (hp : 1 ≤ p) (hr : p < r) :
    (mass r x)^r⁻¹ ≤ (mass p x)^p⁻¹ ∧
    Tendsto (fun t : ℝ => (mass t x)^t⁻¹) atTop (𝓝 (⨆ i, |x i|)) := by
  have h : Summable fun i => |x i|^p := (hasSum_fintype _).summable
  have e : 0 < p := zero_lt_one.trans_le hp
  have lim := exercise_8_1_21_c e h
  unfold powerSize at lim
  simpa only [powerSize,tsum_fintype,mass] using And.intro (exercise_8_1_21_b e h hr) lim
abbrev FinitePowerComparisonAndLimit := @theorem_8_1_9

theorem p533_l71 [Fintype I] [Nonempty I] (x : I → ℝ) (hp : 0 < p) :
    let M := ⨆ i, |x i|
    M ≤ powerSize x p ∧ powerSize x p ≤ M * (Fintype.card I : ℝ)^p⁻¹ := by
  let M := ⨆ i, |x i|
  have mb (i : I) : |x i| ≤ M := le_ciSup (finite_range (fun j => |x j|)).bddAbove i
  have hm : 0 ≤ M := (abs_nonneg _).trans (mb (Classical.arbitrary I))
  refine ⟨ciSup_le (size_lower hp ((hasSum_fintype _).summable)),?_⟩
  calc
    powerSize x p ≤ (∑ _i : I, M^p)^p⁻¹ := by
      rw [powerSize,tsum_fintype]
      exact Real.rpow_le_rpow (by positivity) (Finset.sum_le_sum fun i _ =>
        Real.rpow_le_rpow (abs_nonneg _) (mb i) hp.le) (by positivity)
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        Real.mul_rpow (by positivity) (Real.rpow_nonneg hm _), ← Real.rpow_mul hm,
        mul_inv_cancel₀ hp.ne', Real.rpow_one, mul_comm]
abbrev DimensionSqueeze := @p533_l71

theorem p531_l13_counterexample (p : ℝ) (hp : 0 < p) (x : Fin 1 → ℝ) :
    (mass p x)^p⁻¹ = |x 0| := by
  simp [mass,← Real.rpow_mul (abs_nonneg _),hp.ne']
abbrev PowerFamilyCollapsesOnLine := p531_l13_counterexample

theorem p533_l73_counterexample (hp : 0 < p) (h : p < 1) :
    NormLaws (fun x : Fin 1 → ℝ => (mass p x)^p⁻¹) := by
  simp_rw [p531_l13_counterexample p hp]
  refine ⟨fun x => abs_nonneg _,fun x => ?_,fun r x => abs_mul r (x 0),fun x y => abs_add_le _ _⟩
  rw [abs_eq_zero]
  exact ⟨fun e => funext fun i => by simpa [Subsingleton.elim i 0] using e,
    fun e => by simp [e]⟩
abbrev FractionalRootStillNormOnLine := @p533_l73_counterexample

theorem p533_l73_corrected [Fintype I] [Nontrivial I] (hp : 0 < p) (h : p < 1) :
    ¬ NormLaws (fun x : I → ℝ => (mass p x)^p⁻¹) := by
  classical
  obtain ⟨i,j,ne⟩ := exists_pair_ne I
  let v (i : I) := fun k : I => if k = i then (1:ℝ) else 0
  have unit (k : I) : mass p (v k) = 1 := by
    rw [mass,Finset.sum_eq_single k]
    · simp [v]
    · intro l _ e
      simp [v,e,Real.zero_rpow hp.ne']
    simp
  have both : mass p (v i + v j) = 2 := by
    have eq (k : I) : |(v i + v j) k|^p = |v i k|^p + |v j k|^p := by
      by_cases a : k = i
      · simp [v,a,ne,Real.zero_rpow hp.ne']
      simp [v,a,Real.zero_rpow hp.ne']
    unfold mass
    simp_rw [eq,Finset.sum_add_distrib]
    exact (congrArg₂ (· + ·) (unit i) (unit j)).trans (by norm_num)
  intro k
  have bound := k.2.2.2 (v i) (v j)
  have gt := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1:ℝ)<2)
    ((one_lt_div hp).mpr h)
  norm_num [both,unit,one_div] at bound gt
  exact gt.not_ge bound
abbrev FractionalRootFailsAboveDimensionOne := @p533_l73_corrected

theorem p531_l13_corrected [Fintype I] [Nontrivial I] :
    Set.Infinite (range fun n : ℕ => fun x : I → ℝ => (mass ((n:ℝ)+1) x)^((n:ℝ)+1)⁻¹) := by
  apply Set.infinite_range_of_injective
  intro n m h
  have k := congrFun h (fun _ => 1)
  simp [mass] at k
  have a : (1:ℝ) < Fintype.card I := by exact_mod_cast Fintype.one_lt_card
  have w := (show StrictMono (fun t : ℝ => (Fintype.card I : ℝ)^t) from
    fun _ _ e => Real.rpow_lt_rpow_of_exponent_lt a e).injective k
  simpa using w
abbrev DistinctPowerNormsAboveDimensionOne := @p531_l13_corrected

end Trench.IntroductionToRealAnalysis.Chapter08
