import Bruckner.ElementaryRealAnalysis.Chapter09.FunctionLimits
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Order.Filter.AtTopBot.Finite
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push

/-! §9.3. Uniform estimates, the failure criterion and changes of argument. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter09

open Set Filter
open scoped Topology ENNReal

variable {F G : ℕ → ℝ → ℝ} {f g : ℝ → ℝ} {D E : Set ℝ}

theorem exercise_9_3_4 (hD : UniformLimitOn F f D) (hE : UniformLimitOn F f E) :
    UniformLimitOn F f (D ∪ E) := by
  refine (definition_9_9_iff ..).mpr fun ε hε => ?_
  obtain ⟨m, hm⟩ := (definition_9_9_iff ..).mp hD ε hε
  obtain ⟨n, hn⟩ := (definition_9_9_iff ..).mp hE ε hε
  refine ⟨max m n, fun i hi x hx => ?_⟩
  exact hx.elim (hm i ((le_max_left ..).trans hi) x) (hn i ((le_max_right ..).trans hi) x)

abbrev UniformConvergenceOnBinaryUnion := @exercise_9_3_4

private theorem movingStepBound {b : ℝ} (hD : D ⊆ Iic b) :
    UniformLimitOn (fun n x => if (n : ℝ) < x then 1 else 0) (fun _ => 0) D := by
  obtain ⟨N, hN⟩ := exists_nat_gt b
  refine (definition_9_9_iff ..).mpr fun ε hε => ⟨N, fun n hn x hx => ?_⟩
  have h : x ≤ (n : ℝ) := (show x ≤ b from hD hx).trans (hN.le.trans (Nat.cast_le.mpr hn))
  simpa [not_lt.mpr h] using hε

private theorem movingStepFailure {D : Set ℝ} (hD : ∀ n : ℕ, (n : ℝ) + 1 ∈ D) :
    ¬ UniformLimitOn (fun n x => if (n : ℝ) < x then 1 else 0) (fun _ => 0) D := by
  intro h
  obtain ⟨N, hN⟩ := (definition_9_9_iff ..).mp h 1 one_pos
  simpa [lt_add_one] using hN N le_rfl _ (hD N)

theorem exercise_9_3_5 :
    ∃ (F : ℕ → ℝ → ℝ) (f : ℝ → ℝ) (E : ℕ → Set ℝ),
      (∀ k, UniformLimitOn F f (E k)) ∧ ¬ UniformLimitOn F f (⋃ k, E k) := by
  refine ⟨_, _, fun k => Iic (k : ℝ), fun k => movingStepBound (b := (k : ℝ)) Subset.rfl,
    movingStepFailure fun n => mem_iUnion.mpr ⟨n + 1, ?_⟩⟩
  simp

abbrev UniformConvergenceLostOnCountableUnion := exercise_9_3_5

theorem exercise_9_3_6 (h : UniformLimitOn F f E) (hD : D ⊆ E) :
    UniformLimitOn F f D := h.mono hD

abbrev UniformConvergenceOnSubsets := @exercise_9_3_6

theorem exercise_9_3_7 :
    ∃ (F : ℕ → ℝ → ℝ) (f : ℝ → ℝ) (E : Set ℝ),
      (∀ a b : ℝ, UniformLimitOn F f (E ∩ Icc a b)) ∧ ¬ UniformLimitOn F f E :=
  ⟨_, _, univ, fun _ b => movingStepBound (b := b) fun _ hx => hx.2.2,
    movingStepFailure fun _ => mem_univ _⟩

abbrev UniformConvergenceOnBoundedPiecesDoesNotSuffice := exercise_9_3_7

theorem exercise_9_3_9 (hF : UniformLimitOn F f D) (hG : UniformLimitOn G g D) :
    UniformLimitOn (fun n x => F n x + G n x) (fun x => f x + g x) D := by
  refine (definition_9_9_iff ..).mpr fun ε hε => ?_
  obtain ⟨m, hm⟩ := (definition_9_9_iff ..).mp hF (ε / 2) (half_pos hε)
  obtain ⟨n, hn⟩ := (definition_9_9_iff ..).mp hG (ε / 2) (half_pos hε)
  refine ⟨max m n, fun i hi x hx => ?_⟩
  rw [add_sub_add_comm]
  exact (abs_add_le ..).trans_lt ((add_lt_add (hm i ((le_max_left ..).trans hi) x hx)
    (hn i ((le_max_right ..).trans hi) x hx)).trans_eq (add_halves ε))

abbrev SumOfUniformLimits := @exercise_9_3_9

theorem exercise_9_3_10 :
    ∃ (F G : ℕ → ℝ → ℝ) (f g : ℝ → ℝ),
      UniformLimitOn F f univ ∧ UniformLimitOn G g univ ∧
      ¬ ∃ h, UniformLimitOn (fun n x => F n x * G n x) h univ := by
  let u : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hu : Tendsto u atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  refine ⟨fun n _ => u n, fun _ x => x, fun _ => 0, id, hu.tendstoUniformlyOn_const _,
    (definition_9_9_iff ..).mpr (fun ε hε => ⟨0, fun n _ x _ => by simpa using hε⟩), ?_⟩
  rintro ⟨h, hh⟩
  have hz (x : ℝ) : h x = 0 := by
    simpa using tendsto_nhds_unique (hh.tendsto_at (mem_univ x)) (hu.mul_const x)
  obtain ⟨N, hN⟩ := (definition_9_9_iff ..).mp hh 1 one_pos
  have hpos : 0 < (N : ℝ) + 1 := by positivity
  have hbad := hN N le_rfl _ (mem_univ ((N : ℝ) + 1))
  change |1 / ((N : ℝ) + 1) * ((N : ℝ) + 1) - h ((N : ℝ) + 1)| < 1 at hbad
  rw [div_mul_cancel₀ _ hpos.ne', hz, sub_zero, abs_one] at hbad
  exact lt_irrefl _ hbad

abbrev UnboundedFactorSpoilsUniformProduct := exercise_9_3_10

theorem exercise_9_3_11_a :
    ∃ f : ℝ → ℝ, Continuous f ∧
      ¬ UniformLimitOn (fun n x => f (x + 1 / ((n : ℝ) + 1))) f univ := by
  refine ⟨fun x => x ^ 2, continuous_id.pow 2, fun h => ?_⟩
  obtain ⟨N, hN⟩ := (definition_9_9_iff ..).mp h 1 one_pos
  let t := (N : ℝ) + 1
  have ht : 0 < t := by unfold t; positivity
  have ht' : t * (1 / t) = 1 := mul_one_div_cancel ht.ne'
  have hbad : |(t + 1 / t) ^ 2 - t ^ 2| < 1 := hN N le_rfl t (mem_univ _)
  nlinarith [(abs_lt.mp hbad).2, sq_nonneg (1 / t)]

abbrev ContinuousSquareFailsUniformTranslation := exercise_9_3_11_a

theorem exercise_9_3_11_b (hf : UniformContinuous f) :
    UniformLimitOn (fun n x => f (x + 1 / ((n : ℝ) + 1))) f univ := by
  apply hf.comp_tendstoUniformlyOn (f := id) (F := fun (n : ℕ) x => x + 1 / ((n : ℝ) + 1))
  refine (definition_9_9_iff ..).mpr fun ε hε => ?_
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually (gt_mem_nhds hε))
  refine ⟨N, fun n hn x _ => ?_⟩
  change |x + 1 / ((n : ℝ) + 1) - x| < ε
  rw [add_sub_cancel_left, abs_of_pos (show 0 < 1 / ((n : ℝ) + 1) by positivity)]
  exact hN n hn

abbrev UniformContinuityControlsTranslations := @exercise_9_3_11_b

/- The extended supremum also covers unbounded early errors and the empty set. -/
theorem exercise_9_3_12 (F : ℕ → ℝ → ℝ) (f : ℝ → ℝ) (D : Set ℝ) :
    UniformLimitOn F f D ↔
      Tendsto (fun n => ⨆ x ∈ D, ENNReal.ofReal |F n x - f x|) atTop (𝓝 0) := by
  rw [definition_9_9_iff]
  constructor
  · intro h
    refine ENNReal.tendsto_nhds_zero.mpr fun ε hε => ?_
    by_cases ht : ε = ∞
    · simp [ht]
    obtain ⟨N, hN⟩ := h ε.toReal (ENNReal.toReal_pos hε.ne' ht)
    refine eventually_atTop.mpr ⟨N, fun n hn => iSup_le fun x => iSup_le fun hx => ?_⟩
    exact (ENNReal.ofReal_le_ofReal (hN n hn x hx).le).trans ENNReal.ofReal_toReal_le
  · intro h ε hε
    obtain ⟨N, hN⟩ := eventually_atTop.mp
      (h.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr hε)))
    refine ⟨N, fun n hn x hx => (ENNReal.ofReal_lt_ofReal_iff hε).mp ?_⟩
    exact lt_of_le_of_lt (le_iSup_of_le x (le_iSup (fun _ : x ∈ D => ENNReal.ofReal |F n x - f x|) hx)) (hN n hn)

abbrev UniformConvergenceBySupremumError := exercise_9_3_12

theorem exercise_9_3_13 (F : ℕ → ℝ → ℝ) (f : ℝ → ℝ) (E : Set ℝ) :
    ¬ UniformLimitOn F f E ↔
      ∃ ε : ℝ, 0 < ε ∧ ∃ (x : ℕ → ℝ) (φ : ℕ → ℕ), StrictMono φ ∧
        (∀ k, x k ∈ E) ∧ ∀ k, ε ≤ |F (φ k) (x k) - f (x k)| := by
  rw [definition_9_9_iff]
  constructor
  · intro h
    push Not at h
    obtain ⟨ε, hε, h⟩ := h
    choose n hn x hx hbad using h
    obtain ⟨ψ, _, hψ⟩ := strictMono_subseq_of_id_le hn
    exact ⟨ε, hε, x ∘ ψ, n ∘ ψ, hψ, fun k => hx (ψ k), fun k => hbad (ψ k)⟩
  · rintro ⟨ε, hε, x, φ, hφ, hx, hbad⟩ h
    obtain ⟨N, hN⟩ := h ε hε
    exact (hbad N).not_gt (hN (φ N) (hφ.id_le N) _ (hx N))

abbrev FailureByMovingPointsAndSubsequence := exercise_9_3_13

theorem exercise_9_3_14 :
    ¬ UniformLimitOn (fun n x => x ^ (n + 1)) (fun _ => 0) (Ioo 0 1) := by
  have hex (n : ℕ) : ∃ x ∈ Ioo (0 : ℝ) 1, 1 / 2 ≤ x ^ (n + 1) := by
    by_contra! h
    have hcl : (1 : ℝ) ∈ closure (Ioo (0 : ℝ) 1) := by rw [closure_Ioo zero_ne_one]; simp
    have hc : Continuous (fun x : ℝ => x ^ (n + 1)) := continuous_id.pow _
    have hb : (1 : ℝ) ^ (n + 1) ≤ 1 / 2 :=
      ContinuousWithinAt.closure_le hcl hc.continuousWithinAt continuousWithinAt_const
        (fun x hx => (h x hx).le)
    norm_num at hb
  choose x hx hpow using hex
  refine (exercise_9_3_13 ..).mpr ⟨1 / 2, by norm_num, x, id, strictMono_id, hx, fun n => ?_⟩
  rw [sub_zero]
  exact (hpow n).trans (le_abs_self _)

abbrev PowersFailMovingPointTestOnOpenUnitInterval := exercise_9_3_14

theorem exercise_9_3_8 :
    ∃ (F : ℕ → ℝ → ℝ) (f : ℝ → ℝ),
      (∀ a b : ℝ, Icc a b ⊆ Ioo 0 1 → UniformLimitOn F f (Icc a b)) ∧
      ¬ UniformLimitOn F f (Ioo 0 1) := by
  refine ⟨fun n x => x ^ (n + 1), fun _ => 0, fun a b hab => ?_, exercise_9_3_14⟩
  by_cases h : a ≤ b
  · have hb := hab (right_mem_Icc.mpr h)
    have ht := tendsto_pow_atTop_nhds_zero_of_lt_one hb.1.le hb.2
    refine (definition_9_9_iff ..).mpr fun ε hε => ?_
    obtain ⟨N, hN⟩ := eventually_atTop.mp (ht.eventually (gt_mem_nhds hε))
    refine ⟨N, fun n hn x hx => ?_⟩
    rw [sub_zero, abs_of_nonneg (pow_nonneg (hab hx).1.le _)]
    exact (pow_le_pow_left₀ (hab hx).1.le hx.2 _).trans_lt
      (hN (n + 1) (hn.trans (Nat.le_succ n)))
  · rw [Icc_eq_empty_of_lt (lt_of_not_ge h)]
    exact tendstoUniformlyOn_empty

abbrev CompactSubintervalsMissEndpointFailure := exercise_9_3_8

theorem exercise_9_3_19 (hF : UniformLimitOn F f E) (hg : UniformContinuous g) :
    UniformLimitOn (fun n => g ∘ F n) (g ∘ f) E :=
  hg.comp_tendstoUniformlyOn hF

abbrev UniformContinuityPreservesUniformLimits := @exercise_9_3_19

theorem exercise_9_3_23 (hF : UniformLimitOn F f univ) {x : ℝ} (hf : ContinuousAt f x) :
    Tendsto (fun n => F n (x + 1 / ((n : ℝ) + 1))) atTop (𝓝 (f x)) := by
  let y := fun n : ℕ => x + 1 / ((n : ℝ) + 1)
  have hy : Tendsto y atTop (𝓝 x) := by
    simpa [y] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add x
  have ht : Tendsto (fun n => F n (y n) - f (y n)) atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    obtain ⟨N, hN⟩ := (definition_9_9_iff ..).mp hF ε hε
    refine eventually_atTop.mpr ⟨N, fun n hn => ?_⟩
    simpa [Real.dist_eq] using hN n hn (y n) (mem_univ _)
  simpa [Function.comp_def, y] using ht.add (hf.tendsto.comp hy)

abbrev ShiftedEvaluationOfUniformLimit := @exercise_9_3_23

end Bruckner.ElementaryRealAnalysis.Chapter09
