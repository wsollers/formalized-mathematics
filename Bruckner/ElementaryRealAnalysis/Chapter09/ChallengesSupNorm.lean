import Bruckner.ElementaryRealAnalysis.Chapter04.LocalBounds
import Bruckner.ElementaryRealAnalysis.Chapter09.UniformCauchy
import Bruckner.ElementaryRealAnalysis.Chapter09.UniformExercises
import Mathlib.Data.ENNReal.Inv
import Mathlib.Order.Filter.AtTopBot.Prod
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Order.DenselyOrdered

/-! §9.9, Problem 9.9.3 (PDF 612–613). Use the same extended supremum
as in Exercise 9.3.12. The absolute values are nonnegative, so the empty
supremum is zero; unbounded absolute values give infinity. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter09

open Set Filter
open scoped Topology ENNReal

noncomputable section

abbrev exercise_9_9_3_definition (E : Set ℝ) (f : ℝ → ℝ) : ℝ≥0∞ :=
  ⨆ x ∈ E, ENNReal.ofReal |f x|

abbrev SupNormOn := exercise_9_9_3_definition

private theorem point_le_supNorm (E : Set ℝ) (f : ℝ → ℝ) {x : ℝ} (hx : x ∈ E) :
    ENNReal.ofReal |f x| ≤ SupNormOn E f :=
  le_iSup_of_le x (le_iSup_of_le hx le_rfl)

private theorem supNorm_le {E : Set ℝ} {f : ℝ → ℝ} {M : ℝ≥0∞}
    (h : ∀ x ∈ E, ENNReal.ofReal |f x| ≤ M) : SupNormOn E f ≤ M :=
  iSup_le fun x => iSup_le fun hx => h x hx

/-! ### Relation to the ordinary real supremum -/

theorem exercise_9_9_3_empty (f : ℝ → ℝ) : SupNormOn ∅ f = 0 := by
  simp [SupNormOn, exercise_9_9_3_definition]

abbrev EmptyDomainSupNormIsZero := exercise_9_9_3_empty

theorem exercise_9_9_3_finite (E : Set ℝ) (f : ℝ → ℝ) :
    SupNormOn E f ≠ ∞ ↔ Chapter04.GloballyBoundedOn f E := by
  constructor
  · intro h
    exact ⟨(SupNormOn E f).toReal, fun x hx =>
      (ENNReal.ofReal_le_iff_le_toReal h).mp (point_le_supNorm E f hx)⟩
  · rintro ⟨M, hM⟩
    have h : SupNormOn E f ≤ ENNReal.ofReal M :=
      supNorm_le fun x hx => ENNReal.ofReal_le_ofReal (hM x hx)
    exact (h.trans_lt ENNReal.ofReal_lt_top).ne

abbrev FiniteSupNormIffBoundedOnDomain := exercise_9_9_3_finite

theorem exercise_9_9_3_unbounded (E : Set ℝ) (f : ℝ → ℝ) :
    SupNormOn E f = ∞ ↔ ¬ Chapter04.GloballyBoundedOn f E := by
  rw [← exercise_9_9_3_finite, ne_eq, not_not]

abbrev InfiniteSupNormIffUnboundedOnDomain := exercise_9_9_3_unbounded

theorem exercise_9_9_3_real {E : Set ℝ} {f : ℝ → ℝ} (he : E.Nonempty)
    (hb : Chapter04.GloballyBoundedOn f E) :
    IsLUB ((fun x => |f x|) '' E) (SupNormOn E f).toReal := by
  have hfin := (exercise_9_9_3_finite E f).mpr hb
  constructor
  · rintro _ ⟨x, hx, rfl⟩
    exact (ENNReal.ofReal_le_iff_le_toReal hfin).mp (point_le_supNorm E f hx)
  · intro M hM
    have hu (x : ℝ) (hx : x ∈ E) : |f x| ≤ M := hM (mem_image_of_mem _ hx)
    obtain ⟨a, ha⟩ := he
    exact ENNReal.toReal_le_of_le_ofReal ((abs_nonneg _).trans (hu a ha))
      (supNorm_le fun x hx => ENNReal.ofReal_le_ofReal (hu x hx))

abbrev RealSupNormIsLeastUpperBound := @exercise_9_9_3_real

/-- This applies both to the errors in (d) and to the two-index differences
in (e). Finiteness is needed only eventually, and only for the differences.
Without it `toReal` could replace an infinite error by zero. -/
theorem exercise_9_9_3_real_limit {ι : Type*} (p : Filter ι) (E : Set ℝ) (G : ι → ℝ → ℝ) :
    Tendsto (fun i => SupNormOn E (G i)) p (𝓝 0) ↔
      (∀ᶠ i in p, Chapter04.GloballyBoundedOn (G i) E) ∧
      Tendsto (fun i => (SupNormOn E (G i)).toReal) p (𝓝 0) := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · exact (h.eventually (gt_mem_nhds ENNReal.zero_lt_top)).mono fun i hi =>
        (exercise_9_9_3_finite E (G i)).mp hi.ne
    · simpa only [Function.comp_def, ENNReal.toReal_zero] using
        (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h
  · rintro ⟨hb, ht⟩
    have h := ENNReal.tendsto_ofReal ht
    rw [ENNReal.ofReal_zero] at h
    exact h.congr' (hb.mono fun i hi =>
      ENNReal.ofReal_toReal ((exercise_9_9_3_finite E (G i)).mpr hi))

abbrev VanishingSupNormByEventualBoundsAndRealLimit := @exercise_9_9_3_real_limit

/-! ### The six parts of the problem -/

theorem exercise_9_9_3_a (E : Set ℝ) (f : ℝ → ℝ) :
    SupNormOn E f = 0 ↔ ∀ x ∈ E, f x = 0 := by
  constructor
  · intro h x hx
    have h₀ : ENNReal.ofReal |f x| = 0 :=
      le_antisymm ((point_le_supNorm E f hx).trans h.le) bot_le
    exact abs_eq_zero.mp (le_antisymm (ENNReal.ofReal_eq_zero.mp h₀) (abs_nonneg _))
  · intro h
    refine le_antisymm (supNorm_le fun x hx => ?_) bot_le
    simp only [h x hx, abs_zero, ENNReal.ofReal_zero, le_refl]

abbrev SupNormVanishesExactlyForZeroOnTheDomain := exercise_9_9_3_a

/-- The extended product has `0 * ∞ = 0`, as required for the zero scalar. -/
theorem exercise_9_9_3_b (E : Set ℝ) (f : ℝ → ℝ) (c : ℝ) :
    SupNormOn E (fun x => c * f x) = ENNReal.ofReal |c| * SupNormOn E f := by
  simp only [SupNormOn, exercise_9_9_3_definition, abs_mul,
    ENNReal.ofReal_mul (abs_nonneg c), ENNReal.mul_iSup]

abbrev SupNormOfARealMultiple := exercise_9_9_3_b

theorem exercise_9_9_3_c (E : Set ℝ) (f g : ℝ → ℝ) :
    SupNormOn E (fun x => f x + g x) ≤ SupNormOn E f + SupNormOn E g := by
  refine supNorm_le fun x hx => ?_
  calc
    ENNReal.ofReal |f x + g x| ≤ ENNReal.ofReal (|f x| + |g x|) :=
      ENNReal.ofReal_le_ofReal (abs_add_le _ _)
    _ ≤ ENNReal.ofReal |f x| + ENNReal.ofReal |g x| := ENNReal.ofReal_add_le
    _ ≤ SupNormOn E f + SupNormOn E g :=
      add_le_add (point_le_supNorm E f hx) (point_le_supNorm E g hx)

abbrev SupNormTriangleInequality := exercise_9_9_3_c

theorem exercise_9_9_3_d (E : Set ℝ) (F : ℕ → ℝ → ℝ) (f : ℝ → ℝ) :
    UniformLimitOn F f E ↔
      Tendsto (fun n => SupNormOn E (fun x => f x - F n x)) atTop (𝓝 0) := by
  have he (n : ℕ) (x : ℝ) : |F n x - f x| = |f x - F n x| := abs_sub_comm _ _
  simpa only [SupNormOn, exercise_9_9_3_definition, he] using exercise_9_3_12 F f E

abbrev UniformLimitIffSupNormOfErrorVanishes := exercise_9_9_3_d

/-- The product order sends both indices independently to infinity. -/
theorem exercise_9_9_3_e (E : Set ℝ) (F : ℕ → ℝ → ℝ) :
    (∃ f, UniformLimitOn F f E) ↔
      Tendsto (fun p : ℕ × ℕ => SupNormOn E (fun x => F p.1 x - F p.2 x)) atTop (𝓝 0) := by
  rw [theorem_9_12, definition_9_11_iff]
  constructor
  · intro h
    refine ENNReal.tendsto_nhds_zero.mpr fun ε hε => ?_
    obtain ⟨r, _, hr, hrε⟩ := ENNReal.lt_iff_exists_real_btwn.mp hε
    obtain ⟨N, hN⟩ := h r (ENNReal.ofReal_pos.mp hr)
    refine eventually_atTop_prod_self'.mpr ⟨N, fun m hm n hn => ?_⟩
    exact supNorm_le fun x hx =>
      (ENNReal.ofReal_le_ofReal (hN m hm n hn x hx).le).trans hrε.le
  · intro h ε hε
    obtain ⟨N, hN⟩ := eventually_atTop_prod_self'.mp
      (h.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr hε)))
    refine ⟨N, fun m hm n hn x hx => (ENNReal.ofReal_lt_ofReal_iff hε).mp ?_⟩
    exact (point_le_supNorm E (fun y => F m y - F n y) hx).trans_lt (hN m hm n hn)

abbrev UniformConvergenceIffPairwiseSupNormDifferencesVanish := exercise_9_9_3_e

private theorem powerSupNorm (k : ℕ) :
    SupNormOn (Ioo 0 1) (fun x => x ^ k) = 1 := by
  apply le_antisymm
  · refine supNorm_le fun x hx => ENNReal.ofReal_le_one.mpr ?_
    rw [abs_of_nonneg (pow_nonneg hx.1.le k)]
    exact pow_le_one₀ hx.1.le hx.2.le
  · have h₁ : (1 : ℝ) ∈ closure (Ioo (0 : ℝ) 1) := by rw [closure_Ioo zero_ne_one]; simp
    have hc : Continuous (fun x : ℝ => ENNReal.ofReal |x ^ k|) :=
      ENNReal.continuous_ofReal.comp (continuous_id.pow k).abs
    have h : ENNReal.ofReal |(1 : ℝ) ^ k| ≤ SupNormOn (Ioo 0 1) (fun x => x ^ k) :=
      ContinuousWithinAt.closure_le h₁ hc.continuousWithinAt continuousWithinAt_const
        (fun _ hx => point_le_supNorm (Ioo 0 1) (fun x => x ^ k) hx)
    simpa only [one_pow, abs_one, ENNReal.ofReal_one] using h

/-- The supremum is approached at the missing endpoint. The sequence
starts at the positive exponent one, even though the calculation works for zero. -/
theorem exercise_9_9_3_f :
    (∀ k : ℕ, SupNormOn (Ioo 0 1) (fun x => x ^ k) = 1) ∧
      ¬ UniformLimitOn (fun n x => x ^ (n + 1)) (fun _ => 0) (Ioo 0 1) := by
  refine ⟨powerSupNorm, fun hu => ?_⟩
  have ht := (exercise_9_9_3_d (Ioo 0 1) (fun n x => x ^ (n + 1)) (fun _ => 0)).mp hu
  obtain ⟨n, hn⟩ := (ht.eventually (gt_mem_nhds (zero_lt_one : (0 : ℝ≥0∞) < 1))).exists
  have he : SupNormOn (Ioo 0 1) (fun x => 0 - x ^ (n + 1)) = 1 := by
    simpa only [SupNormOn, exercise_9_9_3_definition, zero_sub, abs_neg] using powerSupNorm (n + 1)
  exact hn.not_ge he.ge

abbrev PowersHaveUnitSupNormAndDoNotConvergeUniformlyToZero := exercise_9_9_3_f

end

end Bruckner.ElementaryRealAnalysis.Chapter09
