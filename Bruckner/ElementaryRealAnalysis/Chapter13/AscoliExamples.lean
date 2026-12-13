import Bruckner.ElementaryRealAnalysis.Chapter13.Ascoli
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Choose

/-! Exercises 13.12.49–51 and 57. Positive harmonics and powers start
at index `n + 1`. The countable-cover argument uses no category theorem. -/

noncomputable section
namespace Bruckner.ElementaryRealAnalysis.Chapter13

open Set Filter
open scoped Topology

theorem exercise_13_12_49 :
    ¬ UniformEquicontinuous (fun (n : ℕ) (t : Icc (0 : ℝ) (2 * Real.pi)) =>
      Real.sin (((n : ℝ) + 1) * t.val)) := by
  intro h
  obtain ⟨δ, hd, hδ⟩ := (definition_13_100 _).mp h 1 zero_lt_one
  obtain ⟨n, hn⟩ := exists_nat_gt (Real.pi / 2 / δ)
  let k := (n : ℝ) + 1
  have hk : 1 ≤ k := le_add_of_nonneg_left (Nat.cast_nonneg n)
  have hk' : 0 < k := zero_lt_one.trans_le hk
  have hp := Real.pi_pos
  let t := Real.pi / 2 / k
  have ht : 0 < t := by unfold t; positivity
  have ht' : t < δ := (div_lt_iff₀ hk').mpr (by
    rw [mul_comm]
    exact (div_lt_iff₀ hd).mp (hn.trans (by dsimp [k]; linarith)))
  let x : Icc (0 : ℝ) (2 * Real.pi) := ⟨t, ht.le,
    (div_le_self (show 0 ≤ Real.pi / 2 by positivity) hk).trans (by linarith)⟩
  let z : Icc (0 : ℝ) (2 * Real.pi) := ⟨0, le_rfl, by positivity⟩
  have hxz : dist x z < δ := by
    rw [Subtype.dist_eq, Real.dist_eq]
    simpa only [x, z, sub_zero, abs_of_pos ht] using ht'
  have hbad := hδ x z hxz n
  change |Real.sin (k * t) - Real.sin (k * 0)| < 1 at hbad
  have hkt : k * t = Real.pi / 2 := by
    unfold t
    rw [mul_div_cancel₀ _ hk'.ne']
  simp [hkt] at hbad

abbrev PositiveSineHarmonicsNotEquicontinuous := exercise_13_12_49

theorem note_369 :
    ¬ Equicontinuous (fun (n : ℕ) (t : Icc (0 : ℝ) (2 * Real.pi)) =>
      Real.sin (((n : ℝ) + 1) * t.val)) :=
  fun h => exercise_13_12_49 ((p918_l15 _).mpr h)

abbrev SineHarmonicsFailEvenPointwiseEquicontinuity := note_369

theorem exercise_13_12_50 (f : ℝ → ℝ) :
    UniformEquicontinuous (fun s t : ℝ => f (t - s)) ↔ UniformContinuous f := by
  constructor
  · intro h
    simpa using h.uniformContinuous 0
  · intro h
    refine Metric.uniformEquicontinuous_iff.mpr fun ε he => ?_
    obtain ⟨δ, hd, hu⟩ := Metric.uniformContinuous_iff.mp h ε he
    refine ⟨δ, hd, fun x y hxy s => hu ?_⟩
    simpa only [Real.dist_eq, sub_sub_sub_cancel_right] using hxy

abbrev TranslationFamilyIffUniformContinuity := exercise_13_12_50

theorem exercise_13_12_50_counterexample :
    Continuous (fun t : ℝ => t ^ 2) ∧
      ¬ UniformEquicontinuous (fun s t : ℝ => (t - s) ^ 2) := by
  refine ⟨continuous_id.pow 2, fun h => ?_⟩
  obtain ⟨δ, hd, hu⟩ := (definition_13_100 _).mp h 1 zero_lt_one
  let t := δ / 2
  have ht : 0 < t := half_pos hd
  have hx : dist t 0 < δ := by rw [Real.dist_eq, sub_zero, abs_of_pos ht]; exact half_lt_self hd
  have hh := (abs_lt.mp (hu t 0 hx (-t⁻¹))).2
  have hinv := mul_inv_cancel₀ ht.ne'
  nlinarith [sq_nonneg t]

abbrev ContinuousSquareHasUncontrolledTranslations := exercise_13_12_50_counterexample

theorem exercise_13_12_51_unit :
    ¬ UniformEquicontinuous (fun (n : ℕ) (x : Icc (0 : ℝ) 1) => x.val ^ (n + 1)) := by
  intro h
  obtain ⟨δ, hd, hu⟩ := (definition_13_100 _).mp h (1 / 2) (by norm_num)
  obtain ⟨t, ht, ht'⟩ := exists_between (max_lt (show (0 : ℝ) < 1 by norm_num)
    (show 1 - δ < 1 by linarith))
  have ht₀ := (le_max_left _ _).trans ht.le
  have htδ := (le_max_right _ _).trans_lt ht
  let x : Icc (0 : ℝ) 1 := ⟨t, ht₀, ht'.le⟩
  let y : Icc (0 : ℝ) 1 := ⟨1, zero_le_one, le_rfl⟩
  have hxy : dist y x < δ := by
    rw [Subtype.dist_eq, Real.dist_eq]
    change |1 - t| < δ
    rw [abs_of_pos (sub_pos.mpr ht')]
    linarith
  obtain ⟨n, hn, hp⟩ := ((eventually_gt_atTop (0 : ℕ)).and
    ((tendsto_pow_atTop_nhds_zero_of_lt_one ht₀ ht').eventually
      (gt_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num)))).exists
  cases n with
  | zero => exact (lt_irrefl _ hn).elim
  | succ n =>
    have hbad := (abs_lt.mp (hu y x hxy n)).2
    change 1 ^ (n + 1) - t ^ (n + 1) < (1 : ℝ) / 2 at hbad
    rw [one_pow] at hbad
    change t ^ (n + 1) < 1 / 2 at hp
    linarith

abbrev PositivePowersNotEquicontinuousAtOne := exercise_13_12_51_unit

theorem exercise_13_12_51_half :
    UniformEquicontinuous (fun (n : ℕ) (x : Icc (0 : ℝ) (1 / 2)) => x.val ^ (n + 1)) := by
  refine p918_l19 (M := 2) (by norm_num) ?_
  intro n x y
  rw [Subtype.dist_eq, Real.dist_eq]
  suffices ∀ k : ℕ, |x.val ^ k - y.val ^ k| ≤ 2 * |x.val - y.val| from this (n + 1)
  intro k
  induction k with
  | zero => simp only [pow_zero, sub_self, abs_zero]; positivity
  | succ k ih =>
    have hy : y.val ^ k ≤ 1 := pow_le_one₀ y.property.1 (by linarith [y.property.2])
    calc
      _ = |x.val * (x.val ^ k - y.val ^ k) + y.val ^ k * (x.val - y.val)| := by
        rw [pow_succ, pow_succ]; congr 1; ring
      _ ≤ |x.val * (x.val ^ k - y.val ^ k)| + |y.val ^ k * (x.val - y.val)| :=
        abs_add_le _ _
      _ ≤ 1 / 2 * (2 * |x.val - y.val|) + 1 * |x.val - y.val| := by
        rw [abs_mul, abs_mul, abs_of_nonneg x.property.1,
          abs_of_nonneg (pow_nonneg y.property.1 k)]
        exact add_le_add (mul_le_mul x.property.2 ih (abs_nonneg _) (by norm_num))
          (mul_le_mul_of_nonneg_right hy (abs_nonneg _))
      _ = _ := by ring

abbrev PositivePowersEquicontinuousOnHalfInterval := exercise_13_12_51_half

theorem p917_l30 {a b : ℝ} (hab : a < b) :
    ∃ K : Set C(Icc a b, ℝ), IsClosed K ∧ Bornology.IsBounded K ∧ ¬ IsCompact K := by
  let K := Metric.closedBall (0 : C(Icc a b, ℝ)) 1
  refine ⟨K, Metric.isClosed_closedBall, Metric.isBounded_closedBall, fun hc => ?_⟩
  have he := ((theorem_13_102 hc.isClosed).mp hc).2
  obtain ⟨δ, hd, hu⟩ := (definition_13_100 _).mp he 1 zero_lt_one
  let r := min (δ / 2) (b - a)
  have hr : 0 < r := lt_min (half_pos hd) (sub_pos.mpr hab)
  let f : C(Icc a b, ℝ) := ⟨fun x => min 1 ((x.val - a) / r), by fun_prop⟩
  have hf : f ∈ K := by
    change dist f 0 ≤ 1
    rw [dist_zero_right, f.norm_le zero_le_one]
    intro x
    rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ f x from
      le_min zero_le_one (div_nonneg (sub_nonneg.mpr x.property.1) hr.le))]
    exact min_le_left _ _
  let x : Icc a b := ⟨a + r, by linarith, by linarith [show r ≤ b - a from min_le_right _ _]⟩
  let y : Icc a b := ⟨a, le_rfl, hab.le⟩
  have hxy : dist x y < δ := by
    rw [Subtype.dist_eq, Real.dist_eq]
    change |a + r - a| < δ
    rw [add_sub_cancel_left, abs_of_pos hr]
    exact (min_le_left _ _).trans_lt (half_lt_self hd)
  have hbad := hu x y hxy ⟨f, hf⟩
  simp [ascoliFamily, f, x, y, hr.ne'] at hbad

abbrev ClosedBoundedNoncompactIntervalFamily := @p917_l30

theorem exercise_13_12_57 (K : ℕ → Set C(Icc (0 : ℝ) 1, ℝ)) (hc : ∀ n, IsCompact (K n)) :
    ¬ {f : C(Icc (0 : ℝ) 1, ℝ) | ∀ x, |f x| ≤ 1} ⊆ ⋃ n, K n := by
  let w (n : ℕ) : ℝ := 1 / 2 / 2 ^ n
  have hw (n : ℕ) : 0 < w n := by unfold w; positivity
  have hsum : Summable w := summable_geometric_two' 1
  have control (n : ℕ) := (definition_13_100 _).mp
    (((theorem_13_102 (hc n).isClosed).mp (hc n)).2) (w n) (hw n)
  choose δ hd hu using control
  let r (n : ℕ) := min (δ n / 2) 1
  have hr (n : ℕ) : 0 < r n := lt_min (half_pos (hd n)) zero_lt_one
  let F (n : ℕ) (x : Icc (0 : ℝ) 1) := w n * min 1 (x.val / r n)
  have hpos (n) (x) : 0 ≤ F n x :=
    mul_nonneg (hw n).le (le_min zero_le_one (div_nonneg x.property.1 (hr n).le))
  have hle (n) (x) : F n x ≤ w n :=
    mul_le_of_le_one_right (hw n).le (min_le_left _ _)
  have hbound (n) (x) : ‖F n x‖ ≤ w n := by
    rw [Real.norm_eq_abs, abs_of_nonneg (hpos n x)]
    exact hle n x
  let f : C(Icc (0 : ℝ) 1, ℝ) :=
    ⟨fun x => ∑' n, F n x, continuous_tsum (f := F)
      (fun n => by unfold F; fun_prop) hsum hbound⟩
  have hs (x) : Summable (fun n => F n x) :=
    Summable.of_nonneg_of_le (fun n => hpos n x) (fun n => hle n x) hsum
  have hf : ∀ x, |f x| ≤ 1 := by
    intro x
    change |∑' n, F n x| ≤ 1
    rw [abs_of_nonneg (tsum_nonneg (fun n => hpos n x))]
    exact ((hs x).tsum_le_tsum (fun n => hle n x) hsum).trans_eq (tsum_geometric_two' 1)
  intro hcover
  have hmem : f ∈ ⋃ n, K n := hcover hf
  obtain ⟨n, hn⟩ := mem_iUnion.mp hmem
  let x : Icc (0 : ℝ) 1 := ⟨r n, (hr n).le, min_le_right _ _⟩
  let z : Icc (0 : ℝ) 1 := ⟨0, le_rfl, zero_le_one⟩
  have hz : f z = 0 := by simp [f, z, F]
  have hx : w n ≤ f x := by
    have hx' : F n x = w n := by simp [F, x, (hr n).ne']
    exact hx'.symm.le.trans ((hs x).le_tsum n (fun i _ => hpos i x))
  have hdist : dist x z < δ n := by
    rw [Subtype.dist_eq, Real.dist_eq]
    change |r n - 0| < δ n
    rw [sub_zero, abs_of_pos (hr n)]
    exact (min_le_left _ _).trans_lt (half_lt_self (hd n))
  have hbad : |f x - f z| < w n := hu n x z hdist ⟨f, hn⟩
  rw [hz, sub_zero] at hbad
  exact hx.not_gt ((le_abs_self _).trans_lt hbad)

abbrev NoCountableCompactCoverOfContinuousUnitBall := exercise_13_12_57

end Bruckner.ElementaryRealAnalysis.Chapter13
