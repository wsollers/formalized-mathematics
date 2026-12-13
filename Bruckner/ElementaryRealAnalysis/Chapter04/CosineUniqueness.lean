import Bruckner.ElementaryRealAnalysis.Chapter03.Ordered
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! §4.1, PDF 239:9–19 (printed 217). The even case of Cantor's uniqueness
argument. Riemann's second differences recover the **ordered** sum; only
the twice integrated series is integrated against a cosine. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter04

open Filter Finset
open scoped Topology Real

noncomputable section

private def sincWeight (x : ℝ) : ℝ := Real.sinc x ^ 2

private def sincBudget (x : ℝ) : ℝ := sincWeight x + 16 / (1 + x)

-- Up to π the weight decreases. Beyond π bound only its upward excursions:
-- dividing by the larger square already helps in that direction.
private lemma sinc_increase {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    sincWeight y - sincWeight x ≤ 8 / (1 + x) - 8 / (1 + y) := by
  have hy := hx.trans_le hxy
  by_cases hπ : y ≤ π
  · have h : slope Real.sin 0 y ≤ slope Real.sin 0 x :=
      strictConcaveOn_sin_Icc.concaveOn.antitoneOn_slope_gt
        ⟨le_rfl, Real.pi_pos.le⟩ ⟨⟨hx.le, hxy.trans hπ⟩, hx⟩ ⟨⟨hy.le, hπ⟩, hy⟩ hxy
    simp only [slope_def_field, Real.sin_zero, sub_zero] at h
    have hs := pow_le_pow_left₀
      (div_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hy.le hπ) hy.le) h 2
    unfold sincWeight
    rw [Real.sinc_of_ne_zero hy.ne', Real.sinc_of_ne_zero hx.ne']
    exact (sub_nonpos.mpr hs).trans (sub_nonneg.mpr
      (div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)))
  have hlarge : 1 ≤ y := by linarith [Real.two_le_pi]
  have hs : Real.sin y ^ 2 - Real.sin x ^ 2 ≤ 2 * (y - x) := by
    calc
      _ = (Real.sin y + Real.sin x) * (Real.sin y - Real.sin x) := by ring
      _ ≤ |(Real.sin y + Real.sin x) * (Real.sin y - Real.sin x)| := le_abs_self _
      _ ≤ 2 * (y - x) := by
        rw [abs_mul]
        refine mul_le_mul ?_ ?_ (abs_nonneg _) (by norm_num)
        · exact (abs_add_le _ _).trans (by linarith [Real.abs_sin_le_one x, Real.abs_sin_le_one y])
        · simpa only [abs_of_nonneg (sub_nonneg.mpr hxy)] using Real.abs_sin_sub_sin_le y x
  have hd : (1 + x) * (1 + y) ≤ 4 * y ^ 2 := by
    calc
      _ ≤ (2 * y) * (2 * y) := mul_le_mul (by linarith) (by linarith)
        (by positivity) (by positivity)
      _ = _ := by ring
  calc
    _ ≤ Real.sin y ^ 2 / y ^ 2 - Real.sin x ^ 2 / y ^ 2 := by
      unfold sincWeight
      rw [Real.sinc_of_ne_zero hy.ne', Real.sinc_of_ne_zero hx.ne', div_pow, div_pow]
      exact sub_le_sub_left (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
        (pow_le_pow_left₀ hx.le hxy 2)) _
    _ ≤ 2 * (y - x) / y ^ 2 := by
      rw [← sub_div]
      exact div_le_div_of_nonneg_right hs (sq_nonneg _)
    _ ≤ 8 * (y - x) / ((1 + x) * (1 + y)) := by
      apply (div_le_div_iff₀ (show 0 < y ^ 2 by positivity)
        (show 0 < (1 + x) * (1 + y) by positivity)).mpr
      calc
        _ ≤ 2 * (y - x) * (4 * y ^ 2) :=
          mul_le_mul_of_nonneg_left hd (mul_nonneg (by norm_num) (sub_nonneg.mpr hxy))
        _ = _ := by ring
    _ = _ := by field_simp; ring

private lemma sinc_variation {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    |sincWeight x - sincWeight y| ≤ sincBudget x - sincBudget y := by
  have h := sinc_increase hx hxy
  have h' : 8 / (1 + y) ≤ 8 / (1 + x) :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
  unfold sincBudget
  rw [abs_le]
  simp only [div_eq_mul_inv] at h h' ⊢
  constructor <;> linarith

-- Summation by parts with the boundary term retained at the next index.
private lemma weighted_prefix_bound {b w v : ℕ → ℝ} {δ : ℝ} (hδ : 0 ≤ δ)
    (hb : ∀ n, |∑ k ∈ range n, b k| ≤ δ)
    (hw : ∀ n, |w n| ≤ v n) (hv : ∀ n, |w n - w (n + 1)| ≤ v n - v (n + 1))
    (n : ℕ) : |∑ k ∈ range n, b k * w k| ≤ δ * v 0 := by
  have aux (m : ℕ) :
      |(∑ k ∈ range m, b k * w k) - (∑ k ∈ range m, b k) * w m| ≤ δ * (v 0 - v m) := by
    induction m with
    | zero => simp
    | succ m ih =>
      calc
        _ = |((∑ k ∈ range m, b k * w k) - (∑ k ∈ range m, b k) * w m) +
              (∑ k ∈ range (m + 1), b k) * (w m - w (m + 1))| := by
          simp only [sum_range_succ]
          congr 1
          ring
        _ ≤ δ * (v 0 - v m) + δ * (v m - v (m + 1)) := by
          refine (abs_add_le _ _).trans (add_le_add ih ?_)
          rw [abs_mul]
          exact mul_le_mul (hb _) (hv m) (abs_nonneg _) hδ
        _ = _ := by ring
  calc
    _ = |((∑ k ∈ range n, b k * w k) - (∑ k ∈ range n, b k) * w n) +
          (∑ k ∈ range n, b k) * w n| := by rw [sub_add_cancel]
    _ ≤ δ * (v 0 - v n) + δ * v n := by
      refine (abs_add_le _ _).trans (add_le_add (aux n) ?_)
      rw [abs_mul]
      exact mul_le_mul (hb n) (hw n) (abs_nonneg _) hδ
    _ = _ := by ring

private lemma sinc_method {b : ℕ → ℝ} {s : ℝ} (hb : Chapter03.OrderedSum b s)
    {S : ℝ → ℝ} (hS : ∀ t : ℝ, 0 < t →
      Chapter03.OrderedSum (fun k => b k * sincWeight (((k : ℝ) + 1) * t)) (S t)) :
    Tendsto S (𝓝[>] 0) (𝓝 s) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  unfold Chapter03.OrderedSum Chapter03.definition_3_6 at hb
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hb (ε / 40) (by positivity)
  have htail (n : ℕ) : |∑ k ∈ range n, b (N + k)| ≤ ε / 20 := by
    calc
      _ = dist (∑ k ∈ range (N + n), b k) (∑ k ∈ range N, b k) := by
        rw [Real.dist_eq, sum_range_add, add_sub_cancel_left]
      _ ≤ dist (∑ k ∈ range (N + n), b k) s + dist s (∑ k ∈ range N, b k) :=
        dist_triangle _ _ _
      _ ≤ _ := by
        rw [dist_comm s]
        linarith [hN (N + n) (Nat.le_add_right _ _), hN N le_rfl]
  let P (t : ℝ) := ∑ k ∈ range N, b k * sincWeight (((k : ℝ) + 1) * t)
  have hP : Continuous P := by unfold P sincWeight; fun_prop
  have hp0 : P 0 = ∑ k ∈ range N, b k := by simp [P, sincWeight]
  have hp : Tendsto P (𝓝[>] 0) (𝓝 (P 0)) := hP.continuousWithinAt
  filter_upwards [Metric.tendsto_nhds.mp hp (ε / 40) (by positivity),
    self_mem_nhdsWithin] with t ht ht0
  change 0 < t at ht0
  let x (k : ℕ) : ℝ := (((N + k : ℕ) : ℝ) + 1) * t
  have hx (k : ℕ) : 0 < x k := by unfold x; positivity
  have hstep (k : ℕ) : x k ≤ x (k + 1) := by
    unfold x
    apply mul_le_mul_of_nonneg_right _ ht0.le
    push_cast
    linarith
  have hw (k : ℕ) : |sincWeight (x k)| ≤ sincBudget (x k) := by
    unfold sincBudget sincWeight
    rw [abs_of_nonneg (sq_nonneg _)]
    have := hx k
    exact le_add_of_nonneg_right (by positivity)
  have hv : sincBudget (x 0) ≤ 17 := by
    have ha : sincWeight (x 0) ≤ 1 :=
      (sq_le_one_iff_abs_le_one _).mpr (Real.abs_sinc_le_one _)
    have hd : 16 / (1 + x 0) ≤ 16 / (1 : ℝ) :=
      div_le_div_of_nonneg_left (by norm_num) one_pos (by linarith [hx 0])
    unfold sincBudget
    linarith
  have hl : Chapter03.OrderedSum (fun k => b (N + k) * sincWeight (x k)) (S t - P t) :=
    (Chapter03.p145_l26 _ N _).mp (hS t ht0)
  unfold Chapter03.OrderedSum Chapter03.definition_3_6 at hl
  have hbound : dist (S t) (P t) ≤ ε / 20 * 17 := by
    rw [Real.dist_eq]
    refine le_of_tendsto' hl.abs fun n => ?_
    exact (weighted_prefix_bound (δ := ε / 20) (b := fun k => b (N + k))
      (w := fun k => sincWeight (x k))
      (v := fun k => sincBudget (x k)) (by positivity) htail hw
      (fun k => sinc_variation (hx k) (hstep k)) n).trans
        (mul_le_mul_of_nonneg_left hv (by positivity))
  have hlast : dist (P 0) s < ε / 40 := by rw [hp0]; exact hN N le_rfl
  exact (dist_triangle4 (S t) (P t) (P 0) s).trans_lt (by linarith)

-- Use the negative of the usual second difference, so its multiplier is positive.
private def curvature (F : ℝ → ℝ) (x t : ℝ) : ℝ :=
  (2 * F x - F (x + 2 * t) - F (x - 2 * t)) / (4 * t ^ 2)

private def cosineTerm (a : ℕ → ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  a n / ((n : ℝ) + 1) ^ 2 * Real.cos (((n : ℝ) + 1) * x)

private lemma cosine_curvature (a : ℕ → ℝ) (n : ℕ) (x : ℝ) {t : ℝ} (ht : 0 < t) :
    a n * Real.cos (((n : ℝ) + 1) * x) * sincWeight (((n : ℝ) + 1) * t) =
      curvature (cosineTerm a n) x t := by
  let r := (n : ℝ) + 1
  have hr : 0 < r := by unfold r; positivity
  change a n * Real.cos (r * x) * Real.sinc (r * t) ^ 2 =
    (2 * (a n / r ^ 2 * Real.cos (r * x)) -
      a n / r ^ 2 * Real.cos (r * (x + 2 * t)) -
      a n / r ^ 2 * Real.cos (r * (x - 2 * t))) / (4 * t ^ 2)
  rw [Real.sinc_of_ne_zero (mul_pos hr ht).ne', mul_add r x, mul_sub r x,
    show r * (2 * t) = 2 * (r * t) by ring, Real.cos_add, Real.cos_sub,
    Real.cos_two_mul_eq_one_sub]
  field_simp
  ring

private lemma curvature_limit {a : ℕ → ℝ} {s : ℝ} {F : ℝ → ℝ}
    (hF : ∀ x, HasSum (fun n => cosineTerm a n x) (F x)) (x : ℝ)
    (h : Chapter03.OrderedSum (fun n => a n * Real.cos (((n : ℝ) + 1) * x)) s) :
    Tendsto (curvature F x) (𝓝[>] 0) (𝓝 s) := by
  refine sinc_method h fun t ht => ?_
  have hs := ((((hF x).mul_left 2).sub (hF (x + 2 * t))).sub
    (hF (x - 2 * t))).div_const (4 * t ^ 2)
  exact (hs.congr_fun (g := fun n =>
    a n * Real.cos (((n : ℝ) + 1) * x) * sincWeight (((n : ℝ) + 1) * t))
    (fun n => cosine_curvature a n x ht)).tendsto_sum_nat

-- On a symmetric interval the endpoint values agree. Adding c x², c > s/2,
-- rules out an interior maximum, without assuming any first derivatives.
private lemma curvature_barrier {F : ℝ → ℝ} {s : ℝ} (hF : Continuous F)
    (he : ∀ x, F (-x) = F x) (h : ∀ x, Tendsto (curvature F x) (𝓝[>] 0) (𝓝 s))
    {z : ℝ} (hz : 0 ≤ z) : F 0 ≤ F z + s / 2 * z ^ 2 := by
  have hl : Tendsto (fun c : ℝ => F z + c * z ^ 2) (𝓝[>] (s / 2))
      (𝓝 (F z + s / 2 * z ^ 2)) :=
    (show Continuous (fun c : ℝ => F z + c * z ^ 2) by fun_prop).continuousWithinAt
  refine ge_of_tendsto hl (eventually_mem_nhdsWithin.mono fun c hc => ?_)
  change s / 2 < c at hc
  let G (x : ℝ) := F x + c * x ^ 2
  have hG : Continuous G := by unfold G; fun_prop
  have hzero : (0 : ℝ) ∈ Set.Icc (-z) z := ⟨neg_nonpos.mpr hz, hz⟩
  obtain ⟨x, ⟨hleft, hright⟩, hmax⟩ :=
    isCompact_Icc.exists_isMaxOn ⟨0, hzero⟩ hG.continuousOn
  have hm : G 0 ≤ G x := hmax hzero
  rcases hleft.eq_or_lt with heq | hleft
  · simpa only [← heq, G, he z, neg_sq, zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero]
      using hm
  rcases hright.eq_or_lt with heq | hright
  · simpa [heq, G] using hm
  have hlow : 2 * c ≤ s := by
    apply ge_of_tendsto (h x)
    have ha : ∀ᶠ t : ℝ in 𝓝[>] 0, t < (x + z) / 2 :=
      nhdsWithin_le_nhds (gt_mem_nhds (by linarith))
    have hb : ∀ᶠ t : ℝ in 𝓝[>] 0, t < (z - x) / 2 :=
      nhdsWithin_le_nhds (gt_mem_nhds (by linarith))
    filter_upwards [ha, hb, self_mem_nhdsWithin] with t ha' hb' ht
    change 0 < t at ht
    have hplus : G (x + 2 * t) ≤ G x :=
      hmax (show x + 2 * t ∈ Set.Icc (-z) z from ⟨by linarith, by linarith⟩)
    have hminus : G (x - 2 * t) ≤ G x :=
      hmax (show x - 2 * t ∈ Set.Icc (-z) z from ⟨by linarith, by linarith⟩)
    unfold G at hplus hminus
    unfold curvature
    apply (le_div_iff₀ (show 0 < 4 * t ^ 2 by positivity)).mpr
    linarith only [hplus, hminus]
  linarith

private lemma curvature_identity {F : ℝ → ℝ} {s : ℝ} (hF : Continuous F)
    (he : ∀ x, F (-x) = F x) (h : ∀ x, Tendsto (curvature F x) (𝓝[>] 0) (𝓝 s))
    (x : ℝ) : F x + s / 2 * x ^ 2 = F 0 := by
  have hneg (y : ℝ) : Tendsto (curvature (fun u => -F u) y) (𝓝[>] 0) (𝓝 (-s)) := by
    refine (h y).neg.congr' (Eventually.of_forall fun t => ?_)
    change -curvature F y t = curvature (fun u => -F u) y t
    unfold curvature
    ring
  have h₁ := curvature_barrier hF he h (abs_nonneg x)
  have h₂ : -F 0 ≤ -F |x| + (-s) / 2 * |x| ^ 2 :=
    curvature_barrier (F := fun u => -F u) hF.neg
      (fun u => congrArg Neg.neg (he u)) hneg (abs_nonneg x)
  have hx : F |x| = F x := by
    rcases le_total 0 x with h' | h'
    · rw [abs_of_nonneg h']
    · rw [abs_of_nonpos h', he]
  simp only [hx, sq_abs] at h₁ h₂
  linarith

private lemma integral_cos_zero {r : ℝ} (hr : r ≠ 0) (hs : Real.sin (r * π) = 0) :
    (∫ x in (0 : ℝ)..π, Real.cos (r * x)) = 0 := by
  rw [intervalIntegral.integral_comp_mul_left Real.cos hr, integral_cos, hs,
    mul_zero, Real.sin_zero, sub_zero, smul_zero]

private lemma sin_frequency (n : ℕ) : Real.sin (((n : ℝ) + 1) * π) = 0 := by
  simpa only [Nat.cast_add, Nat.cast_one] using Real.sin_nat_mul_pi (n + 1)

private lemma integral_cos_pair (n m : ℕ) :
    (∫ x in (0 : ℝ)..π, Real.cos (((n : ℝ) + 1) * x) * Real.cos (((m : ℝ) + 1) * x)) =
      if n = m then π / 2 else 0 := by
  let r := (n : ℝ) + 1
  let q := (m : ℝ) + 1
  have hmul (x : ℝ) : Real.cos (r * x) * Real.cos (q * x) =
      (Real.cos ((r - q) * x) + Real.cos ((r + q) * x)) / 2 := by
    rw [sub_mul r q x, add_mul r q x, ← Real.two_mul_cos_mul_cos]
    ring
  have hs : Real.sin (r * π) = 0 := sin_frequency n
  have ht : Real.sin (q * π) = 0 := sin_frequency m
  have hsum : Real.sin ((r + q) * π) = 0 := by rw [add_mul, Real.sin_add, hs, ht]; ring
  have hdif : Real.sin ((r - q) * π) = 0 := by rw [sub_mul, Real.sin_sub, hs, ht]; ring
  have hi (u : ℝ) : IntervalIntegrable (fun x => Real.cos (u * x))
      MeasureTheory.volume 0 π := Continuous.intervalIntegrable (by fun_prop) _ _
  change (∫ x in (0 : ℝ)..π, Real.cos (r * x) * Real.cos (q * x)) = _
  simp_rw [hmul]
  rw [intervalIntegral.integral_div, intervalIntegral.integral_add (hi (r - q)) (hi (r + q)),
    integral_cos_zero (show r + q ≠ 0 by unfold r q; positivity) hsum, add_zero]
  by_cases h : n = m
  · have he : r = q := by unfold r q; rw [h]
    rw [if_pos h, he, sub_self]
    simp [smul_eq_mul]
  · have he : r - q ≠ 0 := by
      apply sub_ne_zero.mpr
      intro he
      have he' : (n : ℝ) = (m : ℝ) := add_right_cancel he
      exact h (Nat.cast_injective he')
    rw [if_neg h, integral_cos_zero he hdif, zero_div]

private lemma norm_mul_cos_le (r x : ℝ) : ‖r * Real.cos x‖ ≤ ‖r‖ := by
  rw [norm_mul, Real.norm_eq_abs (Real.cos x)]
  exact mul_le_of_le_one_right (norm_nonneg _) (Real.abs_cos_le_one x)

private lemma integrated_majorant {a : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 0)) :
    ∃ u : ℕ → ℝ, Summable u ∧ ∀ n x, ‖cosineTerm a n x‖ ≤ u n := by
  obtain ⟨M, hM⟩ := ha.abs.bddAbove_range
  have hs : Summable (fun n : ℕ => 1 / ((n : ℝ) + 1) ^ 2) := by
    simpa only [Nat.cast_add, Nat.cast_one] using
      (summable_nat_add_iff 1).mpr
        (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < (2 : ℕ)))
  refine ⟨_, hs.mul_left M, fun n x => ?_⟩
  unfold cosineTerm
  refine (norm_mul_cos_le _ _).trans ?_
  rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (sq_nonneg ((n : ℝ) + 1)), ← mul_div_assoc, mul_one]
  exact div_le_div_of_nonneg_right (hM (Set.mem_range_self n)) (sq_nonneg _)

private lemma integrated_coefficients {a u : ℕ → ℝ} {C : ℝ} (hu : Summable u)
    (hbound : ∀ n x, ‖cosineTerm a n x‖ ≤ u n)
    (h : ∀ x, HasSum (fun n => cosineTerm a n x) C) (m : ℕ) : a m = 0 := by
  let q := (m : ℝ) + 1
  let f (n : ℕ) (x : ℝ) := cosineTerm a n x * Real.cos (q * x)
  have hsum : HasSum (fun n => ∫ x in (0 : ℝ)..π, f n x)
      (∫ x in (0 : ℝ)..π, C * Real.cos (q * x)) := by
    refine intervalIntegral.hasSum_integral_of_dominated_convergence
      (F := f) (f := fun x => C * Real.cos (q * x)) (fun n _ => u n)
      (fun n => ?_) (fun n => ?_) ?_ intervalIntegrable_const ?_
    · exact (show Continuous (f n) by unfold f cosineTerm; fun_prop).aestronglyMeasurable
    · exact Eventually.of_forall fun x _ =>
        (norm_mul_cos_le (cosineTerm a n x) (q * x)).trans (hbound n x)
    · exact Eventually.of_forall fun _ _ => hu
    · exact Eventually.of_forall fun x _ => (h x).mul_right _
  rw [intervalIntegral.integral_const_mul,
    integral_cos_zero (show q ≠ 0 by unfold q; positivity) (sin_frequency m), mul_zero] at hsum
  have hi (n : ℕ) : (∫ x in (0 : ℝ)..π, f n x) =
      a n / ((n : ℝ) + 1) ^ 2 * (if n = m then π / 2 else 0) := by
    unfold f cosineTerm q
    simp_rw [mul_assoc (a n / ((n : ℝ) + 1) ^ 2)]
    rw [intervalIntegral.integral_const_mul, integral_cos_pair]
  have hzero : (∫ x in (0 : ℝ)..π, f m x) = 0 := by
    symm
    exact hsum.unique (hasSum_single m fun n hn => by rw [hi, if_neg hn, mul_zero])
  rw [hi, if_pos rfl] at hzero
  by_contra hm
  exact (mul_ne_zero (div_ne_zero hm (by positivity)) Real.pi_div_two_pos.ne') hzero

/-- A positive-frequency cosine series with the same ordered sum everywhere
has zero sum and zero coefficients. No uniform convergence is required. -/
theorem cosine_uniqueness {a : ℕ → ℝ} {s : ℝ}
    (h : ∀ x : ℝ, Chapter03.OrderedSum
      (fun n => a n * Real.cos (((n : ℝ) + 1) * x)) s) :
    s = 0 ∧ ∀ n, a n = 0 := by
  have ha : Tendsto a atTop (𝓝 0) := by
    simpa only [mul_zero, Real.cos_zero, mul_one] using Chapter03.p149_l27 (h 0)
  obtain ⟨u, hu, hbound⟩ := integrated_majorant ha
  let F (x : ℝ) := ∑' n, cosineTerm a n x
  have hF : Continuous F :=
    continuous_tsum (f := cosineTerm a) (fun _ => by unfold cosineTerm; fun_prop) hu hbound
  have hs (x : ℝ) : HasSum (fun n => cosineTerm a n x) (F x) :=
    (hu.of_norm_bounded (f := fun n => cosineTerm a n x) (fun n => hbound n x)).hasSum
  have he (x : ℝ) : F (-x) = F x := by
    unfold F
    exact tsum_congr fun n => by simp only [cosineTerm, mul_neg, Real.cos_neg]
  have hperiod : F (2 * π) = F 0 := by
    unfold F
    refine tsum_congr fun n => ?_
    have hc : Real.cos (((n : ℝ) + 1) * (2 * π)) = 1 := by
      simpa only [Nat.cast_add, Nat.cast_one] using Real.cos_nat_mul_two_pi (n + 1)
    simp only [cosineTerm, hc, mul_zero, Real.cos_zero]
  have hq := curvature_identity hF he (fun x => curvature_limit hs x (h x))
  have hs0 : s = 0 := by
    have hh := hq (2 * π)
    rw [hperiod, add_eq_left] at hh
    by_contra hne
    exact (mul_ne_zero (div_ne_zero hne two_ne_zero) (by positivity)) hh
  refine ⟨hs0, integrated_coefficients (C := F 0) hu hbound fun x => ?_⟩
  have hc : F x = F 0 := by simpa only [hs0, zero_div, zero_mul, add_zero] using hq x
  rw [← hc]
  exact hs x

abbrev CosineUniqueness := @cosine_uniqueness

end

end Bruckner.ElementaryRealAnalysis.Chapter04
