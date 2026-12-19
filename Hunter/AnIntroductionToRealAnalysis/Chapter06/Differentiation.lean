import Hunter.AnIntroductionToRealAnalysis.Chapter06.Radius
import Hunter.AnIntroductionToRealAnalysis.Chapter05.Differentiation
import Hunter.AnIntroductionToRealAnalysis.Chapter04.Taylor
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

noncomputable section
namespace Hunter.AnIntroductionToRealAnalysis.Chapter06

open Filter Topology Set Chapter04 Chapter05
open scoped Nat ENNReal NNReal

def diffCoeff (a : ℕ → ℝ) (n : ℕ) := ((n : ℝ) + 1) * a (n + 1)
def Represents (a : ℕ → ℝ) (c : ℝ) (R : ℝ≥0∞) (f : ℝ → ℝ) :=
  ∀ x, ‖x - c‖ₑ < R → Ordered (atPoint a c x) (f x)

variable {a b : ℕ → ℝ} {c x : ℝ} {R : ℝ≥0∞} {f : ℝ → ℝ}

lemma represents_value (a : ℕ → ℝ) (c : ℝ) : Represents a c (radius a) (value a c) :=
  fun _ h => ordered_of_hasSum (inside_sum h)

lemma Represents.radius_bound (h : Represents a c R f) : R ≤ radius a := by
  apply ENNReal.le_of_forall_nnreal_lt
  intro r hr
  have ht := h (c + r) (by rwa [point_dist])
  rw [← point_dist c r]
  exact (p078_l56 (a := a) (c := c) (y := c + r) ⟨_, ht⟩).2.2

theorem p084_l61_counterexample : |(0 : ℝ)| < 1 ∧ ¬ 0 < |(0 : ℝ)| / 1 := by norm_num

abbrev ZeroArgumentScale := p084_l61_counterexample

theorem p084_l61_corrected {s x : ℝ} (h : |x| < s) :
    |x| / s ∈ Ico (0 : ℝ) 1 := by
  have hp := (abs_nonneg x).trans_lt h
  exact ⟨by positivity, (div_lt_one hp).mpr h⟩

abbrev NonnegativeScale := @p084_l61_corrected

theorem p084_l76 {q : ℝ} (hq : q ∈ Ico (0 : ℝ) 1) :
    Summable (fun n : ℕ => ((n : ℝ) + 1) * q ^ n) ∧
    BddAbove (range (fun n : ℕ => ((n : ℝ) + 1) * q ^ n)) := by
  have ht : Summable (fun n : ℕ => ((n : ℝ) + 1) * q ^ n) := by
    have h : ‖q‖ < 1 := by rw [Real.norm_eq_abs, abs_of_nonneg hq.1]; exact hq.2
    simpa using summable_choose_mul_geometric_of_norm_lt_one 1 h
  exact ⟨ht, ht.tendsto_atTop_zero.bddAbove_range⟩

abbrev WeightedGeometricSummability := @p084_l76

theorem p084_l77 {q : ℝ} (hq : 0 < q) :
    Tendsto (fun n : ℕ => ((n : ℝ) + 1) * q ^ n / ((n : ℝ) * q ^ (n - 1)))
      atTop (𝓝 q) := by
  have ht : Tendsto (fun n : ℕ => (1 + 1 / (n : ℝ)) * q) atTop (𝓝 q) := by
    simpa using ((tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add 1).mul_const q
  apply ht.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have he : q ^ n = q ^ (n - 1) * q := by rw [← pow_succ, Nat.sub_add_cancel hn]
  rw [he]
  field_simp
  <;> ring

abbrev DerivativeMajorantRatio := @p084_l77

theorem p084_l62 (a : ℕ → ℝ) {s : ℝ} (hs : 0 < s) (x : ℝ) (n : ℕ) :
    |Terms (diffCoeff a) 0 n x| =
      |Terms a 0 (n + 1) s| / s * (((n : ℝ) + 1) * (|x| / s) ^ n) := by
  simp only [p077_l07, diffCoeff, abs_mul, abs_pow, abs_of_pos hs,
    abs_of_pos (show 0 < (n : ℝ) + 1 by positivity), pow_succ s, div_pow]
  field_simp
  <;> ring

abbrev DerivativeTermRescaling := @p084_l62

theorem p085_l05 (a : ℕ → ℝ) (x : ℝ) (n : ℕ) :
    |Terms a 0 (n + 1) x| ≤ |x| * |Terms (diffCoeff a) 0 n x| := by
  simp only [p077_l07, diffCoeff, abs_mul, abs_pow, pow_succ,
    abs_of_pos (show 0 < (n : ℝ) + 1 by positivity)]
  calc
    _ = |x| * (1 * |a (n + 1)| * |x| ^ n) := by ring
    _ ≤ _ := by gcongr; simp

abbrev OriginalTermComparison := p085_l05

theorem theorem_6_14 (a : ℕ → ℝ) : radius (diffCoeff a) = radius a := by
  apply le_antisymm
  · apply ENNReal.le_of_forall_nnreal_lt
    intro r hr
    have h : Summable (atPoint (diffCoeff a) 0 r) :=
      (inside_sum (by simpa using hr : ‖(r : ℝ) - 0‖ₑ < radius (diffCoeff a))).summable
    have hu : Summable (atPoint a 0 r) := by
      rw [← summable_nat_add_iff 1]
      exact Summable.of_norm_bounded (h.norm.mul_left |(r : ℝ)|) (p085_l05 a r)
    simpa using (p078_l56 (a := a) (c := 0) (y := r) ⟨_, ordered_of_hasSum hu.hasSum⟩).2.2
  · apply ENNReal.le_of_forall_nnreal_lt
    intro r hr
    obtain ⟨s, hs, hs'⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hr
    have hq := p084_l61_corrected (x := r) (s := s)
      (by rw [abs_of_nonneg r.coe_nonneg]; exact_mod_cast hs)
    have hp : 0 < (s : ℝ) := by exact_mod_cast (bot_le.trans_lt hs : (0 : ℝ≥0∞) < s)
    obtain ⟨M, _, hM⟩ := (p078_l56 ((theorem_6_2 a 0).1.1 (s : ℝ)
      (by simpa using hs'))).2.1
    have hu : Summable (atPoint (diffCoeff a) 0 r) := by
      apply Summable.of_norm_bounded ((p084_l76 hq).1.mul_left (M / s))
      intro n
      change |Terms (diffCoeff a) 0 n r| ≤ _
      rw [p084_l62 a hp]
      exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (hM _) hp.le) (by positivity)
    simpa using (p078_l56 (a := diffCoeff a) (c := 0) (y := r)
      ⟨_, ordered_of_hasSum hu.hasSum⟩).2.2

abbrev DifferentiationPreservesRadius := theorem_6_14

theorem p085_l38 (a : ℕ → ℝ) (c x : ℝ) (n : ℕ) :
    HasDerivAt (Prefix (Terms a c) (n + 1)) (Prefix (Terms (diffCoeff a) c) n x) x := by
  induction n with
  | zero =>
    simpa [Prefix, p069_l33, Terms, definition_6_1] using hasDerivAt_const x (a 0)
  | succ n ih =>
    have hd : HasDerivAt (Terms a c (n + 1)) (Terms (diffCoeff a) c n x) x := by
      have he := (((hasDerivAt_id' x).sub_const c).pow (n + 1)).const_mul (a (n + 1))
      convert he using 1
      <;> simp [Terms, definition_6_1, diffCoeff] <;> ring
    have e (b : ℕ → ℝ) (k : ℕ) : Prefix (Terms b c) (k + 1) =
        fun t => Prefix (Terms b c) k t + Terms b c k t := by
      funext t; exact Finset.sum_range_succ _ _
    rw [e a (n + 1), e (diffCoeff a) n]
    exact ih.add hd

abbrev DifferentiateOneLongerPrefix := p085_l38

theorem theorem_6_15 (h : Represents a c R f) (hx : ‖x - c‖ₑ < R) :
    HasDerivAt f (value (diffCoeff a) c x) x ∧
    Ordered (atPoint (diffCoeff a) c x) (deriv f x) := by
  obtain ⟨r, hr, hr'⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hx
  have hb : (r : ℝ≥0∞) < radius (diffCoeff a) := by
    rw [theorem_6_14]; exact hr'.trans_le h.radius_bound
  have hu := (p079_l17 (diffCoeff a) c hb).1
  let I := Ioo (c - (r : ℝ)) (c + r)
  have hi (t : ℝ) (ht : t ∈ I) : |t - c| < (r : ℝ) :=
    abs_lt.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hp : PointwiseOn (fun n => Prefix (Terms a c) (n + 1)) f I := by
    intro t ht
    exact (tendsto_add_atTop_iff_nat 1).mpr (h t ((dist_lt_iff.mpr (hi t ht)).trans hr'))
  have hg := theorem_5_18 (D := Prefix (Terms (diffCoeff a) c))
    (fun n t _ => p085_l38 a c t n) hp (hu.mono fun t ht => (hi t ht).le)
  obtain ⟨l, u⟩ := abs_lt.mp (dist_lt_iff.mp hr)
  have hd := hg x ⟨by linarith, by linarith⟩
  exact ⟨hd, by rw [hd.deriv]; exact represents_value (diffCoeff a) c x (hr.trans hb)⟩

abbrev InteriorTermwiseDerivative := @theorem_6_15

def higher (a : ℕ → ℝ) (k : ℕ) := diffCoeff^[k] a

theorem p085_l45 (h : Represents a c R f) (k : ℕ) :
    radius (higher a k) = radius a ∧ Represents (higher a k) c R (iteratedDeriv k f) := by
  induction k with
  | zero => simpa [higher] using h
  | succ k ih =>
    rw [higher, Function.iterate_succ_apply', theorem_6_14, iteratedDeriv_succ]
    exact ⟨ih.1, fun t ht => (theorem_6_15 ih.2 ht).2⟩

abbrev RepeatedSeriesDerivatives := @p085_l45

theorem p086_l08_counterexample :
    higher (fun _ => 0) 1 1 ≠ ((2 : ℕ)! : ℝ) / (1 : ℕ)! := by
  norm_num [higher, diffCoeff, Nat.factorial]

abbrev MissingDerivativeCoefficient := p086_l08_counterexample

theorem p086_l08_corrected (a : ℕ → ℝ) (k n : ℕ) :
    higher a k n = (((n + k)! : ℕ) : ℝ) / n ! * a (n + k) := by
  induction k generalizing n with
  | zero => simp [higher, Nat.factorial_ne_zero]
  | succ k ih =>
    have e : higher a (k + 1) = diffCoeff (higher a k) := Function.iterate_succ_apply' _ _ _
    rw [e, diffCoeff, ih, show n + 1 + k = n + (k + 1) by omega, Nat.factorial_succ n]
    push_cast
    field_simp

abbrev HigherDerivativeCoefficient := p086_l08_corrected

theorem theorem_6_16 (h : Represents a c R f) (hr : 0 < R) :
    (∀ n, HasOrders f n (Metric.eball c R)) ∧
    ∀ k, a k = TaylorCoefficient f k c := by
  constructor
  · intro n k _ t ht
    exact (theorem_6_15 (p085_l45 h k).2 (x := t)
      (by rwa [Metric.mem_eball, edist_eq_enorm_sub] at ht)).1.differentiableAt
  · intro k
    have he : iteratedDeriv k f c = higher a k 0 :=
      tendsto_nhds_unique ((p085_l45 h k).2 c (by simpa using hr)) (center_sum _ _)
    rw [TaylorCoefficient, p057_l41, he, p086_l08_corrected]
    simp only [zero_add, Nat.factorial_zero, Nat.cast_one, div_one]
    field_simp

abbrev SmoothSumTaylorCoefficients := @theorem_6_16

theorem p086_l34 (ha : 0 < radius a) (hb : 0 < radius b)
    (he : value a c =ᶠ[𝓝 c] value b c) : a = b := by
  funext k
  rw [(theorem_6_16 (represents_value a c) ha).2 k,
    (theorem_6_16 (represents_value b c) hb).2 k]
  unfold TaylorCoefficient p057_l41
  rw [he.iteratedDeriv_eq k]

abbrev CoefficientsFromCenterGerm := @p086_l34

theorem corollary_6_17 (ha : 0 < radius a) (hb : 0 < radius b)
    (he : ∀ᶠ x in 𝓝 (0 : ℝ), ∃ s, Ordered (atPoint a c x) s ∧ Ordered (atPoint b c x) s) :
    a = b := by
  obtain ⟨ε, hp, hε⟩ := Metric.eventually_nhds_iff.mp he
  let t := if c < 0 then ε / 2 else -(ε / 2)
  have ht : dist t 0 < ε ∧ |0 - c| < |t - c| := by
    rw [Real.dist_eq, sub_zero, zero_sub, abs_neg]
    unfold t
    split
    · rename_i h
      rw [abs_of_pos (half_pos hp), abs_of_neg h, abs_of_pos (by linarith : 0 < ε / 2 - c)]
      constructor <;> linarith
    · rename_i h
      rw [abs_neg, abs_of_pos (half_pos hp), abs_of_nonneg (le_of_not_gt h),
        abs_of_neg (by linarith : -(ε / 2) - c < 0)]
      constructor <;> linarith
  obtain ⟨_, hu, hv⟩ := hε ht.1
  have hi : ‖(0 : ℝ) - c‖ₑ < ‖t - c‖ₑ := by
    rw [Real.enorm_eq_ofReal_abs, Real.enorm_eq_ofReal_abs]
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (abs_nonneg _)).mpr ht.2
  let U := Metric.eball c (radius a) ∩ Metric.eball c (radius b)
  have hz : (0 : ℝ) ∈ U := by
    simp only [U, mem_inter_iff, Metric.mem_eball, edist_eq_enorm_sub]
    exact ⟨hi.trans_le (p078_l56 (a := a) (c := c) (y := t) ⟨_, hu⟩).2.2,
      hi.trans_le (p078_l56 (a := b) (c := c) (y := t) ⟨_, hv⟩).2.2⟩
  have ho : IsOpen U := Metric.isOpen_eball.inter Metric.isOpen_eball
  have hEq : value a c =ᶠ[𝓝 0] value b c := by
    filter_upwards [he, ho.mem_nhds hz] with x hx hx'
    obtain ⟨s, h₁, h₂⟩ := hx
    simp only [U, mem_inter_iff, Metric.mem_eball, edist_eq_enorm_sub] at hx'
    exact (tendsto_nhds_unique (represents_value a c x hx'.1) h₁).trans
      (tendsto_nhds_unique h₂ (represents_value b c x hx'.2))
  have hA : AnalyticOnNhd ℝ (value a c) U := fun x hx =>
    (scalar_ball a c ha).analyticOnNhd x hx.1
  have hB : AnalyticOnNhd ℝ (value b c) U := fun x hx =>
    (scalar_ball b c hb).analyticOnNhd x hx.2
  have hc : c ∈ U := ⟨Metric.mem_eball_self ha, Metric.mem_eball_self hb⟩
  have hu' : Convex ℝ U := (convex_eball _ _).inter (convex_eball _ _)
  apply p086_l34 ha hb
  filter_upwards [ho.mem_nhds hc] with x hx
  exact hA.eqOn_of_preconnected_of_eventuallyEq hB hu'.isPreconnected hz hEq hx

abbrev CoefficientsFromOriginGerm := @corollary_6_17

end Hunter.AnIntroductionToRealAnalysis.Chapter06
