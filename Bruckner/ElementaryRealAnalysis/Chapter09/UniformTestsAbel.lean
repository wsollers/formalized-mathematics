import Bruckner.ElementaryRealAnalysis.Chapter09.UniformCauchy
import Bruckner.ElementaryRealAnalysis.Chapter03.AdvancedTestsSigned
import Mathlib.Algebra.BigOperators.Module

/-! §9.3.3. Prefixes of length `m` end just before the term indexed by `m`.
The direction of monotonicity may vary with the point. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter09

open Filter Set
open scoped Topology

abbrev p578_l05 := @Chapter03.theorem_3_46

abbrev ScalarAbelTestRecalled := @p578_l05

theorem p578_l09 {a b : ℕ → ℝ} {M : ℝ} (ha : ∀ n, |∑ k ∈ Finset.range n, a k| ≤ M)
    (hb : Monotone b ∨ Antitone b) (h0 : Tendsto b atTop (𝓝 0)) :
    ∃ s, Chapter03.OrderedSum (fun k => a k * b k) s := by
  rcases hb with hb | hb
  · have hn : Antitone (fun k => -b k) := fun _ _ h => neg_le_neg (hb h)
    have ht : Tendsto (fun k => -b k) atTop (𝓝 0) := by simpa using h0.neg
    obtain ⟨s, hs⟩ := Chapter03.theorem_3_44 hn ht ha
    exact ⟨-s, by simpa using Chapter03.theorem_3_9 hs (-1)⟩
  · exact Chapter03.theorem_3_44 hb h0 ha

abbrev ScalarDirichletTestInEitherDirection := @p578_l09

theorem p579_l11_counterexample :
    let a := fun _ : ℕ => (1 : ℝ)
    let b := fun k : ℕ => 1 / ((k : ℝ) + 1)
    let s := fun k => ∑ i ∈ Finset.range k, a i
    (∑ k ∈ Finset.Icc 1 1, b k * a k) ≠
      b 1 * s 2 - ∑ k ∈ Finset.Ico 1 1, (b (k + 1) - b k) * s (k + 1) := by
  norm_num

abbrev NoninitialAbelBlockNeedsLowerEndpoint := p579_l11_counterexample

theorem p579_l11_corrected (a b : ℕ → ℝ) {m n : ℕ} (hmn : m ≤ n) :
    let s := fun k => ∑ i ∈ Finset.range k, a i
    ∑ k ∈ Finset.Icc m n, b k * a k =
      b n * s (n + 1) - b m * s m -
        ∑ k ∈ Finset.Ico m n, (b (k + 1) - b k) * s (k + 1) := by
  intro s
  simpa only [Nat.succ_eq_add_one, Finset.Ico_add_one_right_eq_Icc, Nat.add_sub_cancel, smul_eq_mul, s] using
    Finset.sum_Ico_by_parts b a (Nat.lt_succ_of_le hmn)

abbrev AbelBlockWithBothBoundaryTerms := @p579_l11_corrected

theorem p579_l20 {a b : ℕ → ℝ} {M : ℝ} (ha : ∀ n, |∑ k ∈ Finset.range n, a k| ≤ M)
    (hb : Monotone b ∨ Antitone b) (h0 : Tendsto b atTop (𝓝 0)) {m n : ℕ} (hmn : m ≤ n) :
    |∑ k ∈ Finset.Icc m n, a k * b k| ≤ 2 * M * |b m| := by
  rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range,
    show n + 1 - m = n - m + 1 by omega]
  rcases hb with hb | hb
  · have hn : Antitone (fun k => -b k) := fun _ _ h => neg_le_neg (hb h)
    have ht : Tendsto (fun k => -b k) atTop (𝓝 0) := by simpa using h0.neg
    rw [← abs_neg (b m), abs_of_nonneg (hn.le_of_tendsto ht m)]
    simpa only [mul_neg, Finset.sum_neg_distrib, abs_neg] using
      Chapter03.p186_l38 hn ht ha m (n - m)
  · rw [abs_of_nonneg (hb.le_of_tendsto h0 m)]
    exact Chapter03.p186_l38 hb h0 ha m (n - m)

abbrev AbelBlockBoundByFirstMagnitude := @p579_l20

theorem p579_l36 {A B : ℕ → ℝ → ℝ} {E : Set ℝ} {M : ℝ}
    (hE : E.Nonempty) (hM : 0 < M) (ha : ∀ n, ∀ x ∈ E, |FunctionPartialSum A n x| ≤ M)
    (hb : ∀ x ∈ E, Monotone (fun k => B k x) ∨ Antitone (fun k => B k x))
    (h0 : UniformLimitOn B (fun _ => 0) E) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ m ≥ N,
      BddAbove ((fun x => |B m x|) '' E) ∧
      2 * M * sSup ((fun x => |B m x|) '' E) < ε ∧
      ∀ n ≥ m, ∀ x ∈ E, |∑ k ∈ Finset.Icc m n, A k x * B k x| ≤
        2 * M * sSup ((fun y => |B m y|) '' E) := by
  have hpos : 0 < 2 * M := by positivity
  obtain ⟨N, hN⟩ := (definition_9_9_iff _ _ _).mp h0 (ε / 2 / (2 * M)) (by positivity)
  refine ⟨N, fun m hm => ?_⟩
  have hu : ε / 2 / (2 * M) ∈ upperBounds ((fun x => |B m x|) '' E) := by
    rintro _ ⟨x, hx, rfl⟩
    simpa only [sub_zero] using (hN m hm x hx).le
  have hbd : BddAbove ((fun x => |B m x|) '' E) := ⟨_, hu⟩
  refine ⟨hbd, ?_, fun n hn x hx => ?_⟩
  · rw [mul_comm (2 * M)]
    apply lt_of_le_of_lt _ (half_lt_self hε)
    exact (le_div_iff₀ hpos).mp (csSup_le (hE.image _) (fun _ hy => hu hy))
  · have ht : Tendsto (fun k => B k x) atTop (𝓝 0) :=
      TendstoUniformlyOn.tendsto_at h0 hx
    exact (p579_l20 (a := fun k => A k x) (fun k => ha k x hx) (hb x hx) ht hn).trans
      (mul_le_mul_of_nonneg_left (le_csSup hbd ⟨x, hx, rfl⟩) hpos.le)

abbrev UniformAbelBoundWithStrictTolerance := @p579_l36

theorem theorem_9_19 {A B : ℕ → ℝ → ℝ} {E : Set ℝ} {M : ℝ}
    (ha : ∀ n, ∀ x ∈ E, |FunctionPartialSum A n x| ≤ M)
    (hb : ∀ x ∈ E, Monotone (fun k => B k x) ∨ Antitone (fun k => B k x))
    (h0 : UniformLimitOn B (fun _ => 0) E) :
    ∃ f, UniformSeriesOn (fun k x => A k x * B k x) f E := by
  apply (theorem_9_14 _ _).mpr
  intro ε hε
  rcases E.eq_empty_or_nonempty with rfl | hE
  · exact ⟨0, fun _ _ _ _ _ hx => (notMem_empty _ hx).elim⟩
  have ha' : ∀ n, ∀ x ∈ E, |FunctionPartialSum A n x| ≤ |M| + 1 :=
    fun n x hx => (ha n x hx).trans ((le_abs_self M).trans (le_add_of_nonneg_right zero_le_one))
  obtain ⟨N, hN⟩ := p579_l36 hE (by positivity : 0 < |M| + 1) ha' hb h0 hε
  exact ⟨N, fun m hm n hn x hx => ((hN m hm).2.2 n hn x hx).trans_lt (hN m hm).2.1⟩

abbrev UniformAbelTestForMonotoneNullFactors := @theorem_9_19

theorem corollary_9_20 {A : ℕ → ℝ → ℝ} {b : ℕ → ℝ} {E : Set ℝ} {M : ℝ}
    (ha : ∀ n, ∀ x ∈ E, |FunctionPartialSum A n x| ≤ M)
    (hb : Monotone b ∨ Antitone b) (h0 : Tendsto b atTop (𝓝 0)) :
    ∃ f, UniformSeriesOn (fun k x => b k * A k x) f E := by
  have hu : UniformLimitOn (fun k _ => b k) (fun _ => 0) E := by
    apply (definition_9_9_iff _ _ _).mpr
    intro ε hε
    obtain ⟨N, hN⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp h0 ε hε)
    exact ⟨N, fun n hn _ _ => by simpa only [Real.dist_eq] using hN n hn⟩
  simpa only [mul_comm] using theorem_9_19 (B := fun k _ => b k) ha (fun _ _ => hb) hu

abbrev UniformAbelTestForScalarWeights := @corollary_9_20

end Bruckner.ElementaryRealAnalysis.Chapter09
