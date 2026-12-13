import Bruckner.ElementaryRealAnalysis.Chapter10.UniformPowers
import Bruckner.ElementaryRealAnalysis.Chapter03.PowerTestsEndpoints
import Bruckner.ElementaryRealAnalysis.Chapter09.UniformCauchyGeometric
import Mathlib.Topology.Order.DenselyOrdered

/-! §10.3. Sharpness of the endpoint conclusions, Exercises 1–3 and Note 251. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter10

open Set
open Chapter03 (PowerAbsolutely PowerConverges PowerConditional)
open Chapter09 (UniformSeriesOn)

variable {a : ℕ → ℝ} {r : ℝ}

theorem p625_l16 :
    Chapter09.PointwiseSeriesOn (fun k x => x ^ k) (fun x => (1 - x)⁻¹) (Ioo (-1) 1) ∧
    (¬ ∃ g, UniformSeriesOn (fun k x => x ^ k) g (Ioo (-1) 1)) ∧
    ∀ u v : ℝ, Icc u v ⊆ Ioo (-1) 1 →
      UniformSeriesOn (fun k x => x ^ k) (fun x => (1 - x)⁻¹) (Icc u v) := by
  obtain ⟨hp, hn⟩ := Chapter09.exercise_9_3_16
  refine ⟨hp, hn, ?_⟩
  intro u v h
  have hr : SeriesRadius (fun _ => 1) = ENNReal.ofReal 1 := by
    rw [ENNReal.ofReal_one]
    exact Chapter03.exercise_3_6_25_d.2.2.1
  obtain ⟨g, hg⟩ := ((theorem_10_9 (fun _ => 1) 0).2.2 1 zero_lt_one hr u v
    (by simpa only [zero_sub, zero_add] using h)).1
  have he : CenteredTerms (fun _ => 1) 0 = fun (k : ℕ) (x : ℝ) => x ^ k := by
    funext k x
    change 1 * (x - 0) ^ k = _
    rw [sub_zero, one_mul]
  rw [he] at hg
  exact TendstoUniformlyOn.congr_right hg fun x hx =>
    tendsto_nhds_unique (hg.tendsto_at hx) (hp x (h hx))

abbrev GeometricSeriesUniformOnClosedSubintervalsButNotGlobally := p625_l16

/-- The three endpoint clauses of Theorem 10.10 really allow nonabsolute convergence. -/
theorem p626_l07 (hr : 0 < r) :
    (∃ a, SeriesRadius a = ENNReal.ofReal r ∧ PowerConditional a (-r) ∧ PowerConditional a r ∧
      ∃ g, UniformSeriesOn (CenteredTerms a 0) g (Icc (-r) r)) ∧
    (∃ a, SeriesRadius a = ENNReal.ofReal r ∧ ¬ PowerConverges a (-r) ∧ PowerConditional a r ∧
      ∀ u ∈ Ioo (-r) r, ∃ g, UniformSeriesOn (CenteredTerms a 0) g (Icc u r)) ∧
    (∃ a, SeriesRadius a = ENNReal.ofReal r ∧ PowerConditional a (-r) ∧ ¬ PowerConverges a r ∧
      ∀ v ∈ Ioo (-r) r, ∃ g, UniformSeriesOn (CenteredTerms a 0) g (Icc (-r) v)) := by
  obtain ⟨_, ⟨b, hb, hbl, hbr⟩, ⟨d, hd, hdl, hdr⟩, ⟨e, he, hel, her⟩, _⟩ :=
    Chapter03.exercise_3_6_25_h r hr
  have mem {a : ℕ → ℝ} {x : ℝ} (hx : PowerConverges a x) : x ∈ ConvergenceSet a 0 := by
    change PowerConverges a (x - 0)
    rwa [sub_zero]
  have interior {a : ℕ → ℝ} {x : ℝ} (ha : SeriesRadius a = ENNReal.ofReal r)
      (hx : x ∈ Ioo (-r) r) : x ∈ ConvergenceSet a 0 :=
    Chapter03.PowerAbsolutely.converges ((p619_l23 hr ha 0).1 x
      (by simpa only [zero_sub, zero_add] using hx))
  exact ⟨⟨e, he, hel, her, p626_l36 (mem hel.1) (mem her.1)⟩,
    ⟨b, hb, hbl, hbr, fun _ hu => p626_l36 (interior hb hu) (mem hbr.1)⟩,
    ⟨d, hd, hdl, hdr, fun _ hv => p626_l36 (mem hdl.1) (interior hd hv)⟩⟩

abbrev UniformPowerSeriesWithConditionalEndpoints := @p626_l07

theorem exercise_10_3_1 (a : ℕ → ℝ) (c : ℝ) :
    (∃ g, UniformSeriesOn (CenteredTerms a c) g univ) ↔ ∃ N, ∀ k ≥ N, a k = 0 := by
  rw [Chapter09.theorem_9_14]
  constructor
  · intro h
    obtain ⟨N, hN⟩ := h 1 one_pos
    refine ⟨N + 1, fun k hk => ?_⟩
    by_contra ha
    let t := max 1 |a k|⁻¹
    have ht : 1 ≤ t := le_max_left _ _
    have hk' : k ≠ 0 := (lt_of_lt_of_le (Nat.succ_pos N) hk).ne'
    have hb : 1 ≤ |a k| * t ^ k := by
      calc
        1 = |a k| * |a k|⁻¹ := (mul_inv_cancel₀ (abs_pos.mpr ha).ne').symm
        _ ≤ |a k| * t ^ k := mul_le_mul_of_nonneg_left
          ((le_max_right _ _).trans (le_self_pow₀ ht hk')) (abs_nonneg _)
    have hs := hN k ((Nat.le_succ N).trans hk) k le_rfl (t + c) (mem_univ _)
    rw [Finset.Icc_self, Finset.sum_singleton] at hs
    change |a k * (t + c - c) ^ k| < 1 at hs
    rw [add_sub_cancel_right, abs_mul, abs_pow, abs_of_nonneg (zero_le_one.trans ht)] at hs
    exact hb.not_gt hs
  · rintro ⟨N, hN⟩ ε hε
    refine ⟨N, fun m hm n _ x _ => ?_⟩
    rw [Finset.sum_eq_zero, abs_zero]
    · exact hε
    · intro k hk
      change a k * (x - c) ^ k = 0
      rw [hN k (hm.trans (Finset.mem_Icc.mp hk).1), zero_mul]

abbrev UniformOnTheWholeLineIffEventuallyZeroCoefficients := exercise_10_3_1

theorem exercise_10_3_2 {x₀ : ℝ} (hx : 0 < x₀) (h : PowerAbsolutely a x₀) :
    ∃ g, UniformSeriesOn (CenteredTerms a 0) g (Icc (-x₀) x₀) := by
  simpa only [zero_sub, zero_add] using (p625_l22 hx.le (Or.inl h) 0).1

abbrev AbsoluteAtAPositivePointGivesSymmetricUniformConvergence := @exercise_10_3_2

/-- Transfer each Cauchy bound before passing to any limit function. The
loss of strictness on taking the closure is absorbed by halving ε. -/
theorem note_251 (hr : 0 < r) {N : ℕ} {ε : ℝ}
    (h : ∀ m ≥ N, ∀ n ≥ m, ∀ x ∈ Ioo (-r) r,
      |∑ k ∈ Finset.Icc m n, CenteredTerms a 0 k x| < ε) :
    ∀ m ≥ N, ∀ n ≥ m, ∀ x ∈ Icc (-r) r,
      |∑ k ∈ Finset.Icc m n, CenteredTerms a 0 k x| ≤ ε := by
  intro m hm n hn x hx
  have hc := continuous_finsetSum (f := CenteredTerms a 0) (Finset.Icc m n)
    fun k _ => p628_l18 a 0 k
  have hx' : x ∈ closure (Ioo (-r) r) := by
    rwa [closure_Ioo (by linarith : -r ≠ r)]
  exact le_on_closure (s := Ioo (-r) r)
    (f := fun y => |∑ k ∈ Finset.Icc m n, CenteredTerms a 0 k y|) (g := fun _ => ε)
    (fun y hy => (h m hm n hn y hy).le) hc.abs.continuousOn continuousOn_const hx'

abbrev UniformCauchyBlockBoundsExtendToBothEndpoints := @note_251

theorem exercise_10_3_3 (h : ∃ g, UniformSeriesOn (CenteredTerms a 0) g (Ioo (-r) r)) :
    ∃ g, UniformSeriesOn (CenteredTerms a 0) g (Icc (-r) r) := by
  rcases lt_trichotomy r 0 with hr | hr | hr
  · rw [Icc_eq_empty_of_lt (by linarith : r < -r)]
    exact ⟨fun _ => 0, tendstoUniformlyOn_empty⟩
  · subst r
    simpa only [neg_zero, Icc_self, uIcc_self] using uniformSegment (p616_l28 a 0).2
  · refine (Chapter09.theorem_9_14 ..).mpr fun ε hε => ?_
    obtain ⟨N, hN⟩ := (Chapter09.theorem_9_14 ..).mp h _ (half_pos hε)
    exact ⟨N, fun m hm n hn x hx => (note_251 hr hN m hm n hn x hx).trans_lt (half_lt_self hε)⟩

abbrev OpenSymmetricUniformConvergenceExtendsToClosedInterval := @exercise_10_3_3

/-- The displayed list repeats `[-R,R)`. Include its reflection as well. -/
theorem exercise_10_3_3_deduction (hr : 0 < r)
    (h : ConvergenceSet a 0 = Ioo (-r) r ∨ ConvergenceSet a 0 = Ico (-r) r ∨
      ConvergenceSet a 0 = Ioc (-r) r) :
    ¬ ∃ g, UniformSeriesOn (CenteredTerms a 0) g (ConvergenceSet a 0) := by
  rintro ⟨g, hg⟩
  have hi : Ioo (-r) r ⊆ ConvergenceSet a 0 := by
    rcases h with h | h | h
    · exact h.ge
    · rw [h]; exact Ioo_subset_Ico_self
    · rw [h]; exact Ioo_subset_Ioc_self
  obtain ⟨f, hf⟩ := exercise_10_3_3 (a := a) (r := r) ⟨g, hg.mono hi⟩
  have hall : Icc (-r) r ⊆ ConvergenceSet a 0 := fun x hx => ⟨f x, hf.tendsto_at hx⟩
  have hl := hall (left_mem_Icc.mpr (by linarith : -r ≤ r))
  have hu := hall (right_mem_Icc.mpr (by linarith : -r ≤ r))
  rcases h with h | h | h
  · rw [h] at hl
    exact lt_irrefl _ hl.1
  · rw [h] at hu
    exact lt_irrefl _ hu.2
  · rw [h] at hl
    exact lt_irrefl _ hl.1

abbrev MissingEitherEndpointPreventsUniformConvergenceOnTheFullDomain :=
  @exercise_10_3_3_deduction

theorem p625_l15 (hr : 0 < r) (h : ConvergenceSet a 0 = Ioo (-r) r) :
    ¬ ∃ g, UniformSeriesOn (CenteredTerms a 0) g (Ioo (-r) r) := by
  rw [← h]
  exact exercise_10_3_3_deduction hr (Or.inl h)

abbrev OpenConvergenceIntervalCannotCarryUniformConvergence := @p625_l15

end Bruckner.ElementaryRealAnalysis.Chapter10
