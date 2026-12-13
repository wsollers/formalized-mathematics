import Bruckner.ElementaryRealAnalysis.Chapter09.PointwiseExamples
import Bruckner.ElementaryRealAnalysis.Chapter09.UniformCauchy
import Bruckner.ElementaryRealAnalysis.Chapter13.Complete
import Bruckner.ElementaryRealAnalysis.Chapter13.FunctionMetrics
import Bruckner.ElementaryRealAnalysis.Chapter13.SetsExercisesSequences
import Mathlib.Order.Interval.Set.IsoIoo
import Mathlib.Topology.UniformSpace.UniformApproximation

/-! §13.8.1. The index set of `lp` can itself be a real interval.
The comparison with §13.3's bounded functions uses the actual sup distance,
not the product topology on all maps. -/

noncomputable section
namespace Bruckner.ElementaryRealAnalysis.Chapter13

open Filter Set
open scoped Topology ENNReal

abbrev intervalSup13 (a b : ℝ) := lp (fun _ : Icc a b => ℝ) ∞

variable {a b : ℝ}

def boundedSupEquiv13 (a b : ℝ) : ↥(BoundedRealMaps (Icc a b)) ≃ intervalSup13 a b where
  toFun f := ⟨f.val, memℓp_infty (by
    obtain ⟨M, hM⟩ := f.property
    refine ⟨M, ?_⟩
    rintro _ ⟨t, rfl⟩
    exact (Real.norm_eq_abs _).trans_le (hM t))⟩
  invFun g := ⟨g, ‖g‖, fun t => (Real.norm_eq_abs _).symm.trans_le
    (lp.norm_apply_le_norm ENNReal.top_ne_zero g t)⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem p874_l11 (f g : ↥(BoundedRealMaps (Icc a b))) :
    dist (boundedSupEquiv13 a b f) (boundedSupEquiv13 a b g) = BoundedSupDistance f g := by
  rw [dist_eq_norm, lp.norm_eq_ciSup]
  simp only [lp.coeFn_sub, Pi.sub_apply, Real.norm_eq_abs] <;> rfl

abbrev BoundedMapsSupDistanceAgreesWithInfinityNorm := @p874_l11

private theorem evalBound13 (f g : intervalSup13 a b) (t : Icc a b) :
    dist (f t) (g t) ≤ dist f g := by
  rw [dist_eq_norm, dist_eq_norm]
  exact lp.norm_apply_le_norm ENNReal.top_ne_zero (f - g) t

private theorem supBound13 {f g : intervalSup13 a b} {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ t, dist (f t) (g t) ≤ r) : dist f g ≤ r := by
  rw [dist_eq_norm]
  apply lp.norm_le_of_forall_le hr
  intro t
  exact (dist_eq_norm (f t) (g t)).symm.trans_le (h t)

theorem p872_l10 :
    (∀ u : ℕ → ℝ, CauchySeq u → ∃ x, Tendsto u atTop (𝓝 x)) ∧
      ∀ (F : ℕ → ℝ → ℝ) (D : Set ℝ), Chapter09.UniformlyCauchyOn F D →
        ∃ f, Chapter09.UniformLimitOn F f D :=
  ⟨fun _ h => cauchySeq_tendsto_of_complete h, fun F D => (Chapter09.theorem_9_12 F D).mpr⟩

abbrev RealAndUniformCauchyCriteriaRecalled := p872_l10

theorem example_13_59 (F : ℕ → intervalSup13 a b) :
    (CauchySeq F ↔ UniformCauchySeqOn (fun n t => F n t) atTop univ) ∧
      (CauchySeq F → ∃ f, Tendsto F atTop (𝓝 f)) := by
  refine ⟨?_, fun h => cauchySeq_tendsto_of_complete h⟩
  rw [Metric.cauchySeq_iff, Metric.uniformCauchySeqOn_iff]
  constructor
  · intro h ε hε
    obtain ⟨N, hN⟩ := h ε hε
    exact ⟨N, fun m hm n hn t _ => (evalBound13 (F m) (F n) t).trans_lt (hN m hm n hn)⟩
  · intro h ε hε
    obtain ⟨N, hN⟩ := h _ (half_pos hε)
    exact ⟨N, fun m hm n hn => (supBound13 (half_pos hε).le
      (fun t => (hN m hm n hn t (mem_univ _)).le)).trans_lt (half_lt_self hε)⟩

abbrev SupCauchyIffUniformlyCauchyAndConvergence := @example_13_59

theorem p874_l15 (F : ℕ → intervalSup13 a b) (f : intervalSup13 a b) :
    Tendsto F atTop (𝓝 f) ↔ TendstoUniformly (fun n t => F n t) f atTop := by
  rw [Metric.tendsto_nhds, Metric.tendstoUniformly_iff]
  constructor
  · intro h ε hε
    filter_upwards [h ε hε] with n hn t
    exact (evalBound13 f (F n) t).trans_lt ((dist_comm _ _).trans_lt hn)
  · intro h ε hε
    filter_upwards [h _ (half_pos hε)] with n hn
    rw [dist_comm]
    exact (supBound13 (half_pos hε).le (fun t => (hn t).le)).trans_lt (half_lt_self hε)

abbrev SupConvergenceIffUniformConvergence := @p874_l15

theorem p874_l17 {F : ℕ → intervalSup13 a b} (h : CauchySeq F) (t : Icc a b) :
    (∀ m n, |F m t - F n t| ≤ dist (F m) (F n)) ∧ CauchySeq (fun n => F n t) ∧
      ∃ r, Tendsto (fun n => F n t) atTop (𝓝 r) := by
  have hc := ((example_13_59 F).1.mp h).cauchySeq (mem_univ t)
  exact ⟨fun m n => (Real.dist_eq _ _).symm.trans_le (evalBound13 (F m) (F n) t), hc,
    cauchySeq_tendsto_of_complete hc⟩

abbrev SupCauchyGivesPointwiseCandidate := @p874_l17

theorem p874_l29 :
    ∃ (F : ℕ → intervalSup13 0 1) (f : Icc (0 : ℝ) 1 → ℝ),
      (∀ t, Tendsto (fun n => F n t) atTop (𝓝 (f t))) ∧ ¬ Memℓp f ∞ := by
  let f (t : Icc (0 : ℝ) 1) := t.val⁻¹
  let F (n : ℕ) : intervalSup13 0 1 :=
    ⟨fun t => min (f t) (n : ℝ), memℓp_infty (by
      refine ⟨n, ?_⟩
      rintro _ ⟨t, rfl⟩
      dsimp only
      rw [Real.norm_eq_abs, abs_of_nonneg (le_min (inv_nonneg.mpr t.property.1)
        (Nat.cast_nonneg _))]
      exact min_le_right _ _)⟩
  refine ⟨F, f, fun t => tendsto_const_nhds.congr' ?_, ?_⟩
  · filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (f t))] with n hn
    exact (min_eq_left hn).symm
  · intro h
    obtain ⟨M, hM⟩ := h.bddAbove
    let r := |M| + 1
    have hr : 1 ≤ r := le_add_of_nonneg_left (abs_nonneg M)
    have hp : 0 < r := zero_lt_one.trans_le hr
    let t : Icc (0 : ℝ) 1 := ⟨r⁻¹, inv_nonneg.mpr hp.le, inv_le_one_of_one_le₀ hr⟩
    have hb : ‖f t‖ ≤ M := hM (mem_range_self t)
    change ‖(r⁻¹)⁻¹‖ ≤ M at hb
    rw [inv_inv, Real.norm_eq_abs, abs_of_pos hp] at hb
    unfold r at hb
    linarith [le_abs_self M]

abbrev PointwiseLimitOfBoundedMapsCanBeUnbounded := p874_l29

private theorem candidateBound13 {F : ℕ → intervalSup13 a b} {f : Icc a b → ℝ}
    (hf : ∀ t, Tendsto (fun n => F n t) atTop (𝓝 (f t))) {N : ℕ} {δ : ℝ}
    (hN : ∀ n ≥ N, dist (F n) (F N) < δ) (t : Icc a b) :
    dist (f t) (F N t) ≤ δ := by
  apply le_of_tendsto ((hf t).dist tendsto_const_nhds)
  filter_upwards [eventually_ge_atTop N] with n hn
  exact (evalBound13 (F n) (F N) t).trans (hN n hn).le

theorem p874_l32 {F : ℕ → intervalSup13 a b} (h : CauchySeq F) {f : Icc a b → ℝ}
    (hf : ∀ t, Tendsto (fun n => F n t) atTop (𝓝 (f t))) :
    ∃ N, (∀ t, |F N t - f t| ≤ 1) ∧ (∀ t, ‖f t‖ ≤ ‖F N‖ + 1) ∧ Memℓp f ∞ := by
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff'.mp h 1 zero_lt_one
  have hb (t : Icc a b) : ‖f t‖ ≤ ‖F N‖ + 1 := by
    have hd := candidateBound13 hf hN t
    rw [dist_eq_norm] at hd
    calc
      ‖f t‖ = ‖f t - F N t + F N t‖ := by rw [sub_add_cancel]
      _ ≤ ‖f t - F N t‖ + ‖F N t‖ := norm_add_le _ _
      _ ≤ 1 + ‖F N‖ := add_le_add hd (lp.norm_apply_le_norm ENNReal.top_ne_zero (F N) t)
      _ = ‖F N‖ + 1 := add_comm _ _
  refine ⟨N, fun t => ?_, hb, memℓp_infty ⟨_, forall_mem_range.mpr hb⟩⟩
  rw [← Real.dist_eq, dist_comm]
  exact candidateBound13 hf hN t

abbrev CandidateBoundedByOneTailMemberPlusOne := @p874_l32

theorem p875_l08 :
    Chapter09.PointwiseLimitOn (fun n x => x ^ (n + 1)) Chapter09.PowerEndpointLimit (Icc 0 1) ∧
      ¬ Chapter09.UniformLimitOn (fun n x => x ^ (n + 1)) Chapter09.PowerEndpointLimit (Icc 0 1) :=
  ⟨Chapter09.example_9_4.2.1, Chapter09.p565_l31.2⟩

abbrev PointwiseAloneDoesNotEnsureUniformity := p875_l08

theorem p875_l09 {F : ℕ → intervalSup13 a b} {g : intervalSup13 a b} {f : Icc a b → ℝ}
    (hf : ∀ t, Tendsto (fun n => F n t) atTop (𝓝 (f t))) (hg : Tendsto F atTop (𝓝 g)) :
    ∀ t, g t = f t :=
  fun t => tendsto_nhds_unique (((p874_l15 F g).mp hg).tendsto_at t) (hf t)

abbrev SupLimitMustEqualPointwiseCandidate := @p875_l09

theorem p875_l12 {F : ℕ → intervalSup13 a b} (h : CauchySeq F) {f : Icc a b → ℝ}
    (hf : ∀ t, Tendsto (fun n => F n t) atTop (𝓝 (f t))) (ε : ℝ) (hε : 0 < ε) :
    ∃ N, ∀ n ≥ N, ∀ t, |F N t - F n t| < ε / 2 ∧ |F N t - f t| ≤ ε / 2 ∧
      |F n t - f t| < ε := by
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff'.mp h _ (half_pos hε)
  refine ⟨N, fun n hn t => ?_⟩
  have h₁ := (evalBound13 (F n) (F N) t).trans_lt (hN n hn)
  have h₂ := candidateBound13 hf hN t
  rw [← Real.dist_eq, ← Real.dist_eq, ← Real.dist_eq, dist_comm (F N t) (F n t),
    dist_comm (F N t) (f t)]
  exact ⟨h₁, h₂, (dist_triangle_right _ _ (F N t)).trans_lt
    ((add_lt_add_of_lt_of_le h₁ h₂).trans_eq (add_halves ε))⟩

abbrev TwoHalfErrorsGiveUniformLimit := @p875_l12

theorem example_13_63 (a b : ℝ) : CompleteSpace (intervalSup13 a b) := by
  apply Metric.complete_of_cauchySeq_tendsto
  intro F h
  choose f hf using fun t => (p874_l17 h t).2.2
  obtain ⟨_, _, _, hb⟩ := p874_l32 h hf
  let g : intervalSup13 a b := ⟨f, hb⟩
  refine ⟨g, (p874_l15 F g).mpr (Metric.tendstoUniformly_iff.mpr ?_)⟩
  intro ε hε
  obtain ⟨N, hN⟩ := p875_l12 h hf ε hε
  filter_upwards [eventually_ge_atTop N] with n hn t
  rw [dist_comm, Real.dist_eq]
  exact (hN n hn t).2.2

abbrev DirectCompletenessOfBoundedFunctions := example_13_63

theorem p873_l06 (a b : ℝ) : CompleteSpace ℝ ∧ CompleteSpace (intervalSup13 a b) :=
  ⟨inferInstance, example_13_63 a b⟩

abbrev RealsAndBoundedIntervalMapsAreComplete := p873_l06

private theorem uniformLimitFromSup13 {F : ℕ → intervalSup13 a b}
    (h : UniformCauchySeqOn (fun n t => F n t) atTop univ) :
    ∃ f : intervalSup13 a b, TendstoUniformly (fun n t => F n t) f atTop := by
  obtain ⟨f, hf⟩ := (definition_13_60_iff _).mp (example_13_63 a b) F ((example_13_59 F).1.mpr h)
  exact ⟨f, (p874_l15 F f).mp hf⟩

/-- Theorem 9.12 allows an arbitrary real domain and possibly unbounded
terms. Reindex into a compact interval, and subtract one fixed tail term
before using the completeness of the space of bounded functions. -/
theorem p874_l08 (F : ℕ → ℝ → ℝ) (D : Set ℝ) :
    (∃ f, Chapter09.UniformLimitOn F f D) ↔ Chapter09.UniformlyCauchyOn F D := by
  classical
  constructor
  · rintro ⟨f, hf⟩
    exact TendstoUniformlyOn.uniformCauchySeqOn hf
  intro h
  let e := orderIsoIooNegOneOne ℝ
  let u (x : ℝ) : Icc (-1 : ℝ) 1 := ⟨e x, Ioo_subset_Icc_self (e x).property⟩
  have hi : Function.Injective u := fun _ _ he =>
    e.injective (Subtype.ext (congrArg (fun t : Icc (-1 : ℝ) 1 => t.val) he))
  let v := Function.invFun u
  have hv : ∀ x, v (u x) = x := Function.leftInverse_invFun hi
  have hc := Metric.uniformCauchySeqOn_iff.mp h
  obtain ⟨N, hN⟩ := hc 1 zero_lt_one
  let G (n : ℕ) (t : Icc (-1 : ℝ) 1) :=
    if v t ∈ D then F (n + N) (v t) - F N (v t) else 0
  have hb (n : ℕ) : Memℓp (G n) ∞ := by
    refine memℓp_infty ⟨1, ?_⟩
    rintro _ ⟨t, rfl⟩
    by_cases ht : v t ∈ D
    · unfold G
      dsimp only
      rw [if_pos ht, ← dist_eq_norm]
      exact (hN _ (Nat.le_add_left N n) N le_rfl _ ht).le
    · simp [G, ht]
  let A (n : ℕ) : intervalSup13 (-1) 1 := ⟨G n, hb n⟩
  have ha : UniformCauchySeqOn (fun n t => A n t) atTop univ := by
    apply Metric.uniformCauchySeqOn_iff.mpr
    intro ε hε
    obtain ⟨K, hK⟩ := hc ε hε
    refine ⟨K, fun m hm n hn t _ => ?_⟩
    change dist (G m t) (G n t) < ε
    by_cases ht : v t ∈ D
    · simp only [G, if_pos ht, Real.dist_eq, sub_sub_sub_cancel_right]
      exact (Real.dist_eq _ _).symm.trans_lt
        (hK _ (hm.trans (Nat.le_add_right m N)) _ (hn.trans (Nat.le_add_right n N)) _ ht)
    · simpa [G, ht] using hε
  obtain ⟨g, hg⟩ := uniformLimitFromSup13 (F := A) ha
  refine ⟨fun x => g (u x) + F N x, Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_⟩
  obtain ⟨K, hK⟩ := eventually_atTop.mp (Metric.tendstoUniformly_iff.mp hg ε hε)
  filter_upwards [eventually_ge_atTop (K + N)] with n hn x hx
  have h' := hK (n - N) (by omega) (u x)
  change dist (g (u x)) (G (n - N) (u x)) < ε at h'
  unfold G at h'
  rw [hv, if_pos hx, Nat.sub_add_cancel (by omega : N ≤ n), Real.dist_eq] at h'
  rw [Real.dist_eq, show g (u x) + F N x - F n x = g (u x) - (F n x - F N x) by ring]
  exact h'

abbrev RecoverUniformCauchyCriterionFromCompleteness := @p874_l08

def continuousSup13 (f : ContinuousIntervalMaps a b) : intervalSup13 a b :=
  boundedSupEquiv13 a b (IncludeContinuousInBounded f)

theorem p875_l30 (hab : a ≤ b) :
    Isometry (continuousSup13 (a := a) (b := b)) ∧
      IsClosed (range (continuousSup13 (a := a) (b := b))) := by
  refine ⟨Isometry.of_dist_eq (fun f g => (p874_l11 _ _).trans ((p829_l10 hab).2 f g)),
    isSeqClosed_iff_isClosed.mp ?_⟩
  intro F f hF hf
  have hc (n : ℕ) : Continuous (fun t => F n t) := by
    obtain ⟨g, hg⟩ := hF n
    rw [← hg]
    exact g.continuous
  have hcf : Continuous (fun t => f t) :=
    ((p874_l15 F f).mp hf).continuous (Eventually.of_forall hc).frequently
  exact ⟨⟨f, hcf⟩, rfl⟩

abbrev ContinuousIntervalMapsAsClosedSupSubspace := @p875_l30

theorem exercise_13_8_10_a (hab : a ≤ b) : CompleteSpace C(Icc a b, ℝ) :=
  (p875_l30 hab).1.isometryEquivOnRange.completeSpace_iff.mpr
    ((theorem_13_64 _).mpr (p875_l30 hab).2)

abbrev ContinuousIntervalMapsAreComplete := @exercise_13_8_10_a

theorem exercise_13_8_15 :
    CompleteSpace (lp (fun _ : ℕ => ℝ) ∞) ∧
    CompleteSpace {x : SupSequences // ∃ c : ℝ, Tendsto (fun i => x i) atTop (𝓝 c)} ∧
    CompleteSpace NullSequences ∧
      (∀ x : NullSequences, ∃ c : ℝ, Tendsto (fun i => x.val i) atTop (𝓝 c)) :=
  ⟨inferInstance, (theorem_13_64 _).mpr exercise_13_5_14_c,
    (theorem_13_64 _).mpr exercise_13_5_14_d, fun x => ⟨0, x.property⟩⟩

abbrev BoundedConvergentAndNullSequencesAreComplete := exercise_13_8_15

end Bruckner.ElementaryRealAnalysis.Chapter13
