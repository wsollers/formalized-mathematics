import Copson.MetricSpaces.Chapter06.Arzela
import Copson.MetricSpaces.Chapter06.Products

noncomputable section
open Set Metric Filter Topology
namespace Copson.MetricSpaces.Chapter06
variable {a b ε δ : ℝ} {k : ℕ} {family : Set C(Icc a b, ℝ)}

theorem p088_l07 (ordered : a < b) (positive : 0 < δ) :
    ∃ k : ℕ, 0 < k ∧ b - a < k * δ ∧ ∃ cut : ℕ → ℝ, StrictMono cut ∧
      cut 0 = a ∧ cut k = b ∧ ∀ i, cut (i + 1) - cut i = (b - a) / k := by
  obtain ⟨k, large⟩ := exists_nat_gt ((b - a) / δ)
  have length := sub_pos.mpr ordered
  have nonzero : 0 < (k : ℝ) := lt_trans (by positivity) large
  let step := (b - a) / k
  have grows : 0 < step := div_pos length nonzero
  refine ⟨k, by exact_mod_cast nonzero, (div_lt_iff₀ positive).mp large,
    fun i => a + i * step, ?_, by simp, ?_, ?_⟩
  · exact fun _ _ lt => add_lt_add_of_le_of_lt le_rfl
      (mul_lt_mul_of_pos_right (Nat.cast_lt.mpr lt) grows)
  · dsimp [step]
    field_simp
    <;> ring
  · intro i
    dsimp [step]
    push_cast
    ring
abbrev FineEqualSubdivision := @p088_l07

theorem p088_l10 (works : ∀ x y : Icc a b, dist x y < δ →
    ∀ f ∈ family, dist (f x) (f y) < ε) {left right : ℝ} (short : right - left < δ)
    {x y : Icc a b} (first : x.val ∈ Icc left right) (second : y.val ∈ Icc left right) :
    ∀ f ∈ family, |f x - f y| < ε := by
  have close : dist x y < δ := by
    rw [Subtype.dist_eq, Real.dist_eq, abs_lt]
    constructor <;> linarith [first.1, first.2, second.1, second.2]
  simpa only [Real.dist_eq] using works x y close
abbrev OscillationOnShortClosedCell := @p088_l10

theorem p088_l14 {cut : ℕ → ℝ} (positive : 0 < k) (increasing : StrictMono cut)
    (start : cut 0 = a) (finish : cut k = b) :
    ∃ mid : Fin k → Icc a b, (∀ i, (mid i).val = (cut i.val + cut (i.val+1)) / 2) ∧
      (∀ i, (mid i).val ∈ Icc (cut i.val) (cut (i.val+1))) ∧
      ∀ x : Icc a b, ∃ i : Fin k, x.val ∈ Icc (cut i.val) (cut (i.val+1)) := by
  let value (i : Fin k) := (cut i.val + cut (i.val+1)) / 2
  have inCell (i : Fin k) : value i ∈ Icc (cut i.val) (cut (i.val+1)) := by
    have lt := increasing (Nat.lt_succ_self i.val)
    unfold value
    constructor <;> linarith
  have inside (i : Fin k) : value i ∈ Icc a b := by
    rw [← start, ← finish]
    exact ⟨(increasing.monotone (Nat.zero_le _)).trans (inCell i).1,
      (inCell i).2.trans (increasing.monotone (Nat.succ_le_of_lt i.isLt))⟩
  refine ⟨fun i => ⟨value i, inside i⟩, fun _ => rfl, inCell, ?_⟩
  intro x
  have locate (n : ℕ) (pos : 0 < n) (upper : x.val ≤ cut n) :
      ∃ j < n, x.val ∈ Icc (cut j) (cut (j+1)) := by
    induction n with
    | zero => omega
    | succ n previous =>
      by_cases above : cut n ≤ x.val
      · exact ⟨n, Nat.lt_succ_self _, above, upper⟩
      have notZero : n ≠ 0 := by
        intro zero
        exact above (by rw [zero, start]; exact x.property.1)
      obtain ⟨j, before, member⟩ := previous (Nat.pos_of_ne_zero notZero) (le_of_not_ge above)
      exact ⟨j, Nat.lt_succ_of_lt before, member⟩
  obtain ⟨j, before, member⟩ := locate k positive (by rw [finish]; exact x.property.2)
  exact ⟨⟨j, before⟩, member⟩
abbrev MidpointsAndCellCoverage := @p088_l14

def p088_l15 (mid : Fin k → Icc a b) (f : C(Icc a b, ℝ)) : EuclideanSpace ℝ (Fin k) :=
  WithLp.toLp 2 (fun i => f (mid i))
abbrev SampleVector := @p088_l15

theorem p088_l18 (mid : Fin k → Icc a b) (bounded : Bornology.IsBounded family)
    {terms : ℕ → C(Icc a b, ℝ)} (inside : ∀ n, terms n ∈ family) :
    let samples := fun n => p088_l15 mid (terms n)
    Bornology.IsBounded (range samples) ∧
      ∃ limit, ∃ indices : ℕ → ℕ, StrictMono indices ∧ (∀ n, n ≤ indices n) ∧
        Tendsto (samples ∘ indices) atTop (𝓝 limit) := by
  intro samples
  obtain ⟨bound, controls⟩ := p087_l29 bounded
  let coordinates := PiLp.homeomorph 2 (fun _ : Fin k => ℝ)
  let box := coordinates ⁻¹' univ.pi (fun _ => Icc (-bound) bound)
  have compact : IsCompact box :=
    coordinates.isCompact_preimage.mpr (isCompact_univ_pi fun _ => isCompact_Icc)
  have enclosed : ∀ n, samples n ∈ box := fun n i _ =>
    abs_le.mp ((controls _ (inside n)).2 (mid i))
  obtain ⟨limit, _, indices, increasing, converges⟩ := compact.tendsto_subseq enclosed
  exact ⟨compact.isBounded.subset (range_subset_iff.mpr enclosed),
    limit, indices, increasing, increasing.id_le, converges⟩
abbrev BoundedSampleVectorsAdmitSelection := @p088_l18

theorem p088_l20 {mid : Fin k → Icc a b} {terms : ℕ → C(Icc a b, ℝ)}
    {limit : EuclideanSpace ℝ (Fin k)}
    (converges : Tendsto (fun n => p088_l15 mid (terms n)) atTop (𝓝 limit))
    (positive : 0 < ε) :
    ∃ start, ∀ n ≥ start, ∀ m > n, ∀ i, |terms m (mid i) - terms n (mid i)| < ε := by
  obtain ⟨start, small⟩ := (Chapter04.p054_l02 _).mp converges.cauchySeq ε positive
  refine ⟨start, fun n late m later i => ?_⟩
  rw [← Real.dist_eq]
  exact (PiLp.dist_apply_le (p088_l15 mid (terms m)) (p088_l15 mid (terms n)) i).trans_lt
    (small n late m later)
abbrev CommonTailForMidpointCoordinates := @p088_l20

theorem p088_l23 {mid : Fin k → Icc a b} {f g : C(Icc a b, ℝ)} (positive : 0 < ε)
    (sampleError : ∀ i, |f (mid i) - g (mid i)| < ε)
    (cellError : ∀ x, ∃ i, |f x - f (mid i)| < ε ∧ |g x - g (mid i)| < ε) :
    dist f g < 3 * ε := by
  apply (ContinuousMap.dist_lt_iff (by positivity : 0 < 3 * ε)).mpr
  intro x
  obtain ⟨i, left, right⟩ := cellError x
  have middle := sampleError i
  rw [← Real.dist_eq] at left right middle
  rw [dist_comm (g x)] at right
  linarith [dist_triangle (f x) (f (mid i)) (g x), dist_triangle (f (mid i)) (g (mid i)) (g x)]
abbrev UniformErrorFromMidpointErrors := @p088_l23

private def slopeLine (slope : ℝ) : C(Icc (-1 : ℝ) 1, ℝ) :=
  slope • (⟨Subtype.val, continuous_subtype_val⟩ : C(Icc (-1 : ℝ) 1, ℝ))

private lemma slopeLineValue (slope : ℝ) (x : Icc (-1 : ℝ) 1) :
    slopeLine slope x = slope * x.val := rfl

private def alternatingSlopes (n : ℕ) : C(Icc (-1 : ℝ) 1, ℝ) :=
  slopeLine (if n % 2 = 0 then 1 else -1)

theorem p088_l30_counterexample :
    let mid : Icc (-1 : ℝ) 1 := ⟨0, by constructor <;> norm_num⟩
    ∃ family : Set C(Icc (-1 : ℝ) 1, ℝ), ∃ terms : ℕ → C(Icc (-1 : ℝ) 1, ℝ),
      family.Infinite ∧ IsCompact family ∧ EquicontinuousFamily family ∧
      (∀ f ∈ family, ∀ x y, |f x - f y| < 3) ∧
      (∀ n, terms n ∈ family) ∧ (∀ n, terms n mid = 0) ∧
      (∀ n m, dist (terms n) (terms m) < 3 * 3) ∧ ¬ CauchySeq terms := by
  intro mid
  let endpoint : Icc (-1 : ℝ) 1 := ⟨1, by constructor <;> norm_num⟩
  have continuous : Continuous slopeLine :=
    continuous_id.smul (continuous_const (y := (⟨Subtype.val, continuous_subtype_val⟩ :
      C(Icc (-1 : ℝ) 1, ℝ))))
  have injective : Function.Injective slopeLine := by
    intro first second same
    simpa [slopeLineValue, endpoint] using
      congrArg (fun f : C(Icc (-1 : ℝ) 1, ℝ) => f endpoint) same
  let family := slopeLine '' Icc (-1 : ℝ) 1
  have compact : IsCompact family := isCompact_Icc.image continuous
  have bounded {f} (member : f ∈ family) (x : Icc (-1 : ℝ) 1) : |f x| ≤ 1 := by
    obtain ⟨slope, valid, rfl⟩ := member
    rw [slopeLineValue, abs_mul]
    exact (mul_le_mul (abs_le.mpr valid) (abs_le.mpr x.property) (abs_nonneg _) zero_le_one).trans
      (by norm_num)
  have inside (n : ℕ) : alternatingSlopes n ∈ family := by
    exact ⟨if n % 2 = 0 then 1 else -1, by split <;> constructor <;> norm_num, rfl⟩
  refine ⟨family, alternatingSlopes, (Icc_infinite (by norm_num : (-1 : ℝ) < 1)).image
    injective.injOn, compact, p087_l28 compact.totallyBounded, ?_, inside, ?_, ?_, ?_⟩
  · intro f member x y
    rw [abs_lt]
    constructor <;> linarith [abs_le.mp (bounded member x), abs_le.mp (bounded member y)]
  · intro n
    simp [alternatingSlopes, slopeLineValue, mid]
  · intro n m
    apply (ContinuousMap.dist_lt_iff (by norm_num : (0 : ℝ) < 3 * 3)).mpr
    intro x
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [abs_le.mp (bounded (inside n) x), abs_le.mp (bounded (inside m) x)]
  · intro cauchy
    obtain ⟨start, small⟩ := (Chapter04.p063_l14 _).mp cauchy 1 one_pos
    have bound := small (2 * start) (by omega) _ (Nat.lt_succ_self _) endpoint
    have odd : (2 * start + 1) % 2 ≠ 0 := by omega
    norm_num [alternatingSlopes, slopeLineValue, endpoint, odd, show 2 * start % 2 = 0 by omega] at bound
abbrev OneMidpointMeshDoesNotForceCauchy := p088_l30_counterexample

-- `allScales` replaces one fixed scale because of Errata Copson-026.
theorem p088_l30_corrected {terms : ℕ → C(Icc a b, ℝ)}
    (closed : IsClosed family) (inside : ∀ n, terms n ∈ family)
    (allScales : ∀ ε > 0, ∃ start, ∀ n ≥ start, ∀ m > n, dist (terms m) (terms n) < 3 * ε) :
    CauchySeq terms ∧ ∃ limit ∈ family, TendstoUniformly (fun n t => terms n t) limit atTop := by
  have cauchy : CauchySeq terms := by
    apply (Chapter04.p054_l02 _).mpr
    intro ε positive
    obtain ⟨start, controls⟩ := allScales (ε / 3) (by positivity)
    exact ⟨start, fun n late m later => (controls n late m later).trans_le (by linarith)⟩
  obtain ⟨limit, converges⟩ := cauchySeq_tendsto_of_complete cauchy
  exact ⟨cauchy, limit, closed.mem_of_tendsto converges (Eventually.of_forall inside),
    (p088_l05 _ _).mp converges⟩
abbrev AllScalesGiveUniformConvergenceInFamily := @p088_l30_corrected

end Copson.MetricSpaces.Chapter06
