import Bruckner.ElementaryRealAnalysis.Chapter05.DarbouxExercises
import Bruckner.ElementaryRealAnalysis.Chapter05.Limits
import Bruckner.ElementaryRealAnalysis.Chapter07.Derivative
import Mathlib.Tactic.NormNum
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-! §7.2.3. The length of an image interval is its diameter. The images of
the two endpoints need not be its extrema. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter07

open Filter Set
open scoped Topology

noncomputable section

variable {f : ℝ → ℝ} {I : Set ℝ} {a b x d : ℝ}

theorem p427_l21 (f : ℝ → ℝ) (x d : ℝ) (I : Set ℝ) :
    (HasDerivAt f d x ↔ Tendsto (fun y => (f y - f x) / (y - x)) (𝓝[≠] x) (𝓝 d)) ∧
    Prod.snd '' I.graphOn f = f '' I :=
  ⟨Chapter05.p287_l14 f x d, Set.image_snd_graphOn f⟩

abbrev TangentSlopeAndVerticalProjection := p427_l21

theorem p427_l26 (hf : DifferentiableOn ℝ f I) (hab : a ≤ b) (hJ : Icc a b ⊆ I) :
    ContinuousOn f (Icc a b) ∧ ∃ c e : ℝ, c ≤ e ∧ f '' Icc a b = Icc c e := by
  have hc := hf.continuousOn.mono hJ
  obtain ⟨hk, ho⟩ := Chapter05.exercise_5_8_2 isCompact_Icc ordConnected_Icc hc
  have hn := (nonempty_Icc.mpr hab).image f
  have he := eq_Icc_of_connected_compact ⟨hn, ho.isPreconnected⟩ hk
  rw [he] at hn
  exact ⟨hc, _, _, nonempty_Icc.mp hn, he⟩

abbrev DifferentiableImageOfClosedSubinterval := @p427_l26

/-- Used for `a < b` and bounded images. -/
abbrev p427_l28 (f : ℝ → ℝ) (a b : ℝ) : ℝ :=
  Metric.diam (f '' Icc a b) / Metric.diam (Icc a b)

abbrev IntervalMagnification := p427_l28

theorem p427_l32 {c e : ℝ} (hab : a < b) (hce : c ≤ e) (h : f '' Icc a b = Icc c e) :
    IntervalMagnification f a b = (e - c) / (b - a) ∧
    (1 < IntervalMagnification f a b ↔ b - a < e - c) ∧
    (IntervalMagnification f a b < 1 ↔ e - c < b - a) := by
  unfold IntervalMagnification p427_l28
  rw [h, Real.diam_Icc hce, Real.diam_Icc hab.le]
  exact ⟨rfl, one_lt_div₀ (sub_pos.mpr hab), div_lt_one₀ (sub_pos.mpr hab)⟩

abbrev ExpansionAndContractionByImageLength := @p427_l32

private theorem squareImageInterval (ha : 0 ≤ a) (hab : a ≤ b) :
    (fun u : ℝ => u ^ 2) '' Icc a b = Icc (a ^ 2) (b ^ 2) := by
  apply ContinuousOn.image_Icc_of_monotoneOn hab (continuousOn_pow 2)
  exact fun _ hu _ _ huv => pow_le_pow_left₀ (ha.trans hu.1) huv 2

private theorem squareMagnification (a b : ℝ) (ha : 0 ≤ a) (hab : a < b) :
    IntervalMagnification (fun u => u ^ 2) a b = a + b := by
  rw [(p427_l32 hab (pow_le_pow_left₀ ha hab.le 2) (squareImageInterval ha hab.le)).1]
  exact ((example_7_2 a).1 b hab.ne').trans (add_comm b a)

theorem p428_l04 :
    (fun u : ℝ => u ^ 2) '' Icc 2 3 = Icc 4 9 ∧
    IntervalMagnification (fun u => u ^ 2) 2 3 = 5 := by
  constructor
  · rw [squareImageInterval (a := 2) (b := 3) (by norm_num) (by norm_num)]
    norm_num
  · rw [squareMagnification 2 3 (by norm_num) (by norm_num)]
    norm_num

abbrev SquareExpandsTwoToThreeFivefold := p428_l04

private theorem magnificationError {η : ℝ} (hab : a < b) (hη : 0 < η)
    (he : ∀ u ∈ Icc a b, |f u - f x - (u - x) * d| ≤ η * (b - a)) :
    |(IntervalMagnification f a b - |d|)| ≤ 2 * η := by
  have hw := sub_pos.mpr hab
  have hp : ∀ u ∈ Icc a b, ∀ v ∈ Icc a b,
      |(dist (f u) (f v) - dist u v * |d|)| ≤ 2 * (η * (b - a)) := by
    intro u hu v hv
    rw [Real.dist_eq, Real.dist_eq, ← abs_mul]
    refine (abs_abs_sub_abs_le_abs_sub _ _).trans ?_
    rw [show f u - f v - (u - v) * d =
      (f u - f x - (u - x) * d) - (f v - f x - (v - x) * d) by ring]
    exact (abs_sub _ _).trans ((add_le_add (he u hu) (he v hv)).trans_eq (two_mul _).symm)
  -- Every pair controls the upper bound; the endpoints suffice for the lower bound.
  have hu : ∀ y ∈ f '' Icc a b, ∀ z ∈ f '' Icc a b,
      dist y z ≤ (|d| + 2 * η) * (b - a) := by
    rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩
    have hd := Metric.dist_le_diam_of_mem (Metric.isBounded_Icc a b) hu hv
    rw [Real.diam_Icc hab.le] at hd
    linarith only [(abs_le.mp (hp u hu v hv)).2, mul_le_mul_of_nonneg_right hd (abs_nonneg d)]
  have hb : Bornology.IsBounded (f '' Icc a b) :=
    Metric.isBounded_iff.mpr ⟨_, fun {y} hy {z} hz => hu y hy z hz⟩
  have htop := Metric.diam_le_of_forall_dist_le (by positivity) hu
  have ha := left_mem_Icc.mpr hab.le
  have hz := right_mem_Icc.mpr hab.le
  have hlo := Metric.dist_le_diam_of_mem hb (mem_image_of_mem f hz) (mem_image_of_mem f ha)
  have hpair := (abs_le.mp (hp b hz a ha)).1
  rw [Real.dist_eq b a, abs_of_pos hw] at hpair
  unfold IntervalMagnification p427_l28
  rw [Real.diam_Icc hab.le, abs_le]
  constructor
  · rw [le_sub_iff_add_le, le_div_iff₀ hw]
    linarith only [hpair, hlo]
  · rw [sub_le_iff_le_add, div_le_iff₀ hw]
    linarith only [htop]

/-- The approximation is uniform in the position of the center in the
interval, even when it is either endpoint of the interval or of the domain. -/
theorem p428_l12 (hd : HasDerivWithinAt f d I x) :
    ∀ ε > 0, ∃ δ > 0, ∀ a b : ℝ, a < b → x ∈ Icc a b → Icc a b ⊆ I →
      b - a < δ → |(IntervalMagnification f a b - |d|)| < ε := by
  intro ε hε
  have hη : 0 < ε / 4 := by positivity
  have hr : {u : ℝ | |f u - f x - (u - x) * d| ≤ ε / 4 * |u - x|} ∈ 𝓝[I] x := by
    change ∀ᶠ u in 𝓝[I] x, |f u - f x - (u - x) * d| ≤ ε / 4 * |u - x|
    simpa only [Real.norm_eq_abs, smul_eq_mul] using hd.isLittleO.bound hη
  obtain ⟨δ, hδ, hs⟩ := Metric.mem_nhdsWithin_iff.mp hr
  refine ⟨δ, hδ, ?_⟩
  intro a b hab hx hJ hw
  refine (magnificationError (f := f) (d := d) (x := x) hab hη ?_).trans_lt (by linarith)
  intro u hu
  have hux := Metric.dist_le_diam_of_mem (Metric.isBounded_Icc a b) hu hx
  rw [Real.diam_Icc hab.le] at hux
  have hmem : u ∈ Metric.ball x δ ∩ I := ⟨Metric.mem_ball.mpr (hux.trans_lt hw), hJ hu⟩
  have hu' : |f u - f x - (u - x) * d| ≤ ε / 4 * |u - x| := hs hmem
  rw [Real.dist_eq] at hux
  exact hu'.trans (mul_le_mul_of_nonneg_left hux hη.le)

abbrev UniformApproximationOfIntervalMagnification := @p428_l12

/-- The two endpoints approach `x` independently, subject to containment,
positive length and staying in the original domain. -/
abbrev p428_l27 (I : Set ℝ) (x : ℝ) : Filter (ℝ × ℝ) :=
  𝓝[{p : ℝ × ℝ | p.1 < p.2 ∧ x ∈ Icc p.1 p.2 ∧ Icc p.1 p.2 ⊆ I}] (x, x)

abbrev ShrinkingIntervalsWithin := p428_l27

theorem p428_l13 (hd : HasDerivWithinAt f d I x) :
    Tendsto (fun p : ℝ × ℝ => IntervalMagnification f p.1 p.2)
      (ShrinkingIntervalsWithin I x) (𝓝 (|d|)) := by
  unfold ShrinkingIntervalsWithin p428_l27
  apply Metric.tendsto_nhdsWithin_nhds.mpr
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := p428_l12 hd ε hε
  refine ⟨δ / 2, half_pos hδ, ?_⟩
  rintro ⟨a, b⟩ ⟨hab, hx, hJ⟩ hp
  rw [Real.dist_eq]
  apply h a b hab hx hJ
  have hp' : max |a - x| |b - x| < δ / 2 := by
    simpa only [Prod.dist_eq, Real.dist_eq] using hp
  obtain ⟨ha, hb⟩ := max_lt_iff.mp hp'
  linarith [(abs_lt.mp ha).1, (abs_lt.mp hb).2]

abbrev MagnificationLimitFromRelativeDerivative := @p428_l13

theorem p428_l14 :
    HasDerivAt (fun u : ℝ => u ^ 2) 4 2 ∧
    Tendsto (fun p : ℝ × ℝ => IntervalMagnification (fun u => u ^ 2) p.1 p.2)
      (ShrinkingIntervalsWithin univ 2) (𝓝 4) := by
  have hd := (example_7_2 2).2
  rw [show (2 : ℝ) * 2 = 4 by norm_num] at hd
  refine ⟨hd, ?_⟩
  simpa only [abs_of_pos (by norm_num : 0 < (4 : ℝ))] using
    p428_l13 (I := univ) hd.hasDerivWithinAt

abbrev SquareMagnificationAtTwo := p428_l14

theorem p428_l16 :
    HasDerivAt (fun u : ℝ => u ^ 2) 6 3 ∧
    Tendsto (fun p : ℝ × ℝ => IntervalMagnification (fun u => u ^ 2) p.1 p.2)
      (ShrinkingIntervalsWithin univ 3) (𝓝 6) := by
  have hd := (example_7_2 3).2
  rw [show (2 : ℝ) * 3 = 6 by norm_num] at hd
  refine ⟨hd, ?_⟩
  simpa only [abs_of_pos (by norm_num : 0 < (6 : ℝ))] using
    p428_l13 (I := univ) hd.hasDerivWithinAt

abbrev SquareMagnificationAtThree := p428_l16

theorem exercise_7_2_24 :
    IntervalMagnification (fun u => u ^ 2) 2 2.001 = 4.001 ∧
    IntervalMagnification (fun u => u ^ 2) 2 2.0001 = 4.0001 ∧
    IntervalMagnification (fun u => u ^ 2) 2 2.00001 = 4.00001 := by
  rw [squareMagnification 2 2.001 (by norm_num) (by norm_num),
    squareMagnification 2 2.0001 (by norm_num) (by norm_num),
    squareMagnification 2 2.00001 (by norm_num) (by norm_num)]
  norm_num

abbrev ThreeExactSquareMagnifications := exercise_7_2_24

theorem exercise_7_2_25 :
    (∀ (f : ℝ → ℝ) (x : ℝ), HasDerivAt f 0 x →
      Tendsto (fun p : ℝ × ℝ => IntervalMagnification f p.1 p.2)
        (ShrinkingIntervalsWithin univ x) (𝓝 0)) ∧
    HasDerivAt (fun u : ℝ => u ^ 2) 0 0 ∧
    ∀ a b : ℝ, a < b → (0 : ℝ) ∈ Icc a b →
      0 < IntervalMagnification (fun u => u ^ 2) a b := by
  refine ⟨fun f x hd => ?_, by simpa using (example_7_2 0).2, ?_⟩
  · simpa only [abs_zero] using p428_l13 (I := univ) hd.hasDerivWithinAt
  intro a b hab hx
  obtain ⟨u, hu, hne⟩ : ∃ u ∈ Icc a b, u ≠ 0 := by
    by_cases h : a = 0
    · exact ⟨b, right_mem_Icc.mpr hab.le, (h.symm.trans_lt hab).ne'⟩
    · exact ⟨a, left_mem_Icc.mpr hab.le, h⟩
  unfold IntervalMagnification p427_l28
  rw [Real.diam_Icc hab.le]
  have hb : Bornology.IsBounded ((fun u : ℝ => u ^ 2) '' Icc a b) :=
    (isCompact_Icc.image (continuous_pow 2)).isBounded
  refine div_pos (Metric.diam_pos ?_ hb) (sub_pos.mpr hab)
  exact ⟨u ^ 2, ⟨u, hu, rfl⟩, 0 ^ 2, ⟨0, hx, rfl⟩,
    by simpa using (sq_pos_of_ne_zero hne).ne'⟩

abbrev VanishingMagnificationNeedNotCollapseAnyInterval := exercise_7_2_25

theorem exercise_7_2_26 (hI : I.OrdConnected) (hf : DifferentiableOn ℝ f I)
    (hx : x ∈ interior I) :
    (ShrinkingIntervalsWithin I x).NeBot ∧
    Tendsto (fun p : ℝ × ℝ => IntervalMagnification f p.1 p.2)
      (ShrinkingIntervalsWithin I x) (𝓝 (|deriv f x|)) := by
  have hn := mem_interior_iff_mem_nhds.mp hx
  refine ⟨?_, p428_l13 (hf.differentiableAt hn).hasDerivAt.hasDerivWithinAt⟩
  unfold ShrinkingIntervalsWithin p428_l27
  apply mem_closure_iff_nhdsWithin_neBot.mp
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.mp hn
  obtain ⟨r, hr, hr'⟩ := exists_between (lt_min hε hδ)
  obtain ⟨hrε, hrδ⟩ := lt_min_iff.mp hr'
  have hd : dist (x + r) x = r := by rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hr]
  have hy : x + r ∈ I := hsub (Metric.mem_ball.mpr (hd.trans_lt hrδ))
  have hxy : x < x + r := by linarith
  refine ⟨(x, x + r), ⟨hxy, left_mem_Icc.mpr hxy.le, hI.out (interior_subset hx) hy⟩, ?_⟩
  rw [dist_comm, Prod.dist_eq]
  change max (dist x x) (dist (x + r) x) < ε
  rw [dist_self, hd]
  exact max_lt_iff.mpr ⟨hε, hrε⟩

abbrev MagnificationLimitAtInteriorPoint := @exercise_7_2_26

end

end Bruckner.ElementaryRealAnalysis.Chapter07
