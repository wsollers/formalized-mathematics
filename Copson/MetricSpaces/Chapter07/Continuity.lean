import Copson.MetricSpaces.Chapter07.Mappings
import Copson.MetricSpaces.Chapter04.Sequences
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Sequences

noncomputable section
open Set Function Filter Metric Topology ComplexConjugate
namespace Copson.MetricSpaces.Chapter07

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]
  {f : X → Y} {A : Set X} {U : Set Y} {a : X} {b : Y}

theorem p094_l23 (_adherent : a ∈ closure A) :
    Tendsto f (𝓝[A \ {a}] a) (𝓝 b) ↔ ∀ ε > 0, ∃ δ > 0,
      ∀ x ∈ A ∩ ball a δ, x ≠ a → f x ∈ ball b ε := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  exact forall_congr' fun _ => forall_congr' fun _ => exists_congr fun _ =>
    and_congr_right fun _ => ⟨fun control _ inside different =>
      control ⟨inside.1, different⟩ inside.2,
      fun control x inside near => control x ⟨inside.1, near⟩ inside.2⟩
abbrev LimitAlongPuncturedSet := @p094_l23

theorem p094_l30 {curve : Set ℂ} {value : ℂ → ℝ} {limit : ℝ}
    (approaches : (0 : ℂ) ∈ closure curve) :
    Tendsto value (𝓝[curve \ {0}] 0) (𝓝 limit) ↔
      ∀ ε > 0, ∃ δ > 0, ∀ z ∈ curve, ‖z‖ < δ → z ≠ 0 → |value z - limit| < ε := by
  rw [p094_l23 approaches]
  simp only [mem_inter_iff, mem_ball, dist_zero_right, Real.dist_eq, and_imp]
abbrev PlaneLimitAlongCurve := @p094_l30

theorem p094_l34 :
    Tendsto f (𝓝[≠] a) (𝓝 b) ↔ ∀ ε > 0, ∃ δ > 0,
      ∀ x ∈ ball a δ, x ≠ a → f x ∈ ball b ε := by
  simpa [← compl_eq_univ_sdiff] using
    (p094_l23 (f := f) (b := b) (a := a) (A := univ) (by simp))
abbrev UnrestrictedPuncturedLimit := @p094_l34

theorem p095_l07 : ContinuousAt f a ↔ Tendsto f (𝓝[≠] a) (𝓝 (f a)) :=
  continuousAt_iff_punctured_nhds
abbrev ContinuityAsLimitAtPoint := @p095_l07

theorem p095_l09 : ContinuousAt f a ↔ ∀ points : ℕ → X,
    Tendsto points atTop (𝓝 a) → Tendsto (f ∘ points) atTop (𝓝 (f a)) :=
  tendsto_nhds_iff_seq_tendsto
abbrev SequentialContinuityCriterion := @p095_l09

theorem p095_l13 : ContinuousAt f a ↔ ∀ ε > 0, ∃ δ > 0,
    MapsTo f (ball a δ) (ball (f a) ε) := Metric.continuousAt_iff
abbrev LocalImageBallCriterion := @p095_l13

theorem p095_l19 (failure : ¬ ContinuousAt f a) :
    ∃ ε > 0, ∀ δ > 0, ∃ x, dist x a < δ ∧ ε ≤ dist (f x) (f a) := by
  rw [Metric.continuousAt_iff] at failure
  push Not at failure
  exact failure
abbrev PersistentErrorAtDiscontinuity := @p095_l19

theorem p095_l22 (failure : ¬ ContinuousAt f a) :
    ∃ ε > 0, ∃ points : ℕ → X, dist (points 0) a < 1 ∧
      (∀ n, dist (points (n+1)) a < min (1 / ((n : ℝ) + 2)) (dist (points n) a)) ∧
      (∀ n, ε ≤ dist (f (points n)) (f a)) ∧ Tendsto points atTop (𝓝 a) ∧
      ¬ Tendsto (f ∘ points) atTop (𝓝 (f a)) := by
  obtain ⟨ε, positive, bad⟩ := p095_l19 failure
  let Far := {x : X // ε ≤ dist (f x) (f a)}
  obtain ⟨start, near, far⟩ := bad 1 one_pos
  have step (n : ℕ) (x : Far) :
      ∃ y : Far, dist y.val a < min (1 / ((n : ℝ) + 2)) (dist x.val a) := by
    have different : x.val ≠ a := fun same => by
      have bound := x.property
      rw [same, dist_self] at bound
      exact positive.not_ge bound
    obtain ⟨y, closer, outside⟩ := bad _ (lt_min
      (by positivity : 0 < 1 / ((n : ℝ) + 2)) (dist_pos.mpr different))
    exact ⟨⟨y, outside⟩, closer⟩
  choose advance closer using step
  let chosen : ℕ → Far := Nat.rec (motive := fun _ => Far) ⟨start, far⟩ advance
  let points := fun n => (chosen n).val
  refine ⟨ε, positive, points, near, fun n => closer n (chosen n),
    fun n => (chosen n).property, tendsto_iff_dist_tendsto_zero.mpr ?_, fun limit => ?_⟩
  · refine squeeze_zero (fun _ => dist_nonneg) ?_ tendsto_one_div_add_atTop_nhds_zero_nat
    rintro (_ | n)
    · simpa [points, chosen] using near.le
    · simp only [Nat.cast_succ, add_assoc, one_add_one_eq_two]
      exact (lt_min_iff.mp (closer n (chosen n))).1.le
  · obtain ⟨n, short⟩ := (Metric.tendsto_nhds.mp limit ε positive).exists
    exact short.not_ge (chosen n).property
abbrev ShrinkingDiscontinuityWitness := @p095_l22

theorem p095_l33 : Continuous f ↔ ∀ x, ContinuousAt f x := continuous_iff_continuousAt
abbrev EverywhereContinuous := @p095_l33

theorem p096_l02 : Continuous f ↔ ∀ U, IsOpen U → IsOpen (f ⁻¹' U) :=
  ⟨fun regular _ opened => opened.preimage regular, fun pullback => ⟨pullback⟩⟩
abbrev OpenInverseImageCriterion := @p096_l02

theorem p096_l05 (f : X → Y) (U : Set Y) : f ⁻¹' (U ∩ range f) = f ⁻¹' U := by
  ext x
  exact ⟨And.left, fun member => ⟨member, mem_range_self _⟩⟩
abbrev PullbackOnlyUsesRange := @p096_l05

theorem p096_l06 (opened : IsOpen U) :
    IsOpen ((Subtype.val : range f → Y) ⁻¹' U) := opened.preimage continuous_subtype_val
abbrev RelativelyOpenRangeCut := @p096_l06

theorem p096_l07 (f : X → Y) :
    Surjective (rangeFactorization f) ∧ (Continuous (rangeFactorization f) ↔ Continuous f) :=
  ⟨rangeFactorization_surjective, continuous_rangeFactorization_iff⟩
abbrev RestrictCodomainToRange := @p096_l07

theorem p096_l10 (onto : Surjective f) (inhabited : U.Nonempty) : (f ⁻¹' U).Nonempty := by
  obtain ⟨y, member⟩ := inhabited
  obtain ⟨x, rfl⟩ := onto y
  exact ⟨x, member⟩
abbrev NonemptyPullbackUnderSurjection := @p096_l10

theorem p096_l18 (pullback : ∀ U : Set Y, U.Nonempty → IsOpen U → IsOpen (f ⁻¹' U)) :
    Continuous f := by
  apply p096_l02.mpr
  intro U opened
  rcases U.eq_empty_or_nonempty with rfl | inhabited
  · simp
  · exact pullback U inhabited opened
abbrev NonemptyOpenTestsSuffice := @p096_l18

theorem p096_l27 : Continuous f ↔ ∀ F, IsClosed F → IsClosed (f ⁻¹' F) :=
  continuous_iff_isClosed
abbrev ClosedInverseImageCriterion := @p096_l27

theorem p096_l32 (equivalence : X ≃ Y) :
    IsHomeomorph equivalence ↔ Continuous equivalence ∧ Continuous equivalence.symm :=
  equivalence.isHomeomorph_iff
abbrev BijectionHomeomorphismCriterion := @p096_l32

abbrev Disc := closedBall (0 : ℂ) 1

def p096_l36 (c z : ℂ) := (z - c) / (1 - conj c * z)
abbrev DiscFraction := p096_l36

private lemma denominator {c : ℂ} (small : ‖c‖ < 1) (z : Disc) :
    1 - conj c * z.val ≠ 0 := by
  have bounded : ‖z.val‖ ≤ 1 := by simpa only [dist_zero_right] using mem_closedBall.mp z.property
  have short : ‖conj c * z.val‖ < 1 := by
    rw [norm_mul, RCLike.norm_conj]
    exact (mul_le_of_le_one_right (norm_nonneg _) bounded).trans_lt small
  exact sub_ne_zero.mpr fun same => by simpa [← same] using short

private def discAction (c : ℂ) (small : ‖c‖ < 1) (z : Disc) : Disc := by
  refine ⟨DiscFraction c z, ?_⟩
  have bounded : ‖z.val‖ ≤ 1 := by simpa only [dist_zero_right] using mem_closedBall.mp z.property
  rw [mem_closedBall, dist_zero_right, DiscFraction, p096_l36, norm_div,
    div_le_one (norm_pos_iff.mpr (denominator small z)),
    ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
  have identity : ‖1 - conj c * z.val‖ ^ 2 - ‖z.val - c‖ ^ 2 =
      (1 - ‖c‖ ^ 2) * (1 - ‖z.val‖ ^ 2) := by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
      Complex.one_re, Complex.one_im]
    ring
  exact sub_nonneg.mp (identity.symm ▸ (mul_nonneg
    (sub_nonneg.mpr (pow_le_one₀ (norm_nonneg _) small.le))
    (sub_nonneg.mpr (pow_le_one₀ (norm_nonneg _) bounded))))

private lemma undoDiscAction (c : ℂ) (small : ‖c‖ < 1) (negative : ‖-c‖ < 1) (z : Disc) :
    discAction (-c) negative (discAction c small z) = z := by
  apply Subtype.ext
  apply (div_eq_iff (denominator negative (discAction c small z))).mpr
  change DiscFraction c z - -c = z.val * (1 - conj (-c) * DiscFraction c z)
  have cancel : DiscFraction c z * (1 - conj c * z.val) = z.val - c :=
    div_mul_cancel₀ _ (denominator small z)
  rw [map_neg, ← sub_eq_zero]
  calc
    _ = DiscFraction c z * (1 - conj c * z.val) - (z.val - c) := by ring
    _ = 0 := sub_eq_zero.mpr cancel

theorem p097_l02 {c : ℂ} (small : ‖c‖ < 1) :
    ∃ h : Disc ≃ₜ Disc, ∀ z, (h z).val = DiscFraction c z := by
  have negative : ‖-c‖ < 1 := by simpa using small
  have regular (a : ℂ) (valid : ‖a‖ < 1) : Continuous (discAction a valid) :=
    ((continuous_subtype_val.sub continuous_const).div
      (continuous_const.sub (continuous_const.mul continuous_subtype_val))
      (denominator valid)).subtype_mk _
  refine ⟨⟨⟨discAction c small, discAction (-c) negative, undoDiscAction c small negative,
    ?_⟩, regular c small, regular (-c) negative⟩, fun _ => rfl⟩
  intro z
  simpa using undoDiscAction (-c) negative (by simpa using small) z
abbrev ClosedDiscAutomorphism := @p097_l02

end Copson.MetricSpaces.Chapter07
