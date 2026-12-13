import Bruckner.ElementaryRealAnalysis.Chapter08.RiemannImproper
import Bruckner.ElementaryRealAnalysis.Chapter09.UniformIntegral

/-! §§9.5 and 9.5.3. Rectangles with fixed area. For the improper
example the jump at the right endpoint requires the tagged version of
the improper integral rather than the continuous-function version. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter09

open Set Filter MeasureTheory Chapter08
open scoped Topology

private theorem boxIntegral {r : ℝ} (hr : 0 < r) {S : Set ℝ}
    (hl : Ioo 0 r ⊆ S) (hu : S ⊆ Icc 0 r) :
    let f := S.indicator (fun _ => 1 / r)
    (∀ b : ℝ, 0 < b → RiemannIntegrable f 0 b) ∧
      ∀ b : ℝ, r ≤ b → (∫ x in (0 : ℝ)..b, f x) = 1 := by
  intro f
  have hi (b : ℝ) (hb : 0 < b) : RiemannIntegrable f 0 b := by
    refine exercise_8_2_15 hb ⟨1 / r, ?_⟩ ?_
    · intro x _
      unfold f
      by_cases hx : x ∈ S
      · rw [indicator_of_mem hx, abs_of_pos (one_div_pos.mpr hr)]
      · rw [indicator_of_notMem hx, abs_zero]
        exact (one_div_pos.mpr hr).le
    · refine ((finite_singleton r).insert (0 : ℝ)).subset ?_
      rintro x ⟨hx, hd⟩
      by_contra hx'
      have h₀ : 0 < x := lt_of_le_of_ne hx.1 fun h => hx' (Or.inl h.symm)
      have hne : x ≠ r := fun h => hx' (Or.inr h)
      apply hd
      apply ContinuousAt.continuousWithinAt
      rcases lt_or_gt_of_ne hne with h | h
      · apply (continuousAt_const (y := 1 / r)).congr_of_eventuallyEq
        filter_upwards [Ioo_mem_nhds h₀ h] with y hy
        exact indicator_of_mem (hl hy) _
      · apply (continuousAt_const (y := (0 : ℝ))).congr_of_eventuallyEq
        filter_upwards [lt_mem_nhds h] with y hy
        exact indicator_of_notMem (fun hS => (not_le.mpr hy) (hu hS).2) _
  refine ⟨hi, fun b hb => ?_⟩
  have hi₁ := (theorem_8_17_value (hi r hr).choose_spec).1
  have hi₂ := (theorem_8_17_value (hi b (hr.trans_le hb)).choose_spec).1
  have h₁ : EqOn f (fun _ => 1 / r) (Ioo 0 r) := fun _ hx => indicator_of_mem (hl hx) _
  have h₂ : EqOn f (fun _ => 0) (Ioo r b) := fun _ hx =>
    indicator_of_notMem (fun hS => hx.1.not_ge (hu hS).2) _
  rw [← intervalIntegral.integral_add_adjacent_intervals hi₁ (hi₁.symm.trans hi₂),
    intervalIntegral.integral_congr_Ioo_of_le hr.le h₁,
    intervalIntegral.integral_congr_Ioo_of_le hb h₂, intervalIntegral.integral_const,
    smul_eq_mul, sub_zero, mul_div_cancel₀ _ hr.ne']
  simp

private theorem taggedDifference {f g : ℝ → ℝ} {b : ℝ}
    (hf : RiemannIntegrable f 0 b) (hg : RiemannIntegrable g 0 b) :
    RiemannIntegrable (fun x => f x - g x) 0 b ∧
      (∫ x in (0 : ℝ)..b, f x - g x) = (∫ x in (0 : ℝ)..b, f x) - (∫ x in (0 : ℝ)..b, g x) := by
  simpa only [one_mul, neg_one_mul, sub_eq_add_neg] using theorem_8_23 hf hg 1 (-1)

/-- Take successive differences of shrinking rectangles. Every difference
has zero integral while the pointwise sum has integral minus one. -/
theorem p591_l28 :
    ∃ (F : ℕ → ℝ → ℝ) (f : ℝ → ℝ), PointwiseSeriesOn F f (Icc 0 1) ∧
      (∀ k, HasRiemannIntegral (F k) 0 1 0) ∧ HasRiemannIntegral f 0 1 (-1) ∧
      ¬ Chapter03.OrderedSum (fun k => ∫ x in (0 : ℝ)..1, F k x) (∫ x in (0 : ℝ)..1, f x) := by
  let r (n : ℕ) := 1 / ((n : ℝ) + 1)
  let S (n : ℕ) := (Ioc 0 (r n)).indicator (fun _ => 1 / r n)
  have hS (n : ℕ) : RiemannIntegrable (S n) 0 1 ∧ (∫ x in (0 : ℝ)..1, S n x) = 1 := by
    have hr : 0 < r n := by unfold r; positivity
    have h := boxIntegral hr (S := Ioc 0 (r n)) (fun _ hx => ⟨hx.1, hx.2.le⟩)
      Ioc_subset_Icc_self
    refine ⟨h.1 1 zero_lt_one, h.2 1 ?_⟩
    unfold r
    rw [div_le_iff₀ (by positivity), one_mul]
    exact le_add_of_nonneg_left (Nat.cast_nonneg _)
  let F := fun n x => S (n + 1) x - S n x
  let f := fun x => 0 - S 0 x
  have hF (k : ℕ) : HasRiemannIntegral (F k) 0 1 0 := by
    obtain ⟨hi, he⟩ := taggedDifference (hS (k + 1)).1 (hS k).1
    exact (riemannIntegral_iff hi).mpr (by rw [he, (hS _).2, (hS _).2, sub_self])
  have hf : HasRiemannIntegral f 0 1 (-1) := by
    have hz : RiemannIntegrable (fun _ => 0) 0 1 := p533_l42 zero_lt_one continuousOn_const
    obtain ⟨hi, he⟩ := taggedDifference hz (hS 0).1
    exact (riemannIntegral_iff hi).mpr (by rw [he, (hS 0).2]; simp)
  refine ⟨F, f, ?_, hF, hf, ?_⟩
  · intro x hx
    have ht : Tendsto (fun n => S n x) atTop (𝓝 0) := by
      refine tendsto_const_nhds.congr' ?_
      rcases hx.1.eq_or_lt with h | h
      · subst x
        exact Eventually.of_forall fun n => by simp [S]
      have hr : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
      filter_upwards [hr.eventually (gt_mem_nhds h)] with n hn
      exact (indicator_of_notMem (show x ∉ Ioc 0 (r n) from fun h' => hn.not_ge h'.2) _).symm
    refine (ht.sub_const (S 0 x)).congr' (Eventually.of_forall fun n => ?_)
    exact (Finset.sum_range_sub (fun k => S k x) n).symm
  · intro h
    have hzero : Chapter03.OrderedSum (fun k => ∫ x in (0 : ℝ)..1, F k x) 0 := by
      refine tendsto_const_nhds.congr' (Eventually.of_forall fun n => ?_)
      exact (Finset.sum_eq_zero fun k _ => (theorem_8_17_value (hF k)).2.symm).symm
    have he := (Chapter03.theorem_3_7 hzero h).trans (theorem_8_17_value hf).2.symm
    norm_num at he

abbrev PointwiseSeriesCannotAlwaysBeIntegratedTermwise := p591_l28

noncomputable abbrev p597_l41 (n : ℕ) :=
  (Icc (0 : ℝ) ((n : ℝ) + 1)).indicator (fun _ => 1 / ((n : ℝ) + 1))

noncomputable abbrev SpreadingRectangle := p597_l41

private theorem zeroTail : HasRiemannTailIntegral (fun _ => 0) 0 0 := by
  refine definition_8_29_iff.mpr ⟨fun _ h => p533_l42 h continuousOn_const, ?_⟩
  simpa using (tendsto_const_nhds (x := (0 : ℝ)) (f := (atTop : Filter ℝ)))

theorem example_9_32 :
    UniformLimitOn SpreadingRectangle (fun _ => 0) (Ici 0) ∧
      (∀ n, HasRiemannTailIntegral (SpreadingRectangle n) 0 1) ∧
      HasRiemannTailIntegral (fun _ => 0) 0 0 ∧
      ¬ Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 0) := by
  refine ⟨(definition_9_9_iff _ _ _).mpr ?_, ?_, zeroTail, ?_⟩
  · intro ε hε
    obtain ⟨N, hN⟩ := eventually_atTop.mp
      (tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hε))
    refine ⟨N, fun n hn x hx => ?_⟩
    rw [sub_zero]
    by_cases h : x ∈ Icc (0 : ℝ) ((n : ℝ) + 1)
    · change |(Icc (0 : ℝ) ((n : ℝ) + 1)).indicator (fun _ => 1 / ((n : ℝ) + 1)) x| < ε
      rw [indicator_of_mem h, abs_of_pos (one_div_pos.mpr (by positivity : 0 < (n : ℝ) + 1))]
      exact hN n hn
    · simpa [SpreadingRectangle, p597_l41, h] using hε
  · intro n
    have hr : 0 < (n : ℝ) + 1 := by positivity
    have h := boxIntegral hr Ioo_subset_Icc_self (Subset.refl _)
    refine definition_8_29_iff.mpr ⟨h.1, tendsto_const_nhds.congr' ?_⟩
    filter_upwards [eventually_ge_atTop ((n : ℝ) + 1)] with b hb
    exact (h.2 b hb).symm
  · intro h
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h)

abbrev UniformlyVanishingRectanglesKeepUnitImproperIntegral := example_9_32

private theorem tailDifference {f g : ℝ → ℝ} {I J : ℝ}
    (hf : HasRiemannTailIntegral f 0 I) (hg : HasRiemannTailIntegral g 0 J) :
    HasRiemannTailIntegral (fun x => f x - g x) 0 (I - J) := by
  obtain ⟨hi, ht⟩ := definition_8_29_iff.mp hf
  obtain ⟨hj, hs⟩ := definition_8_29_iff.mp hg
  refine definition_8_29_iff.mpr ⟨fun b hb => (taggedDifference (hi b hb) (hj b hb)).1,
    (ht.sub hs).congr' ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with b hb
  exact (taggedDifference (hi b hb) (hj b hb)).2.symm

theorem p597_l16 :
    ∃ (F : ℕ → ℝ → ℝ) (f : ℝ → ℝ), UniformSeriesOn F f (Ici 0) ∧
      (∀ k, HasRiemannTailIntegral (F k) 0 0) ∧ HasRiemannTailIntegral f 0 (-1) ∧
      ¬ Chapter03.OrderedSum (fun _ => 0) (-1) := by
  obtain ⟨hu, hi, hz, _⟩ := example_9_32
  let F := fun k x => SpreadingRectangle (k + 1) x - SpreadingRectangle k x
  let f := fun x => 0 - SpreadingRectangle 0 x
  refine ⟨F, f, ?_, ?_, ?_, ?_⟩
  · apply (definition_9_9_iff _ _ _).mpr
    intro ε hε
    obtain ⟨N, hN⟩ := (definition_9_9_iff _ _ _).mp hu ε hε
    refine ⟨N, fun n hn x hx => ?_⟩
    have he : FunctionPartialSum F n x = SpreadingRectangle n x - SpreadingRectangle 0 x :=
      Finset.sum_range_sub (fun k => SpreadingRectangle k x) n
    rw [he, show SpreadingRectangle n x - SpreadingRectangle 0 x - f x =
      SpreadingRectangle n x - 0 by unfold f; ring]
    exact hN n hn x hx
  · intro k
    simpa only [sub_self] using tailDifference (hi (k + 1)) (hi k)
  · simpa only [f, zero_sub] using tailDifference hz (hi 0)
  · intro h
    have hzero : Chapter03.OrderedSum (fun _ => 0) 0 := by
      simp [Chapter03.OrderedSum, Chapter03.definition_3_6, tendsto_const_nhds]
    have he := Chapter03.theorem_3_7 hzero h
    norm_num at he

abbrev UniformSeriesCanFailTermwiseImproperIntegration := p597_l16

theorem p598_l11 :
    ¬ ∃ g : ℝ → ℝ, RiemannTailConverges g 0 ∧
      ∀ n, ∀ x ∈ Ici (0 : ℝ), SpreadingRectangle n x ≤ g x := by
  rintro ⟨g, ⟨J, hj⟩, hd⟩
  obtain ⟨hi, ht⟩ := definition_8_29_iff.mp hj
  obtain ⟨M, hM⟩ := Metric.cauchySeq_iff.mp ht.cauchySeq (1 / 2) (by norm_num)
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * M)
  let r := (n : ℝ) + 1
  have hr : 0 < r := by unfold r; positivity
  have hc : M ≤ r / 2 := by unfold r; linarith
  have hcr : r / 2 ≤ r := (half_lt_self hr).le
  have hsmall := hM r (hc.trans hcr) (r / 2) hc
  have hi₁ := (theorem_8_17_value (hi _ (half_pos hr)).choose_spec).1
  have hi₂ := (theorem_8_17_value (hi _ hr).choose_spec).1
  rw [Real.dist_eq, intervalIntegral.integral_interval_sub_left hi₂ hi₁] at hsmall
  have hlarge : (1 : ℝ) / 2 ≤ ∫ x in (r / 2)..r, g x := by
    calc
      (1 : ℝ) / 2 = ∫ _ in (r / 2)..r, 1 / r := by
        rw [intervalIntegral.integral_const, smul_eq_mul]
        field_simp
        <;> ring
      _ ≤ _ := by
        refine intervalIntegral.integral_mono_on hcr intervalIntegrable_const
          (hi₁.symm.trans hi₂) fun x hx => ?_
        have hx₀ := (half_pos hr).le.trans hx.1
        have he : SpreadingRectangle n x = 1 / r :=
          indicator_of_mem (show x ∈ Icc 0 r from ⟨hx₀, hx.2⟩) _
        exact he.symm.trans_le (hd n x hx₀)
  exact hsmall.not_ge (hlarge.trans (le_abs_self _))

abbrev NoImproperlyIntegrableMajorantForSpreadingRectangles := p598_l11

end Bruckner.ElementaryRealAnalysis.Chapter09
