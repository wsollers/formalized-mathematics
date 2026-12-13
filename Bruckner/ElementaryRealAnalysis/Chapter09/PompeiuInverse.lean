import Bruckner.ElementaryRealAnalysis.Chapter09.Pompeiu
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Topology.Algebra.Order.Archimedean
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Order.IntermediateValue

/-! §9.7, PDF 606–608 (printed 584–586). The inverse is taken on the
whole range of the series, not just on the image of `[0,1]`. Thus even
at the two endpoints of the latter interval we have a local inverse. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter09

open Filter Set
open scoped Topology

noncomputable section

theorem p606_l19_exists : ∃ q : ℕ → ℝ, PompeiuEnumeration q := by
  have hc : Chapter04.RationalPoints.Countable := countable_range ((↑) : ℚ → ℝ)
  have h : (Icc (0 : ℝ) 1 ∩ Chapter04.RationalPoints).Nonempty :=
    ⟨0, left_mem_Icc.mpr zero_le_one, (0 : ℚ), Rat.cast_zero⟩
  obtain ⟨q, hq⟩ := (hc.mono inter_subset_right).exists_eq_range h
  exact ⟨q, hq.symm⟩

abbrev ExistsPompeiuEnumeration := p606_l19_exists

/-- Values outside the range of the series are never used. -/
def p606_l28 (q : ℕ → ℝ) : ℝ → ℝ := Function.invFun (PompeiuSeries q)

abbrev PompeiuInverse := p606_l28

abbrev p607_l51 (q : ℕ → ℝ) : Set ℝ := Icc (PompeiuSeries q 0) (PompeiuSeries q 1)

abbrev PompeiuInterval := p607_l51

abbrev p607_l53 (q : ℕ → ℝ) : Set ℝ :=
  PompeiuSeries q '' (Icc (0 : ℝ) 1 ∩ Chapter04.RationalPoints)

abbrev PompeiuRationalImage := p607_l53

variable {q : ℕ → ℝ}

theorem exercise_9_7_6 (hq : PompeiuEnumeration q) :
    PompeiuSeries q 0 < PompeiuSeries q 1 ∧
      PompeiuSeries q '' Icc (0 : ℝ) 1 = PompeiuInterval q := by
  obtain ⟨hc, hm, _⟩ := pompeiuData hq
  exact ⟨hm zero_lt_one, hc.image_Icc_of_strictMono hm⟩

abbrev PompeiuSeriesMapsOntoNondegenerateInterval := @exercise_9_7_6

theorem exercise_9_7_7 (hq : PompeiuEnumeration q) :
    closure (PompeiuRationalImage q) = PompeiuInterval q := by
  have hd : Dense Chapter04.RationalPoints := Rat.denseRange_cast (𝕜 := ℝ)
  have hi : Ioo (0 : ℝ) 1 ⊆ closure (Icc (0 : ℝ) 1 ∩ Chapter04.RationalPoints) :=
    (hd.open_subset_closure_inter isOpen_Ioo).trans
      (closure_mono fun _ hx => ⟨Ioo_subset_Icc_self hx.1, hx.2⟩)
  have hr : Icc (0 : ℝ) 1 ⊆ closure (Icc (0 : ℝ) 1 ∩ Chapter04.RationalPoints) := by
    simpa only [closure_Ioo (zero_ne_one : (0 : ℝ) ≠ 1)] using
      closure_minimal hi isClosed_closure
  refine Subset.antisymm (closure_minimal ?_ isClosed_Icc) ?_
  · rw [← (exercise_9_7_6 hq).2]
    exact image_mono inter_subset_left
  · rw [← (exercise_9_7_6 hq).2]
    exact (image_mono hr).trans (image_closure_subset_closure_image (pompeiuData hq).1)

abbrev PompeiuRationalImageIsDense := @exercise_9_7_7

theorem exercise_9_7_8 (hq : PompeiuEnumeration q) :
    Function.LeftInverse (PompeiuInverse q) (PompeiuSeries q) ∧
      RightInvOn (PompeiuInverse q) (PompeiuSeries q) (range (PompeiuSeries q)) ∧
      InvOn (PompeiuInverse q) (PompeiuSeries q) (Icc 0 1) (PompeiuInterval q) ∧
      BijOn (PompeiuSeries q) (Icc 0 1) (PompeiuInterval q) ∧
      BijOn (PompeiuInverse q) (PompeiuInterval q) (Icc 0 1) := by
  have h : Function.LeftInverse (PompeiuInverse q) (PompeiuSeries q) :=
    Function.leftInverse_invFun (pompeiuData hq).2.1.injective
  have hl : LeftInvOn (PompeiuInverse q) (PompeiuSeries q) (Icc 0 1) :=
    fun x _ => h x
  obtain ⟨hs, hf⟩ := image_eq_iff_surjOn_mapsTo.mp (exercise_9_7_6 hq).2
  have hi : InvOn (PompeiuInverse q) (PompeiuSeries q) (Icc 0 1) (PompeiuInterval q) :=
    ⟨hl, hs.leftInvOn_of_rightInvOn hl⟩
  exact ⟨h, fun _ hy => Function.invFun_eq hy, hi,
    hi.bijOn hf (hl.mapsTo hs), hi.symm.bijOn (hl.mapsTo hs) hf⟩

abbrev PompeiuInverseOnTheImageInterval := @exercise_9_7_8

private theorem seriesOpen (hq : PompeiuEnumeration q) : IsOpenMap (PompeiuSeries q) := by
  obtain ⟨hc, hm, _⟩ := pompeiuData hq
  intro U hU
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨l, r, h, hs⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hU.mem_nhds hx)
  refine mem_of_superset ?_ (image_mono hs)
  rw [hc.image_Ioo_of_strictMono hm]
  exact Ioo_mem_nhds (hm h.1) (hm h.2)

private theorem localInverse (hq : PompeiuEnumeration q) (x : ℝ) :
    ContinuousAt (PompeiuInverse q) (PompeiuSeries q x) ∧
      ∀ᶠ y in 𝓝 (PompeiuSeries q x), PompeiuSeries q (PompeiuInverse q y) = y := by
  have ho := seriesOpen hq
  have hr := ho.range_mem_nhds x
  obtain ⟨hl, hr', _⟩ := exercise_9_7_8 hq
  refine ⟨(ho.continuousOn_range_of_leftInverse hl).continuousAt hr, ?_⟩
  exact eventually_of_mem hr fun _ hy => hr' hy

theorem exercise_9_7_9 (hq : PompeiuEnumeration q) :
    ContinuousOn (PompeiuInverse q) (PompeiuInterval q) ∧
      StrictMonoOn (PompeiuInverse q) (PompeiuInterval q) := by
  rw [← (exercise_9_7_6 hq).2]
  constructor
  · rintro _ ⟨x, _, rfl⟩
    exact (localInverse hq x).1.continuousWithinAt
  · rintro _ ⟨x, _, rfl⟩ _ ⟨y, _, rfl⟩ h
    have hl := (exercise_9_7_8 hq).1
    rw [hl x, hl y]
    exact (pompeiuData hq).2.1.lt_iff_lt.mp h

abbrev PompeiuInverseContinuousAndStrictlyIncreasing := @exercise_9_7_9

/-- Reflect a vertical tangent by reciprocating secants on a punctured neighborhood. -/
private theorem inverseFlat (hq : PompeiuEnumeration q) {x : ℝ}
    (ht : Tendsto (slope (PompeiuSeries q) x) (𝓝[≠] x) atTop) :
    HasDerivAt (PompeiuInverse q) 0 (PompeiuSeries q x) := by
  obtain ⟨hc, he⟩ := localInverse hq x
  have hl := (exercise_9_7_8 hq).1 x
  have hp : Tendsto (PompeiuInverse q) (𝓝[≠] (PompeiuSeries q x)) (𝓝[≠] x) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have h := hc.tendsto
      rw [hl] at h
      exact h.mono_left nhdsWithin_le_nhds
    · filter_upwards [he.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with y hy hne
      intro h
      exact hne (hy.symm.trans (congrArg (PompeiuSeries q) (show PompeiuInverse q y = x from h)))
  rw [hasDerivAt_iff_tendsto_slope]
  refine (tendsto_inv_atTop_zero.comp (ht.comp hp)).congr' ?_
  filter_upwards [he.filter_mono nhdsWithin_le_nhds] with y hy
  simp only [Function.comp_apply, slope_def_field, hy, inv_div, hl]

theorem exercise_9_7_10 (hq : PompeiuEnumeration q) :
    ∀ y ∈ PompeiuRationalImage q, HasDerivAt (PompeiuInverse q) 0 y := by
  rintro _ ⟨x, hx, rfl⟩
  have he : range q = Icc (0 : ℝ) 1 ∩ Chapter04.RationalPoints := hq
  obtain ⟨n, rfl⟩ := (show x ∈ range q by rwa [he])
  exact inverseFlat hq ((pompeiuData hq).2.2.2 n)

abbrev PompeiuInverseFlatOnTheRationalImage := @exercise_9_7_10

theorem exercise_9_7_12 (hq : PompeiuEnumeration q) :
    DifferentiableOn ℝ (PompeiuInverse q) (PompeiuInterval q) ∧
      (∀ y ∈ PompeiuInterval q, DifferentiableAt ℝ (PompeiuInverse q) y ∧
        derivWithin (PompeiuInverse q) (PompeiuInterval q) y = deriv (PompeiuInverse q) y) ∧
      ∃ M : ℝ, 0 < M ∧ ∀ y ∈ PompeiuInterval q, deriv (PompeiuInverse q) y ∈ Icc 0 M := by
  obtain ⟨γ, hγ, hd⟩ := (pompeiuData hq).2.2.1
  have hb : ∀ y ∈ PompeiuInterval q, DifferentiableAt ℝ (PompeiuInverse q) y ∧
      deriv (PompeiuInverse q) y ∈ Icc 0 γ⁻¹ := by
    rw [← (exercise_9_7_6 hq).2]
    rintro _ ⟨x, hx, rfl⟩
    rcases hd x hx with ⟨d, hle, hf⟩ | ht
    · obtain ⟨hc, he⟩ := localInverse hq x
      have hf' : HasDerivAt (PompeiuSeries q) d (PompeiuInverse q (PompeiuSeries q x)) := by
        rwa [(exercise_9_7_8 hq).1 x]
      have hp := hγ.trans_le hle
      have hg := hf'.of_local_left_inverse hc hp.ne' he
      refine ⟨hg.differentiableAt, ?_⟩
      rw [hg.deriv]
      exact ⟨(inv_pos.mpr hp).le, inv_anti₀ hγ hle⟩
    · have hg := inverseFlat hq ht
      refine ⟨hg.differentiableAt, ?_⟩
      rw [hg.deriv]
      exact left_mem_Icc.mpr (inv_pos.mpr hγ).le
  refine ⟨fun y hy => (hb y hy).1.differentiableWithinAt, ?_,
    γ⁻¹, inv_pos.mpr hγ, fun y hy => (hb y hy).2⟩
  intro y hy
  exact ⟨(hb y hy).1, (hb y hy).1.derivWithin (uniqueDiffOn_Icc (exercise_9_7_6 hq).1 y hy)⟩

abbrev PompeiuInverseDifferentiableWithBoundedDerivative := @exercise_9_7_12

/-- Each neighborhood of an interior point contains a nontrivial closed
subinterval. The mean value theorem supplies a positive derivative there. -/
private theorem densePositive {a b : ℝ} {g : ℝ → ℝ} (hab : a < b)
    (hm : StrictMonoOn g (Icc a b)) (hd : DifferentiableOn ℝ g (Icc a b)) :
    Icc a b ⊆ closure {y ∈ Icc a b | 0 < deriv g y} := by
  have hi : Ioo a b ⊆ closure {y ∈ Icc a b | 0 < deriv g y} := by
    intro x hx
    apply mem_closure_iff_nhds.mpr
    intro U hU
    obtain ⟨l, r, hlr, hs⟩ := mem_nhds_iff_exists_Ioo_subset.mp
      (inter_mem hU (isOpen_Ioo.mem_nhds hx))
    obtain ⟨u, hlu, hux⟩ := exists_between hlr.1
    have hu : Icc u x ⊆ U ∩ Ioo a b := fun _ hz =>
      hs ⟨hlu.trans_le hz.1, hz.2.trans_lt hlr.2⟩
    have hsub : Icc u x ⊆ Icc a b := (hu.trans inter_subset_right).trans Ioo_subset_Icc_self
    obtain ⟨y, hy, he⟩ := exists_deriv_eq_slope g hux
      (hd.continuousOn.mono hsub) (hd.mono (Ioo_subset_Icc_self.trans hsub))
    have hy' := Ioo_subset_Icc_self hy
    refine ⟨y, (hu hy').1, hsub hy', ?_⟩
    rw [he]
    exact div_pos (sub_pos.mpr (hm (hsub (left_mem_Icc.mpr hux.le)) (Ioo_subset_Icc_self hx) hux))
      (sub_pos.mpr hux)
  simpa only [closure_Ioo hab.ne] using closure_minimal hi isClosed_closure

theorem exercise_9_7_13 (hq : PompeiuEnumeration q) :
    closure {y ∈ PompeiuInterval q | 0 < deriv (PompeiuInverse q) y} = PompeiuInterval q :=
  Subset.antisymm (closure_minimal (fun _ hy => hy.1) isClosed_Icc)
    (densePositive (exercise_9_7_6 hq).1 (exercise_9_7_9 hq).2 (exercise_9_7_12 hq).1)

abbrev PompeiuPositiveDerivativeSetIsDense := @exercise_9_7_13

private theorem discontinuousAtPositive (hq : PompeiuEnumeration q) {y : ℝ}
    (hy : y ∈ PompeiuInterval q) (hp : 0 < deriv (PompeiuInverse q) y) :
    ¬ ContinuousWithinAt (deriv (PompeiuInverse q)) (PompeiuInterval q) y := by
  have hs : PompeiuRationalImage q ⊆ PompeiuInterval q := by
    rw [← exercise_9_7_7 hq]
    exact subset_closure
  have hc : y ∈ closure (PompeiuRationalImage q) := by rwa [exercise_9_7_7 hq]
  intro h
  exact hp.ne' ((h.mono hs).eq_const_of_mem_closure hc
    (fun z hz => (exercise_9_7_10 hq z hz).deriv))

private theorem closure_of_sandwich {S T : Set ℝ} {a b : ℝ}
    (hs : closure S = Icc a b) (hst : S ⊆ T) (ht : T ⊆ Icc a b) : closure T = Icc a b := by
  refine Subset.antisymm (closure_minimal ht isClosed_Icc) ?_
  rw [← hs]
  exact closure_mono hst

theorem exercise_9_7_14 (hq : PompeiuEnumeration q) :
    closure {y ∈ PompeiuInterval q |
      ¬ ContinuousWithinAt (deriv (PompeiuInverse q)) (PompeiuInterval q) y} = PompeiuInterval q :=
  closure_of_sandwich (exercise_9_7_13 hq)
    (fun _ hy => ⟨hy.1, discontinuousAtPositive hq hy.1 hy.2⟩) (fun _ hy => hy.1)

abbrev PompeiuDerivativeDiscontinuitiesAreDense := @exercise_9_7_14

/-- The simultaneous conclusions on the book's domain, with one-sided
endpoint derivatives included. The nonintegrability question is Exercise 9.7.15. -/
theorem p606_l29 (hq : PompeiuEnumeration q) :
    DifferentiableOn ℝ (PompeiuInverse q) (PompeiuInterval q) ∧
      (∃ M : ℝ, 0 < M ∧ ∀ y ∈ PompeiuInterval q,
        |derivWithin (PompeiuInverse q) (PompeiuInterval q) y| ≤ M) ∧
      closure {y ∈ PompeiuInterval q |
        derivWithin (PompeiuInverse q) (PompeiuInterval q) y = 0} = PompeiuInterval q ∧
      closure {y ∈ PompeiuInterval q |
        0 < derivWithin (PompeiuInverse q) (PompeiuInterval q) y ∧
        ¬ ContinuousWithinAt (derivWithin (PompeiuInverse q) (PompeiuInterval q))
          (PompeiuInterval q) y} = PompeiuInterval q := by
  obtain ⟨hd, he, M, hM, hb⟩ := exercise_9_7_12 hq
  refine ⟨hd, ⟨M, hM, ?_⟩, ?_, ?_⟩
  · intro y hy
    rw [(he y hy).2, abs_of_nonneg (hb y hy).1]
    exact (hb y hy).2
  · refine closure_of_sandwich (exercise_9_7_7 hq) ?_ (fun _ hy => hy.1)
    intro y hy
    have hy' : y ∈ PompeiuInterval q := by
      rw [← exercise_9_7_7 hq]
      exact subset_closure hy
    exact ⟨hy', (he y hy').2.trans (exercise_9_7_10 hq y hy).deriv⟩
  · refine closure_of_sandwich (exercise_9_7_13 hq) ?_ (fun _ hy => hy.1)
    intro y hy
    refine ⟨hy.1, ?_, fun hc => discontinuousAtPositive hq hy.1 hy.2
      (hc.congr_of_mem (fun z hz => (he z hz).2.symm) hy.1)⟩
    rw [(he y hy.1).2]
    exact hy.2

abbrev PompeiuBoundedDerivativeWithTwoDenseSets := @p606_l29

theorem p606_l06 :
    ∃ q : ℕ → ℝ, PompeiuEnumeration q ∧
      DifferentiableOn ℝ (PompeiuInverse q) (PompeiuInterval q) ∧
      closure {y ∈ PompeiuInterval q | deriv (PompeiuInverse q) y = 0} = PompeiuInterval q ∧
      closure {y ∈ PompeiuInterval q |
        ¬ ContinuousWithinAt (deriv (PompeiuInverse q)) (PompeiuInterval q) y} =
        PompeiuInterval q := by
  obtain ⟨q, hq⟩ := p606_l19_exists
  refine ⟨q, hq, (p606_l29 hq).1, ?_, exercise_9_7_14 hq⟩
  refine closure_of_sandwich (p606_l29 hq).2.2.1 ?_ (fun _ hy => hy.1)
  intro y hy
  exact ⟨hy.1, ((exercise_9_7_12 hq).2.1 y hy.1).2.symm.trans hy.2⟩

abbrev ExistsPompeiuExample := p606_l06

/-- The forward example from §7.4, restricted to the open interval so the
derivative and its discontinuities are both ordinary, two-sided notions. -/
theorem pompeiuDenseDiscontinuities :
    ∃ (a b : ℝ) (g : ℝ → ℝ), a < b ∧ DifferentiableOn ℝ g (Ioo a b) ∧
      Ioo a b ⊆ closure {x ∈ Ioo a b | ¬ ContinuousAt (deriv g) x} := by
  obtain ⟨q, hq, hd, _, hc⟩ := p606_l06
  refine ⟨PompeiuSeries q 0, PompeiuSeries q 1, PompeiuInverse q,
    (exercise_9_7_6 hq).1, hd.mono Ioo_subset_Icc_self, ?_⟩
  let D := {y ∈ PompeiuInterval q |
    ¬ ContinuousWithinAt (deriv (PompeiuInverse q)) (PompeiuInterval q) y}
  let U := Ioo (PompeiuSeries q 0) (PompeiuSeries q 1)
  have hU : U ⊆ closure D := by
    rw [show closure D = PompeiuInterval q from hc]
    exact Ioo_subset_Icc_self
  have hi : U ⊆ closure (U ∩ D) :=
    (subset_inter Subset.rfl hU).trans isOpen_Ioo.inter_closure
  exact hi.trans (closure_mono fun _ hy => ⟨hy.1, fun h => hy.2.2 h.continuousWithinAt⟩)

abbrev p607_l07 := pompeiuDenseDiscontinuities
abbrev DifferentiableFunctionWithDenseDerivativeDiscontinuities := p607_l07

end

end Bruckner.ElementaryRealAnalysis.Chapter09
