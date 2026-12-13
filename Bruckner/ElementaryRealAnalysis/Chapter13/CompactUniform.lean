import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.UniformSpace.Dini
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! §13.12.2, PDF 909–911. The first natural index denotes the first
term, including the first image in Exercise 13.12.20. Where existence
requires a point, `Nonempty` is the convention of Definition 13.6. -/

noncomputable section
namespace Bruckner.ElementaryRealAnalysis.Chapter13

open Set Filter
open scoped Topology NNReal

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y] {f : X → Y}

section Interval

variable {a b : ℝ} {g : ℝ → ℝ}

theorem p909_l10 (hg : ContinuousOn g (Icc a b)) :
    UniformContinuousOn g (Icc a b) :=
  isCompact_Icc.uniformContinuousOn_of_continuous hg

abbrev UniformContinuityOnClosedRealIntervals := @p909_l10

theorem p909_l11 (hg : ContinuousOn g (Icc a b)) :
    Bornology.IsBounded (g '' Icc a b) :=
  (isCompact_Icc.image_of_continuousOn hg).isBounded

abbrev BoundedImageOfClosedRealIntervals := @p909_l11

theorem p909_l12 (hab : a ≤ b) (hg : ContinuousOn g (Icc a b)) :
    (∃ x ∈ Icc a b, IsMaxOn g (Icc a b) x) ∧
      (∃ x ∈ Icc a b, IsMinOn g (Icc a b) x) :=
  ⟨isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab) hg,
    isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hab) hg⟩

abbrev BothExtremaOnClosedRealIntervals := @p909_l12

theorem p909_l24 (hab : a ≤ b) (hg : ContinuousOn g (Icc a b)) :
    IsCompact (g '' Icc a b) ∧
      g '' Icc a b = Icc (sInf (g '' Icc a b)) (sSup (g '' Icc a b)) :=
  ⟨isCompact_Icc.image_of_continuousOn hg, hg.image_Icc hab⟩

abbrev ContinuousRealIntervalImageIsACompactInterval := @p909_l24

end Interval

abbrev definition_13_91 (g : X → Y) := UniformContinuous g
abbrev MetricUniformContinuity := @definition_13_91

theorem definition_13_91_iff (g : X → Y) :
    UniformContinuous g ↔ ∀ ε > 0, ∃ δ > 0, ∀ ⦃x y : X⦄,
      dist x y < δ → dist (g x) (g y) < ε :=
  Metric.uniformContinuous_iff

abbrev MetricUniformContinuityEpsilonDelta := @definition_13_91_iff

theorem p909_l18 {S : Set X} (hs : IsCompact S) (hf : ContinuousOn f S) :
    UniformContinuousOn f S :=
  hs.uniformContinuousOn_of_continuous hf

abbrev UniformContinuityOnCompactMetricSubsets := @p909_l18

theorem theorem_13_92 [CompactSpace X] (hf : Continuous f) : UniformContinuous f :=
  CompactSpace.uniformContinuous_of_continuous hf

abbrev UniformContinuityOnCompactMetricSpaces := @theorem_13_92

theorem theorem_13_93 [CompactSpace X] (hf : Continuous f) : IsCompact (range f) :=
  isCompact_range hf

abbrev ContinuousRangeOfCompactMetricSpace := @theorem_13_93

theorem p909_l13 [CompactSpace X] [Nonempty X] (hf : Continuous f) :
    UniformContinuous f ∧ Bornology.IsBounded (range f) ∧
      ∀ g : Y → ℝ, Continuous g →
        (∃ y ∈ range f, IsMaxOn g (range f) y) ∧
        (∃ y ∈ range f, IsMinOn g (range f) y) := by
  have hc := theorem_13_93 hf
  exact ⟨theorem_13_92 hf, hc.isBounded, fun g hg =>
    ⟨hc.exists_isMaxOn (range_nonempty f) hg.continuousOn,
      hc.exists_isMinOn (range_nonempty f) hg.continuousOn⟩⟩

abbrev CompactDomainAnaloguesForMetricValuedMaps := @p909_l13

theorem exercise_13_12_12 (hd : ∀ x y : X, x ≠ y → dist x y = 1) (g : X → Y) :
    Continuous g ∧ UniformContinuous g := by
  have hu : UniformContinuous g := by
    refine Metric.uniformContinuous_iff.mpr fun ε hε => ⟨1, zero_lt_one, ?_⟩
    intro x y hxy
    have h : x = y := by
      by_contra h
      exact hxy.ne (hd x y h)
    rw [h, dist_self]
    exact hε
  exact ⟨hu.continuous, hu⟩

abbrev EveryMapFromTheDiscreteMetricIsUniformlyContinuous := @exercise_13_12_12

theorem exercise_13_12_13 :
    (∀ x y : ↥({0, 1} : Set ℝ), x ≠ y → dist x y = 1) ∧
      ∃ g : ℝ → ↥({0, 1} : Set ℝ), ¬ Continuous g ∧ ¬ UniformContinuous g := by
  have hd : ∀ x y : ↥({0, 1} : Set ℝ), x ≠ y → dist x y = 1 := by
    rintro ⟨x, hx⟩ ⟨y, hy⟩ h
    change dist x y = 1
    have hne : x ≠ y := fun he => h (Subtype.ext he)
    clear h
    simp only [mem_insert_iff, mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact (hne rfl).elim
    · norm_num [Real.dist_eq]
    · norm_num [Real.dist_eq]
    · exact (hne rfl).elim
  let a : ↥({0, 1} : Set ℝ) := ⟨0, by simp⟩
  let b : ↥({0, 1} : Set ℝ) := ⟨1, by simp⟩
  let g : ℝ → ↥({0, 1} : Set ℝ) := fun x => if x = 0 then a else b
  have hba : b ≠ a := fun he => (one_ne_zero : (1 : ℝ) ≠ 0) (congrArg Subtype.val he)
  have hn : ¬ Continuous g := by
    intro hg
    obtain ⟨δ, hδ, h⟩ := Metric.continuousAt_iff.mp (hg.continuousAt (x := 0)) 1 zero_lt_one
    have hd' : dist (δ / 2) (0 : ℝ) < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ)]
      exact half_lt_self hδ
    have hh := h hd'
    have h₁ : g (δ / 2) = b := if_neg (half_pos hδ).ne'
    have h₀ : g 0 = a := if_pos rfl
    rw [h₁, h₀, hd b a hba] at hh
    exact lt_irrefl _ hh
  exact ⟨hd, g, hn, fun hu => hn hu.continuous⟩

abbrev DiscreteTargetDoesNotGuaranteeContinuity := exercise_13_12_13

theorem exercise_13_12_14 {K : ℝ≥0} {g : X → X} (hg : ContractingWith K g) :
    UniformContinuous g :=
  hg.toLipschitzWith.uniformContinuous

abbrev ContractionsAreUniformlyContinuous := @exercise_13_12_14

theorem exercise_13_12_15 {A : Set X} (hA : A.Nonempty) :
    (∀ x : X, IsGLB ((dist x) '' A) (Metric.infDist x A)) ∧
      Continuous (fun x => Metric.infDist x A) ∧
      UniformContinuous (fun x => Metric.infDist x A) :=
  ⟨fun _ => Metric.isGLB_infDist hA, Metric.continuous_infDist_pt A,
    Metric.uniformContinuous_infDist_pt A⟩

abbrev UniformContinuityOfDistanceToANonemptySet := @exercise_13_12_15

theorem exercise_13_12_16 (hf : UniformContinuous f) {u : ℕ → X} (hu : CauchySeq u) :
    CauchySeq (f ∘ u) :=
  hf.comp_cauchySeq hu

abbrev UniformlyContinuousMapsPreserveCauchySequences := @exercise_13_12_16

theorem exercise_13_12_16_counterexample :
    ∃ (g : Ioi (0 : ℝ) → ℝ) (u : ℕ → Ioi (0 : ℝ)),
      Continuous g ∧ CauchySeq u ∧ ¬ CauchySeq (g ∘ u) := by
  let g : Ioi (0 : ℝ) → ℝ := fun x => (x : ℝ)⁻¹
  let u : ℕ → Ioi (0 : ℝ) := fun n => ⟨1 / ((n : ℝ) + 1), by
    rw [mem_Ioi]
    positivity⟩
  have hg : Continuous g := continuous_subtype_val.inv₀ (fun x => ne_of_gt x.property)
  have hu : CauchySeq (fun n => (u n : ℝ)) :=
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).cauchySeq
  have hu' : CauchySeq u := Metric.cauchySeq_iff.mpr ((Metric.cauchySeq_iff (u := fun n => (u n : ℝ))).mp hu)
  refine ⟨g, u, hg, hu', ?_⟩
  intro hc
  have he (n : ℕ) : (g ∘ u) n = (n : ℝ) + 1 := by simp [g, u, one_div]
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hc 1 zero_lt_one
  have h := hN (N + 1) (Nat.le_succ N) N le_rfl
  rw [he, he, Real.dist_eq, Nat.cast_succ, add_sub_cancel_left, abs_one] at h
  exact lt_irrefl _ h

abbrev ReciprocalDestroysACauchySequenceOnTheOpenRay := exercise_13_12_16_counterexample

theorem exercise_13_12_17 [CompactSpace X] (hf : Continuous f) : UniformContinuous f :=
  theorem_13_92 hf

abbrev HeineCantorForMetricSpaces := @exercise_13_12_17

theorem exercise_13_12_18 [CompactSpace X] (hf : Continuous f) : IsCompact (range f) :=
  theorem_13_93 hf

abbrev CompactnessOfTheFullImage := @exercise_13_12_18

theorem exercise_13_12_19 [CompactSpace X] (hf : Continuous f) (hb : Function.Bijective f) :
    IsHomeomorph f :=
  isHomeomorph_iff_continuous_bijective.mpr ⟨hf, hb⟩

abbrev ContinuousBijectionFromCompactMetricSpaceIsHomeomorphism := @exercise_13_12_19

def p910_l17 (g : X → X) : ℕ → Set X
  | 0 => range g
  | n + 1 => g '' p910_l17 g n

abbrev SuccessiveFullImages := @p910_l17

def p910_l19 (g : X → X) : Set X := ⋂ n, p910_l17 g n

abbrev IntersectionOfSuccessiveFullImages := @p910_l19

theorem exercise_13_12_20 [CompactSpace X] [Nonempty X] {g : X → X} (hg : Continuous g) :
    (p910_l19 g).Nonempty ∧ IsCompact (p910_l19 g) ∧ g '' p910_l19 g = p910_l19 g := by
  let A := p910_l17 g
  have hsub : ∀ n : ℕ, A (n + 1) ⊆ A n := by
    intro n
    induction n with
    | zero =>
      rintro _ ⟨x, _, rfl⟩
      exact mem_range_self x
    | succ n ih => exact image_mono ih
  have hne : ∀ n, (A n).Nonempty := by
    intro n
    induction n with
    | zero => exact range_nonempty g
    | succ n ih => exact ih.image g
  have hc : ∀ n, IsCompact (A n) := by
    intro n
    induction n with
    | zero => exact isCompact_range hg
    | succ n ih => exact ih.image hg
  have hcl (n : ℕ) := (hc n).isClosed
  change (⋂ n, A n).Nonempty ∧ IsCompact (⋂ n, A n) ∧ g '' (⋂ n, A n) = ⋂ n, A n
  refine ⟨IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed A hsub hne
    (hc 0) hcl, (isClosed_iInter hcl).isCompact, Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact mem_iInter.mpr fun n => hsub n (mem_image_of_mem g (mem_iInter.mp hx n))
  · intro y hy
    -- The lift of y may vary with n, so intersect the compact fibers.
    let B := fun n => A n ∩ g ⁻¹' {y}
    have hBsub (n : ℕ) : B (n + 1) ⊆ B n := fun _ hx => ⟨hsub n hx.1, hx.2⟩
    have hBne (n : ℕ) : (B n).Nonempty := by
      have hy' : y ∈ g '' A n := mem_iInter.mp hy (n + 1)
      obtain ⟨x, hx, he⟩ := hy'
      exact ⟨x, hx, he⟩
    have hBcl (n : ℕ) : IsClosed (B n) := (hcl n).inter (isClosed_singleton.preimage hg)
    obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      B hBsub hBne (hBcl 0).isCompact hBcl
    exact ⟨x, mem_iInter.mpr fun n => (mem_iInter.mp hx n).1, (mem_iInter.mp hx 0).2⟩

abbrev CompactInvariantCoreOfAContinuousSelfMap := @exercise_13_12_20

theorem exercise_13_12_22 [CompactSpace X] {F : ℕ → X → ℝ} {g : X → ℝ}
    (hc : ∀ n, Continuous (F n)) (hd : ∀ x n, F (n + 1) x ≤ F n x)
    (hp : ∀ x, Tendsto (fun n => F n x) atTop (𝓝 (g x))) (hg : Continuous g) :
    TendstoUniformly F g atTop :=
  Antitone.tendstoUniformly_of_forall_tendsto hc
    (antitone_nat_of_succ_le fun n x => hd x n) hg hp

abbrev DiniForDecreasingSequencesOnCompactMetricSpaces := @exercise_13_12_22

end Bruckner.ElementaryRealAnalysis.Chapter13
