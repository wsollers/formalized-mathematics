import Vasudeva.MetricSpaces.Chapter03.Continuity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc

noncomputable section
namespace Vasudeva.MetricSpaces.Chapter03
open Set Filter Metric Topology Real
variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]
  {A : Set X} {f g : X → Y}

-- 116:6-8 The positive reciprocal cannot be continuously filled in at zero.
theorem p116_l06 : ¬∃ g : ℝ → ℝ, ContinuousOn g (Ici 0) ∧ EqOn g (·⁻¹) (Ioi 0) := by
  rintro ⟨g, regular, agrees⟩
  have finite : Tendsto g (𝓝[>] 0) (𝓝 (g 0)) :=
    (regular 0 self_mem_Ici).mono Ioi_subset_Ici_self
  have grows : Tendsto g (𝓝[>] 0) atTop :=
    tendsto_inv_nhdsGT_zero.congr' agrees.symm.eventuallyEq_nhdsWithin
  exact ((finite.eventually (gt_mem_nhds (lt_add_one (g 0)))).and
    (grows.eventually (eventually_ge_atTop (g 0 + 1)))).exists.elim
      fun _ bounds => bounds.1.not_ge bounds.2
abbrev ReciprocalCannotExtend := p116_l06

-- 116:9-12 Extension over a proper subdomain means agreement with the restriction.
def definition_3_2_1 (A : Set X) (f : A → Y) (g : X → Y) :=
  A ⊂ univ ∧ A.restrict g = f
abbrev ExtendsRestriction := @definition_3_2_1

-- 116:17-32 The equalizer of continuous maps is closed.
theorem theorem_3_2_2 (first : Continuous f) (second : Continuous g) :
    IsClosed {x | f x = g x} := isClosed_eq first second
abbrev ClosedEqualizer := @theorem_3_2_2

-- 116:33-117:3 Dense agreement determines a continuous map.
theorem corollary_3_2_3 (first : Continuous f) (second : Continuous g)
    (dense : Dense {x | f x = g x}) : f = g := by
  funext x
  have member := dense x
  rw [(theorem_3_2_2 first second).closure_eq] at member
  exact member
abbrev DenseUniqueness := @corollary_3_2_3

-- 117:9-14 Every ambient accumulation point is one of any dense subset.
theorem p117_l09 (dense : Dense A) {x : X} (point : AccPt x (𝓟 univ)) :
    AccPt x (𝓟 A) := by
  apply accPt_iff_nhds.mpr
  intro U neighborhood
  obtain ⟨V, inside, opened, center⟩ := _root_.mem_nhds_iff.mp neighborhood
  obtain ⟨y, ⟨within, _⟩, distinct⟩ := accPt_iff_nhds.mp point V (opened.mem_nhds center)
  obtain ⟨z, member, near, different⟩ := dense.exists_mem_open (opened.sdiff isClosed_singleton)
    (show (V \ {x}).Nonempty from ⟨y, within, distinct⟩)
  exact ⟨z, ⟨inside near, member⟩, different⟩
abbrev DenseAccumulation := @p117_l09

-- 117:4-60 Existence and uniqueness by compatible deleted limits on a dense set.
theorem theorem_3_2_4 (dense : Dense A) (f : X → Y) :
    (∃! g, Continuous g ∧ EqOn g f A) ↔
    ∀ x, AccPt x (𝓟 A) → ∃ b, Tendsto f (𝓝[A \ {x}] x) (𝓝 b) ∧ (x ∈ A → b = f x) := by
  constructor
  · rintro ⟨g, ⟨regular, agreement⟩, _⟩ x _
    exact ⟨g x, (regular.continuousWithinAt (x := x) (s := A \ {x})).tendsto.congr'
      (agreement.mono sdiff_subset).eventuallyEq_nhdsWithin, fun member => agreement member⟩
  intro limits
  have regular : ContinuousOn f A := by
    intro x member
    by_cases point : AccPt x (𝓟 A)
    · obtain ⟨b, limit, compatible⟩ := limits x point
      rw [compatible member] at limit
      exact (proposition_3_1_7 f member).1.mpr limit
    exact continuousWithinAt_of_not_accPt point
  have allLimits (x : X) : ∃ b, Tendsto f (𝓝[A] x) (𝓝 b) := by
    by_cases member : x ∈ A
    · exact ⟨f x, regular x member⟩
    have remove : A \ {x} = A := sdiff_singleton_eq_self member
    have point : AccPt x (𝓟 A) := by
      rw [accPt_principal_iff_nhdsWithin, remove]
      exact mem_closure_iff_nhdsWithin_neBot.mp (dense x)
    obtain ⟨b, limit, _⟩ := limits x point
    exact ⟨b, remove ▸ limit⟩
  have agreement : EqOn (extendFrom A f) f A := fun _ member => extendFrom_extends regular _ member
  have extended := continuous_extendFrom dense allLimits
  exact ⟨extendFrom A f, ⟨extended, agreement⟩, fun g data =>
    corollary_3_2_3 data.1 extended (dense.mono fun _ member =>
      (data.2 member).trans (agreement member).symm)⟩
abbrev DenseExtensionCriterion := @theorem_3_2_4

def reciprocalSine (x : ℝ) := sin x⁻¹

lemma oscillatesRight {δ y : ℝ} (positive : 0 < δ) (value : y ∈ Icc (-1 : ℝ) 1) :
    ∃ x ∈ Ioo 0 δ, reciprocalSine x = y := by
  obtain ⟨n, large⟩ := exists_nat_gt ((δ⁻¹ - arcsin y) / (2 * π))
  have angle : δ⁻¹ < arcsin y + n * (2 * π) := by
    linarith [(div_lt_iff₀ (by positivity : 0 < 2 * π)).mp large]
  have nonzero := (inv_pos.mpr positive).trans angle
  refine ⟨(arcsin y + n * (2 * π))⁻¹, ⟨inv_pos.mpr nonzero, ?_⟩, ?_⟩
  · simpa [one_div] using one_div_lt_one_div_of_lt (inv_pos.mpr positive) angle
  · rw [reciprocalSine, inv_inv, sin_add_nat_mul_two_pi, sin_arcsin' value]

-- 118:1-9 Unit tolerance gives a local strict error bound.
theorem equation_3_1 {b : ℝ} (limit : Tendsto reciprocalSine (𝓝[≠] 0) (𝓝 b)) :
    ∃ δ > 0, ∀ x, 0 < |x| → |x| < δ → |reciprocalSine x - b| < 1 := by
  obtain ⟨δ, positive, control⟩ := Metric.tendsto_nhdsWithin_nhds.mp limit 1 one_pos
  refine ⟨δ, positive, ?_⟩
  intro x nonzero close
  rw [← Real.dist_eq]
  apply control
  · exact abs_pos.mp nonzero
  · simpa [Real.dist_eq] using close
abbrev UnitErrorAtZero := @equation_3_1

-- 118:10-18 Unit peaks force a positive putative limit below two.
theorem equation_3_2 {b : ℝ} (limit : Tendsto reciprocalSine (𝓝[≠] 0) (𝓝 b)) :
    b ∈ Ioo 0 2 := by
  obtain ⟨δ, positive, control⟩ := equation_3_1 limit
  obtain ⟨x, ⟨left, right⟩, peak⟩ := oscillatesRight positive (y := 1) (by norm_num)
  have bound := control x (abs_pos.mpr left.ne') (by rwa [abs_of_pos left])
  rw [peak, abs_lt] at bound
  constructor <;> linarith
abbrev PositivePeakConstraint := @equation_3_2

-- 118:19-27 Negative peaks force the opposite sign.
theorem equation_3_3 {b : ℝ} (limit : Tendsto reciprocalSine (𝓝[≠] 0) (𝓝 b)) :
    b ∈ Ioo (-2) 0 := by
  obtain ⟨δ, positive, control⟩ := equation_3_1 limit
  obtain ⟨x, ⟨left, right⟩, peak⟩ := oscillatesRight positive (y := -1) (by norm_num)
  have bound := control x (abs_pos.mpr left.ne') (by rwa [abs_of_pos left])
  rw [peak, abs_lt] at bound
  constructor <;> linarith
abbrev NegativePeakConstraint := @equation_3_3

-- 117:62-118:29 Oscillation rules out a deleted limit and every continuous extension.
theorem example_3_2_5_i : (¬∃ b, Tendsto reciprocalSine (𝓝[≠] 0) (𝓝 b)) ∧
    ¬∃ g, Continuous g ∧ EqOn g reciprocalSine {0}ᶜ := by
  have fails : ¬∃ b, Tendsto reciprocalSine (𝓝[≠] 0) (𝓝 b) := by
    rintro ⟨b, limit⟩
    exact (equation_3_2 limit).1.not_ge (equation_3_3 limit).2.le
  refine ⟨fails, ?_⟩
  rintro ⟨g, regular, agrees⟩
  exact fails ⟨g 0, regular.continuousWithinAt.tendsto.congr' agrees.eventuallyEq_nhdsWithin⟩
abbrev OscillationPreventsExtension := example_3_2_5_i

-- 110:6-11 Intermediate values do not imply continuity, even on the real line.
theorem p110_l06 : ¬ContinuousAt reciprocalSine 0 ∧ ∀ a b : ℝ, a ≤ b →
    uIcc (reciprocalSine a) (reciprocalSine b) ⊆ reciprocalSine '' Icc a b := by
  refine ⟨fun regular => example_3_2_5_i.1 ⟨_, regular.continuousWithinAt⟩, ?_⟩
  intro a b order
  by_cases crosses : (0 : ℝ) ∈ Icc a b
  · intro y between
    have allowed : y ∈ Icc (-1 : ℝ) 1 :=
      ⟨(le_min (neg_one_le_sin _) (neg_one_le_sin _)).trans between.1,
       between.2.trans (max_le (sin_le_one _) (sin_le_one _))⟩
    rcases crosses.2.eq_or_lt with zero | positive
    · subst b
      rcases order.eq_or_lt with rfl | negative
      · simpa [uIcc] using between
      obtain ⟨x, ⟨left, right⟩, attained⟩ := oscillatesRight (neg_pos.mpr negative)
        (y := -y) ⟨by linarith [allowed.2], by linarith [allowed.1]⟩
      exact ⟨-x, ⟨by linarith, by linarith⟩, by simpa [reciprocalSine] using congrArg Neg.neg attained⟩
    obtain ⟨x, ⟨left, right⟩, attained⟩ := oscillatesRight positive allowed
    exact ⟨x, ⟨crosses.1.trans left.le, right.le⟩, attained⟩
  have regular : ContinuousOn reciprocalSine (Icc a b) :=
    continuous_sin.comp_continuousOn (continuousOn_id.inv₀ fun x inside equal =>
      crosses ((show x = 0 from equal) ▸ inside))
  simpa [uIcc_of_le order] using intermediate_value_uIcc (a := a) (b := b)
    (f := reciprocalSine) (by rwa [uIcc_of_le order])
abbrev DiscontinuousDarbouxMap := p110_l06

-- 118:30-41 Sinc fills the removable singularity with one.
theorem example_3_2_5_ii :
    Continuous sinc ∧ sinc 0 = 1 ∧ EqOn sinc (fun x => sin x / x) {0}ᶜ ∧
    Tendsto (fun x => sin x / x) (𝓝[≠] 0) (𝓝 1) := by
  have agrees : EqOn sinc (fun x => sin x / x) {0}ᶜ := fun _ different => sinc_of_ne_zero different
  refine ⟨continuous_sinc, sinc_zero, agrees, ?_⟩
  simpa using (continuous_sinc.continuousWithinAt (x := 0)).tendsto.congr'
    agrees.eventuallyEq_nhdsWithin
abbrev SincExtension := example_3_2_5_ii

end Vasudeva.MetricSpaces.Chapter03
