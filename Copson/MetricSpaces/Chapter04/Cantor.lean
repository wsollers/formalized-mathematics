import Copson.MetricSpaces.Chapter04.Sequences
import Mathlib.Topology.Instances.ENNReal.Lemmas

noncomputable section
open Metric Filter Set Topology
open scoped ENNReal
namespace Copson.MetricSpaces.Chapter04
open Chapter02

variable {X : Type*} [MetricSpace X] {sets : ℕ → Set X} {centers : ℕ → X} {radii : ℕ → ℝ}

abbrev p055_l20 (center : X) (radius : ℝ) := closedBall center radius
abbrev ClosedSphere := @p055_l20

def p055_l22 (centers : ℕ → X) (radii : ℕ → ℝ) : Prop :=
  (∀ n, 0 < radii n) ∧ ∀ n,
    closedBall (centers (n + 1)) (radii (n + 1)) ⊂ closedBall (centers n) (radii n)
abbrev StrictNest (centers : ℕ → X) (radii : ℕ → ℝ) := p055_l22 centers radii

lemma selectionCauchy (nested : Antitone sets)
    (shrinks : Tendsto (fun n => Diameter (sets n)) atTop (𝓝 0))
    {points : ℕ → X} (inside : ∀ n, points n ∈ sets n) : CauchySeq points := by
  apply Metric.cauchySeq_iff.mpr
  intro ε positive
  obtain ⟨start, small⟩ := eventually_atTop.mp
    (shrinks.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr positive)))
  exact ⟨start, fun m lateM n lateN => edist_lt_ofReal.mp
    ((edist_le_ediam_of_mem (nested lateM (inside m)) (nested lateN (inside n))).trans_lt
      (small start le_rfl))⟩

theorem p055_l27 (nest : StrictNest centers radii)
    (shrinks : Tendsto (fun n => Diameter (closedBall (centers n) (radii n))) atTop (𝓝 0)) :
    Tendsto radii atTop (𝓝 0) ∧ CauchySeq centers := by
  refine ⟨?_, selectionCauchy (antitone_nat_of_succ_le fun n => (nest.2 n).1) shrinks
    (fun n => mem_closedBall_self (nest.1 n).le)⟩
  apply (tendsto_add_atTop_iff_nat 1).mp
  refine Metric.tendsto_nhds.mpr fun ε positive => ?_
  filter_upwards [shrinks.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr positive))]
    with n small
  obtain ⟨point, before, outside⟩ := Set.exists_of_ssubset (nest.2 n)
  have near := edist_lt_ofReal.mp ((edist_le_ediam_of_mem before
    ((nest.2 n).1 (mem_closedBall_self (nest.1 (n + 1)).le))).trans_lt small)
  rw [Real.dist_eq, sub_zero, abs_of_pos (nest.1 _)]
  exact (lt_of_not_ge (mt mem_closedBall.mpr outside)).trans near
abbrev StrictNestCentersAndRadii := @p055_l27

theorem p056_l23 [CompleteSpace X] (closed : ∀ n, IsClosed (sets n))
    (inhabited : ∀ n, (sets n).Nonempty) (nested : Antitone sets)
    (shrinks : Tendsto (fun n => Diameter (sets n)) atTop (𝓝 0)) :
    ∃ point, (⋂ n, sets n) = {point} := by
  choose points inside using inhabited
  obtain ⟨point, converges⟩ := cauchySeq_tendsto_of_complete (selectionCauchy nested shrinks inside)
  have belongs (n : ℕ) : point ∈ sets n :=
    (closed n).mem_of_tendsto converges ((eventually_ge_atTop n).mono fun m later =>
      nested later (inside m))
  refine ⟨point, Subset.antisymm (fun other member => ?_)
    (singleton_subset_iff.mpr (mem_iInter.mpr belongs))⟩
  apply edist_eq_zero.mp
  exact nonpos_iff_eq_zero.mp (ge_of_tendsto' shrinks fun n =>
    edist_le_ediam_of_mem (mem_iInter.mp member n) (belongs n))
abbrev CantorClosedIntersection := @p056_l23

theorem p056_l02 [CompleteSpace X] (nest : StrictNest centers radii)
    (shrinks : Tendsto (fun n => Diameter (closedBall (centers n) (radii n))) atTop (𝓝 0)) :
    ∃ point, (⋂ n, closedBall (centers n) (radii n)) = {point} :=
  p056_l23 (fun _ => isClosed_closedBall)
    (fun n => ⟨_, mem_closedBall_self (nest.1 n).le⟩)
    (antitone_nat_of_succ_le fun n => (nest.2 n).1) shrinks
abbrev SingletonBallIntersection := @p056_l02

def dyadicRadius (n : ℕ) : ℝ := (1 / 2 : ℝ) ^ (n + 1)

lemma radiusPositive (n : ℕ) : 0 < dyadicRadius n := by unfold dyadicRadius; positivity

lemma radiusVanishes : Tendsto dyadicRadius atTop (𝓝 0) :=
  (tendsto_add_atTop_iff_nat 1).mpr
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))

lemma diameterVanishes (centers : ℕ → X) (shrinks : Tendsto radii atTop (𝓝 0)) :
    Tendsto (fun n => Diameter (closedBall (centers n) (radii n))) atTop (𝓝 0) := by
  have upper : Tendsto (fun n => ENNReal.ofReal (radii n + radii n)) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal (shrinks.add shrinks)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds upper
    (fun _ => bot_le) (fun n => ediam_le_of_forall_dist_le ?_)
  intro x hx y hy
  exact (dist_triangle_right x y (centers n)).trans (add_le_add hx hy)

theorem p056_l06 {terms : ℕ → X} (cauchy : CauchySeq terms) :
    ∃ indices : ℕ → ℕ, StrictMono indices ∧
      (∀ n, ∀ m > indices n, dist (terms m) (terms (indices n)) < dyadicRadius (n + 1)) ∧
      ∀ n, closedBall (terms (indices (n + 1))) (dyadicRadius (n + 1)) ⊆
        ball (terms (indices n)) (dyadicRadius n) := by
  obtain ⟨indices, increasing, control⟩ := Metric.exists_subseq_bounded_of_cauchySeq
    terms cauchy (fun n => dyadicRadius (n + 1)) (fun _ => radiusPositive _)
  refine ⟨indices, increasing, fun n m later => control n m later.le, fun n point member => ?_⟩
  have half : dyadicRadius (n + 1) = dyadicRadius n / 2 := by
    unfold dyadicRadius
    rw [pow_succ]
    ring
  apply mem_ball.mpr
  apply lt_of_le_of_lt (dist_triangle point (terms (indices (n + 1))) _)
  linarith [mem_closedBall.mp member, control n _ (increasing (Nat.lt_succ_self n)).le]
abbrev DyadicCauchyBallSelection := @p056_l06

theorem p056_l15_counterexample :
    ∃ terms : ℕ → Ioo (0 : ℝ) (1 / 8), CauchySeq terms ∧
      (¬∃ limit, Tendsto terms atTop (𝓝 limit)) ∧
      ∃ indices : ℕ → ℕ, StrictMono indices ∧
        (∀ n, ∀ m > indices n, dist (terms m) (terms (indices n)) < dyadicRadius (n + 1)) ∧
        (∀ n, closedBall (terms (indices (n + 1))) (dyadicRadius (n + 1)) ⊆
          ball (terms (indices n)) (dyadicRadius n)) ∧
        ¬StrictNest (terms ∘ indices) dyadicRadius := by
  let terms : ℕ → Ioo (0 : ℝ) (1 / 8) := fun n =>
    ⟨(interiorReciprocal n).val / 8, by
      constructor <;> linarith [(interiorReciprocal n).property.1,
        (interiorReciprocal n).property.2]⟩
  have ambient : Tendsto (Subtype.val ∘ interiorReciprocal) atTop (𝓝 (0 : ℝ)) :=
    (tendsto_add_atTop_iff_nat 1).mpr tendsto_one_div_add_atTop_nhds_zero_nat
  have tends : Tendsto (Subtype.val ∘ terms) atTop (𝓝 (0 : ℝ)) := by
    simpa only [Function.comp_def, terms, zero_div] using ambient.div_const 8
  have cauchy := (isometryCauchy isometry_subtype_coe terms).mp tends.cauchySeq
  obtain ⟨indices, increasing, control, nested⟩ := p056_l06 cauchy
  refine ⟨terms, cauchy, ?_, indices, increasing, control, nested, fun nest => (nest.2 0).2 ?_⟩
  · rintro ⟨limit, converges⟩
    exact limit.property.1.ne (tendsto_nhds_unique tends
      (continuous_subtype_val.continuousAt.tendsto.comp converges))
  · intro point _
    let center := terms (indices 1)
    change dist point center ≤ dyadicRadius 1
    rw [Subtype.dist_eq, Real.dist_eq, abs_le]
    norm_num [dyadicRadius]
    constructor <;> linarith [point.property.1, point.property.2, center.property.1, center.property.2]
abbrev DyadicBallsMayRepeat := p056_l15_counterexample

def cantorCondition (X : Type*) [MetricSpace X] : Prop :=
  ∀ (centers : ℕ → X) (radii : ℕ → ℝ), StrictNest centers radii →
    Tendsto (fun n => Diameter (closedBall (centers n) (radii n))) atTop (𝓝 0) →
      (⋂ n, closedBall (centers n) (radii n)).Nonempty

-- Nested by `⊆` only because of Errata Copson-016.
theorem p056_l15_corrected (intersection : cantorCondition X)
    (positive : ∀ n, 0 < radii n)
    (nested : Antitone fun n => closedBall (centers n) (radii n))
    (shrinks : Tendsto radii atTop (𝓝 0)) :
    (⋂ n, closedBall (centers n) (radii n)).Nonempty := by
  let family := fun n => closedBall (centers n) (radii n)
  by_cases descends : ∀ n, ∃ m > n, ¬family n ⊆ family m
  · choose next later strict using descends
    let indices : ℕ → ℕ := Nat.rec (motive := fun _ => ℕ) 0 (fun _ previous => next previous)
    have increasing : StrictMono indices := strictMono_nat_of_lt_succ fun n => later (indices n)
    have nest : StrictNest (centers ∘ indices) (radii ∘ indices) :=
      ⟨fun n => positive _, fun n => ⟨nested (increasing (Nat.lt_succ_self n)).le,
        strict (indices n)⟩⟩
    obtain ⟨point, inside⟩ := intersection _ _ nest
      (diameterVanishes _ (shrinks.comp increasing.tendsto_atTop))
    exact ⟨point, mem_iInter.mpr fun n => nested (increasing.id_le n) (mem_iInter.mp inside n)⟩
  · push Not at descends
    obtain ⟨start, stable⟩ := descends
    have inside : centers start ∈ family start := mem_closedBall_self (positive _).le
    refine ⟨centers start, mem_iInter.mpr fun n => ?_⟩
    rcases le_or_gt n start with early | late
    · exact nested early inside
    · exact stable n late inside
abbrev StrictSubnestOrConstantTail := @p056_l15_corrected

theorem p055_l17 (X : Type*) [MetricSpace X] : CompleteSpace X ↔ cantorCondition X := by
  constructor
  · intro complete centers radii nest shrinks
    obtain ⟨point, same⟩ := p056_l02 nest shrinks
    rw [same]
    exact singleton_nonempty _
  · intro intersection
    apply Metric.complete_of_cauchySeq_tendsto
    intro terms cauchy
    obtain ⟨indices, increasing, _, inside⟩ := p056_l06 cauchy
    obtain ⟨point, member⟩ := p056_l15_corrected (centers := terms ∘ indices)
      intersection radiusPositive
      (antitone_nat_of_succ_le fun n => (inside n).trans ball_subset_closedBall) radiusVanishes
    refine ⟨point, p055_l04 cauchy increasing (tendsto_iff_dist_tendsto_zero.mpr ?_)⟩
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds radiusVanishes
      (fun _ => dist_nonneg) fun n => ?_
    rw [dist_comm]
    exact mem_iInter.mp member n
abbrev CompleteIffStrictBallIntersection := p055_l17

end Copson.MetricSpaces.Chapter04
