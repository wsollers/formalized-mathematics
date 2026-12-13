import Bruckner.ElementaryRealAnalysis.Chapter13.Metric
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Tactic.Linarith

/-! §13.3.2. The sup distance needs no continuity on the domain of a bounded
map. We keep the functions themselves, not representatives modulo null sets. -/

noncomputable section
namespace Bruckner.ElementaryRealAnalysis.Chapter13

open Set

variable {a b : ℝ} {X : Type*}

abbrev p828_l15 {Y : Type*} (S : Set (X → Y)) := MetricSpace S
abbrev FunctionSpaceMetric := @p828_l15

abbrev p828_l17 (a b : ℝ) := C(Icc a b, ℝ)
abbrev ContinuousIntervalMaps := p828_l17

theorem figure_13_1 (hab : a ≤ b) (f g : ContinuousIntervalMaps a b) :
    ∃ z : Icc a b, dist f g = |f z - g z| ∧
      ∀ t : Icc a b, |f t - g t| ≤ |f z - g z| := by
  have hn : (Set.univ : Set (Icc a b)).Nonempty := ⟨⟨a, le_rfl, hab⟩, mem_univ _⟩
  obtain ⟨z, _, hz⟩ := isCompact_univ.exists_isMaxOn hn
    (f.continuous.dist g.continuous).continuousOn
  have h (t : Icc a b) : dist (f t) (g t) ≤ dist (f z) (g z) := hz (mem_univ t)
  have he : dist f g = dist (f z) (g z) := le_antisymm
    ((ContinuousMap.dist_le dist_nonneg).mpr h) (ContinuousMap.dist_apply_le_dist z)
  exact ⟨z, he.trans (Real.dist_eq _ _), fun t => by simpa only [Real.dist_eq] using h t⟩

abbrev MaximumVerticalSeparationIsAttained := @figure_13_1

theorem example_13_10 (hab : a ≤ b) :
    MetricLaws (dist : ContinuousIntervalMaps a b → ContinuousIntervalMaps a b → ℝ) ∧
      ∀ f g : ContinuousIntervalMaps a b,
        IsGreatest (range fun t => |f t - g t|) (dist f g) := by
  refine ⟨p819_l09, fun f g => ?_⟩
  obtain ⟨z, he, hm⟩ := figure_13_1 hab f g
  rw [he]
  exact ⟨⟨z, rfl⟩, by rintro _ ⟨t, rfl⟩; exact hm t⟩

abbrev ContinuousMaximumMetric := @example_13_10

def p828_l25 (X : Type*) : Set (X → ℝ) := {f | ∃ K : ℝ, ∀ t, |f t| ≤ K}
abbrev BoundedRealMaps := p828_l25

def p828_l29 (f g : ↥(BoundedRealMaps X)) : ℝ :=
  sSup (range fun t => |f.val t - g.val t|)

abbrev BoundedSupDistance := @p828_l29

theorem p828_l29_lub [Nonempty X] (f g : ↥(BoundedRealMaps X)) :
    IsLUB (range fun t => |f.val t - g.val t|) (BoundedSupDistance f g) := by
  obtain ⟨M, hM⟩ := f.property
  obtain ⟨N, hN⟩ := g.property
  refine isLUB_csSup (range_nonempty _) ⟨M + N, ?_⟩
  rintro _ ⟨t, rfl⟩
  exact (abs_sub _ _).trans (add_le_add (hM t) (hN t))

abbrev SupDistanceIsLeastUpperBound := @p828_l29_lub

private theorem supLaws (X : Type*) [Nonempty X] :
    MetricLaws (BoundedSupDistance (X := X)) := by
  let t₀ := Classical.choice (inferInstance : Nonempty X)
  have bound (f g : ↥(BoundedRealMaps X)) (t : X) :
      |f.val t - g.val t| ≤ BoundedSupDistance f g :=
    (p828_l29_lub f g).1 (mem_range_self t)
  have nn (f g : ↥(BoundedRealMaps X)) := (abs_nonneg _).trans (bound f g t₀)
  have swap (f g : ↥(BoundedRealMaps X)) : BoundedSupDistance f g ≤ BoundedSupDistance g f := by
    apply (p828_l29_lub f g).2
    rintro _ ⟨t, rfl⟩
    dsimp only
    rw [abs_sub_comm]
    exact bound g f t
  refine ⟨nn, ?_, fun f g => le_antisymm (swap f g) (swap g f), ?_⟩
  · intro f g
    constructor
    · intro h
      apply Subtype.ext
      funext t
      exact sub_eq_zero.mp (abs_eq_zero.mp
        (le_antisymm ((bound f g t).trans_eq h) (abs_nonneg _)))
    · intro he
      subst g
      refine le_antisymm ((p828_l29_lub f f).2 ?_) (nn _ _)
      rintro _ ⟨t, rfl⟩
      simp
  · intro f g h
    apply (p828_l29_lub f g).2
    rintro _ ⟨t, rfl⟩
    exact (abs_sub_le _ (h.val t) _).trans (add_le_add (bound f h t) (bound h g t))

theorem example_13_11 (hab : a ≤ b) :
    MetricLaws (BoundedSupDistance (X := Icc a b)) := by
  letI : Nonempty (Icc a b) := ⟨⟨a, le_rfl, hab⟩⟩
  exact supLaws _

abbrev BoundedIntervalSupMetric := @example_13_11

theorem p828_l28 :
    ∃ f g : ↥(BoundedRealMaps (Icc (0 : ℝ) 1)),
      ∀ z, |f.val z - g.val z| < BoundedSupDistance f g := by
  let F (x : Icc (0 : ℝ) 1) : ℝ := if x.val = 1 then 0 else x.val
  have hF (x) : 0 ≤ F x ∧ F x < 1 := by
    unfold F
    split
    · exact ⟨le_rfl, zero_lt_one⟩
    · exact ⟨x.property.1, lt_of_le_of_ne x.property.2 (by assumption)⟩
  let f : ↥(BoundedRealMaps (Icc (0 : ℝ) 1)) :=
    ⟨F, 1, fun x => (abs_of_nonneg (hF x).1).trans_le (hF x).2.le⟩
  let g : ↥(BoundedRealMaps (Icc (0 : ℝ) 1)) := ⟨fun _ => 0, 0, by simp⟩
  letI : Nonempty (Icc (0 : ℝ) 1) := ⟨⟨0, le_rfl, zero_le_one⟩⟩
  refine ⟨f, g, fun z => ?_⟩
  obtain ⟨y, hy, hy'⟩ := exists_between (hF z).2
  let t : Icc (0 : ℝ) 1 := ⟨y, (hF z).1.trans hy.le, hy'.le⟩
  refine lt_of_lt_of_le ?_ ((p828_l29_lub f g).1 (mem_range_self t))
  change |F z - 0| < |F t - 0|
  rw [sub_zero, sub_zero, abs_of_nonneg (hF z).1, abs_of_nonneg (hF t).1]
  exact hy.trans_eq (show y = F t by change y = (if y = 1 then 0 else y); rw [if_neg hy'.ne])

abbrev BoundedVerticalSupremumNeedNotBeAttained := p828_l28

def p829_l16 (f : ContinuousIntervalMaps a b) : ↥(BoundedRealMaps (Icc a b)) := by
  refine ⟨fun t => f t, ?_⟩
  obtain ⟨M, hM⟩ := (isCompact_range f.continuous.abs).bddAbove
  exact ⟨M, fun x => hM (mem_range_self x)⟩

abbrev IncludeContinuousInBounded := @p829_l16

theorem p829_l10 (hab : a ≤ b) :
    Function.Injective (IncludeContinuousInBounded (a := a) (b := b)) ∧
      ∀ f g : ContinuousIntervalMaps a b,
        BoundedSupDistance (IncludeContinuousInBounded f) (IncludeContinuousInBounded g) =
          dist f g := by
  letI : Nonempty (Icc a b) := ⟨⟨a, le_rfl, hab⟩⟩
  refine ⟨fun f g h => ContinuousMap.ext fun t => congrFun (congrArg Subtype.val h) t,
    fun f g => ?_⟩
  exact (p828_l29_lub (p829_l16 f) (p829_l16 g)).unique
    (((example_13_10 hab).2 f g).isLUB)

abbrev ContinuousInclusionPreservesDistance := @p829_l10

abbrev definition_13_12 [MetricSpace X] (A : Set X) : MetricSpace A := inferInstance
abbrev MetricSubspace := @definition_13_12

theorem p829_l22 [MetricSpace X] (A : Set X) (x y : A) :
    @dist A (definition_13_12 A).toDist x y = dist (x : X) (y : X) := rfl

abbrev SubspaceDistanceIsRestrictedDistance := @p829_l22

theorem example_13_13 (A : Set ℝ) (hA : A.Nonempty) :
    Nonempty A ∧ MetricLaws (dist : A → A → ℝ) ∧
      ∀ x y : A, dist x y = |x.val - y.val| :=
  ⟨hA.to_subtype, p819_l09, fun x y => (p829_l22 A x y).trans (Real.dist_eq _ _)⟩

abbrev RealSubsetsWithOrdinaryDistance := example_13_13

theorem exercise_13_3_7 : MetricLaws (BoundedSupDistance (X := ℝ)) :=
  supLaws ℝ

abbrev BoundedRealLineSupMetric := exercise_13_3_7

theorem note_294 (S : Set (ℝ → ℝ)) :
    (∃ i : S → ↥(BoundedRealMaps ℝ), Function.Injective i ∧
      (∀ f, (i f).val = f.val) ∧ MetricLaws (fun f g => BoundedSupDistance (i f) (i g))) ↔
      S ⊆ BoundedRealMaps ℝ := by
  constructor
  · rintro ⟨i, _, hi, _⟩ f hf
    have he : (i ⟨f, hf⟩).val = f := hi ⟨f, hf⟩
    exact he ▸ (i ⟨f, hf⟩).property
  · intro h
    let i (f : S) : ↥(BoundedRealMaps ℝ) := ⟨f.val, h f.property⟩
    have hi : Function.Injective i := fun _ _ he => Subtype.ext (congrArg (fun b : ↥(BoundedRealMaps ℝ) => b.val) he)
    obtain ⟨hn, he, hs, ht⟩ := exercise_13_3_7
    exact ⟨i, hi, fun _ => rfl, fun _ _ => hn _ _,
      fun f g => (he (i f) (i g)).trans hi.eq_iff, fun _ _ => hs _ _, fun _ _ _ => ht _ _ _⟩

abbrev BoundednessExactlyAllowsTheInheritedMetric := note_294

theorem exercise_13_3_7_A : {f : ℝ → ℝ | ∃ c, ∀ t, f t = c} ⊆ BoundedRealMaps ℝ := by
  rintro f ⟨c, hc⟩
  exact ⟨|c|, fun t => (congrArg abs (hc t)).le⟩

abbrev ConstantsFormASubspace := exercise_13_3_7_A

private theorem identityNotBounded : (fun t : ℝ => t) ∉ BoundedRealMaps ℝ := by
  rintro ⟨M, hM⟩
  have h := (le_abs_self (M + 1)).trans (hM (M + 1))
  linarith

theorem exercise_13_3_7_P :
    ¬ {f : ℝ → ℝ | ∃ p : Polynomial ℝ, ∀ t, f t = p.eval t} ⊆ BoundedRealMaps ℝ :=
  fun h => identityNotBounded (h ⟨Polynomial.X, fun t => (Polynomial.eval_X (x := t)).symm⟩)

abbrev PolynomialsDoNotFormASubspace := exercise_13_3_7_P

theorem exercise_13_3_7_C :
    ¬ {f : ℝ → ℝ | Continuous f} ⊆ BoundedRealMaps ℝ :=
  fun h => identityNotBounded (h continuous_id)

abbrev AllContinuousFunctionsDoNotFormASubspace := exercise_13_3_7_C

theorem exercise_13_3_7_S :
    {f : ℝ → ℝ | ∃ (a b : ℝ) (n : ℕ), ∀ t,
      f t = a * Real.sin (((n : ℝ) + 1) * t) + b * Real.cos (((n : ℝ) + 1) * t)} ⊆
      BoundedRealMaps ℝ := by
  rintro f ⟨a, b, n, hf⟩
  refine ⟨|a| + |b|, fun t => ?_⟩
  rw [hf]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)
  · rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)

abbrev SineCosinePairsFormASubspace := exercise_13_3_7_S

end Bruckner.ElementaryRealAnalysis.Chapter13
