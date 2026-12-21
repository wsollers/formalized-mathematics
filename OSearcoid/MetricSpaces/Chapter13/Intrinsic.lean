import OSearcoid.MetricSpaces.Chapter13.Stronger
import OSearcoid.MetricSpaces.Chapter12.Minimizers

noncomputable section
namespace OSearcoid.MetricSpaces.Chapter13

open Set Chapter01 Chapter12
open scoped ENNReal
variable {X : Type*} [space : MetricSpace X]

def rectifiablyJoined (X : Type*) [MetricSpace X] :=
  ∀ a b : X, ∃ f : C(unitInterval, X), f 0 = a ∧ f 1 = b ∧ PathLength f ≠ ∞

private theorem pathFinite (joined : rectifiablyJoined X) (a b : X) : pathInfimum a b ≠ ∞ := by
  obtain ⟨f, start, finish, finite⟩ := joined a b
  exact ne_top_of_le_ne_top finite (pathLowerBound start finish)

private theorem reverseBound (a b : X) : pathInfimum a b ≤ pathInfimum b a := by
  refine le_iInf fun f => le_iInf fun start => le_iInf fun finish => ?_
  let reverse : unitInterval → unitInterval := fun t =>
    ⟨1-t.val, sub_nonneg.mpr t.property.2, sub_le_self _ t.property.1⟩
  let reversed : C(unitInterval, X) := ⟨f ∘ reverse, f.continuous.comp (by unfold reverse; fun_prop)⟩
  have atZero : reverse 0 = 1 := Subtype.ext (sub_zero _)
  have atOne : reverse 1 = 0 := Subtype.ext (sub_self _)
  refine (pathLowerBound (f := reversed) ((congrArg f atZero).trans finish)
    ((congrArg f atOne).trans start)).trans ?_
  rw [wholeLength, wholeLength]
  exact eVariationOn.comp_le_of_antitoneOn f reverse
    (fun x _ y _ order => sub_le_sub_left (show x.val ≤ y.val from order) 1)
    (mapsTo_univ _ _)

private def leftClock (t : unitInterval) : unitInterval :=
  ⟨min (2*t.val) 1, le_min (by linarith [t.property.1]) zero_le_one, min_le_right _ _⟩

private def rightClock (t : unitInterval) : unitInterval :=
  ⟨max (2*t.val-1) 0, le_max_right _ _, max_le (by linarith [t.property.2]) zero_le_one⟩

private theorem concatenateBound {a b c : X} {f g : C(unitInterval, X)}
    (first : f 0 = a) (joint : f 1 = b) (next : g 0 = b) (last : g 1 = c) :
    pathInfimum a c ≤ PathLength f + PathLength g := by
  let half : unitInterval := ⟨1/2, by norm_num, by norm_num⟩
  have meet : f (leftClock half) = g (rightClock half) := by
    rw [show leftClock half = 1 by ext; norm_num [half, leftClock],
      show rightClock half = 0 by ext; norm_num [half, rightClock], joint, next]
  let joined : C(unitInterval, X) :=
    ⟨fun t => if t ≤ half then f (leftClock t) else g (rightClock t),
      Continuous.if_le (f.continuous.comp (show Continuous leftClock by unfold leftClock; fun_prop))
        (g.continuous.comp (show Continuous rightClock by unfold rightClock; fun_prop))
        continuous_id continuous_const (fun t equal => by change t = half at equal; subst t; exact meet)⟩
  have left : EqOn joined (f ∘ leftClock) (Icc 0 half) := fun t inside => if_pos inside.2
  have right : EqOn joined (g ∘ rightClock) (Icc half 1) := by
    intro t inside
    rcases inside.1.eq_or_lt with rfl | later
    · exact (if_pos le_rfl).trans meet
    exact if_neg later.not_ge
  have start : joined 0 = a := by
    rw [left (left_mem_Icc.mpr unitInterval.nonneg'), Function.comp_apply,
      show leftClock 0 = 0 by ext; norm_num [leftClock], first]
  have finish : joined 1 = c := by
    rw [right (right_mem_Icc.mpr unitInterval.le_one'), Function.comp_apply,
      show rightClock 1 = 1 by ext; norm_num [rightClock], last]
  refine (pathLowerBound start finish).trans ?_
  change PrefixLength joined 1 ≤ _
  rw [← joinLengths joined (show half ≤ 1 from unitInterval.le_one'), wholeLength f, wholeLength g]
  change eVariationOn joined (Icc 0 half) + _ ≤ _
  rw [eVariationOn.congr left, eVariationOn.congr right]
  exact add_le_add
    (eVariationOn.comp_le_of_monotoneOn f leftClock
      (fun x _ y _ order => min_le_min_right 1 (mul_le_mul_of_nonneg_left
        (show x.val ≤ y.val from order) (by norm_num : (0:ℝ) ≤ 2)))
      (mapsTo_univ _ _))
    (eVariationOn.comp_le_of_monotoneOn g rightClock
      (fun x _ y _ order => max_le_max_right 0 (sub_le_sub_right
        (mul_le_mul_of_nonneg_left (show x.val ≤ y.val from order) (by norm_num : (0:ℝ) ≤ 2)) 1))
      (mapsTo_univ _ _))

private theorem triangleBound (a b c : X) :
    pathInfimum a c ≤ pathInfimum a b + pathInfimum b c := by
  unfold pathInfimum
  simp only [ENNReal.iInf_add]
  simp only [ENNReal.add_iInf]
  exact le_iInf fun f => le_iInf fun first => le_iInf fun joint =>
    le_iInf fun g => le_iInf fun next => le_iInf fun last =>
      concatenateBound (f := f) (g := g) first joint next last

def intrinsicDistance (a b : X) := (pathInfimum a b).toReal

theorem intrinsicDominates (joined : rectifiablyJoined X) (a b : X) :
    dist a b ≤ intrinsicDistance a b := by
  rw [dist_edist]
  exact ENNReal.toReal_mono (pathFinite joined a b) (chordBound a b)

theorem exercise_13_12_metric (joined : rectifiablyJoined X) :
    IsMetric (intrinsicDistance : X → X → ℝ) := by
  refine ⟨fun _ _ => ENNReal.toReal_nonneg, ?_, fun a b =>
    congrArg ENNReal.toReal (le_antisymm (reverseBound a b) (reverseBound b a)), ?_⟩
  · intro a b
    constructor
    · intro zero
      exact dist_eq_zero.mp (le_antisymm ((intrinsicDominates joined a b).trans_eq zero) dist_nonneg)
    rintro rfl
    have zero : pathInfimum a a = 0 := by
      apply nonpos_iff_eq_zero.mp
      refine (pathLowerBound (f := ContinuousMap.const unitInterval a) rfl rfl).trans ?_
      rw [wholeLength]
      exact (eVariationOn.constant_on (by rintro _ ⟨x, _, rfl⟩ _ ⟨y, _, rfl⟩; rfl)).le
    simp [intrinsicDistance, zero]
  intro a b c
  unfold intrinsicDistance
  rw [← ENNReal.toReal_add (pathFinite joined a b) (pathFinite joined b c)]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
    ⟨pathFinite joined a b, pathFinite joined b c⟩) (triangleBound a b c)
abbrev InfimalRectifiablePathLengthIsAMetric := @exercise_13_12_metric

theorem exercise_13_12_stronger (joined : rectifiablyJoined X) :
    LipschitzStronger (exercise_13_12_metric joined).toSpace space :=
  unitComparison (intrinsicDominates joined)
abbrev TheIntrinsicMetricDominatesTheOriginalWithConstantOne := @exercise_13_12_stronger

end OSearcoid.MetricSpaces.Chapter13
