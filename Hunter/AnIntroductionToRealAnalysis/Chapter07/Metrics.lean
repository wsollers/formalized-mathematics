import Hunter.AnIntroductionToRealAnalysis.Chapter05.ContinuousSpace
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.FinCases

noncomputable section
namespace Hunter.AnIntroductionToRealAnalysis.Chapter07

open Set
open scoped ENNReal

variable {X : Type*}

theorem definition_7_1_counterexample :
    ∃ x y z : ℝ, dist x z + dist z x < dist x y :=
  ⟨0, 1, 0, by norm_num [Real.dist_eq]⟩

abbrev RepeatedEndpointFails := definition_7_1_counterexample

def definition_7_1_corrected (d : X → X → ℝ) : Prop :=
  (∀ x y, 0 ≤ d x y ∧ (d x y = 0 ↔ x = y)) ∧
  (∀ x y, d x y = d y x) ∧
  ∀ x z y, d x y ≤ d x z + d z y

abbrev MetricLaws := @definition_7_1_corrected

def installMetric {d : X → X → ℝ} (h : definition_7_1_corrected d) : MetricSpace X where
  dist := d
  dist_self x := (h.1 x x).2.mpr rfl
  dist_comm := h.2.1
  dist_triangle := h.2.2
  eq_of_dist_eq_zero := fun {x y} => (h.1 x y).2.mp

lemma metricLaws (X : Type*) [MetricSpace X] :
    definition_7_1_corrected (dist : X → X → ℝ) :=
  ⟨fun _ _ => ⟨dist_nonneg, dist_eq_zero⟩, dist_comm, dist_triangle⟩

theorem p097_l17 (d : X → X → ℝ) :
    definition_7_1_corrected d ↔ ∃ m : MetricSpace X, @dist X m.toDist = d := by
  refine ⟨fun h => ⟨installMetric h, rfl⟩, ?_⟩
  rintro ⟨m, rfl⟩
  exact @metricLaws X m

abbrev MetricStructureCriterion := @p097_l17

open Classical in
def discrete (x y : X) : ℝ := if x = y then 0 else 1

theorem example_7_2 (X : Type*) :
    definition_7_1_corrected (discrete : X → X → ℝ) := by
  classical
  refine ⟨fun x y => ?_, fun x y => ?_, fun x z y => ?_⟩
  · by_cases h : x = y <;> simp [discrete, h]
  · by_cases h : x = y
    · subst y; rfl
    · simp [discrete, h, Ne.symm h]
  · by_cases hx : x = z
    · subst z; simp [discrete]
    by_cases hy : z = y
    · subst z; simp [discrete]
    unfold discrete
    rw [if_neg hx, if_neg hy]
    split <;> norm_num

abbrev DiscreteDistance := example_7_2

theorem example_7_3 : definition_7_1_corrected (fun x y : ℝ => |x - y|) :=
  metricLaws ℝ

abbrev AbsoluteDistance := example_7_3

theorem p097_l18 : (discrete : ℝ → ℝ → ℝ) ≠ dist := by
  intro h
  have he := congrFun (congrFun h 0) 2
  norm_num [discrete, Real.dist_eq] at he

abbrev TwoDistancesOnOneSet := p097_l18

abbrev V (p : ℝ≥0∞) (n : ℕ) := PiLp p (fun _ : Fin n => ℝ)
abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

theorem example_7_5 (n : ℕ) :
    definition_7_1_corrected (fun x y : E n => √(∑ i, (x i - y i) ^ 2)) ∧
    ∀ x y : E n, dist x y = √(∑ i, (x i - y i) ^ 2) := by
  have h : ∀ x y : E n, dist x y = √(∑ i, (x i - y i) ^ 2) := by
    intro x y
    simp only [EuclideanSpace.dist_eq, Real.dist_eq, sq_abs]
  exact ⟨(p097_l17 _).2 ⟨inferInstance, funext fun x => funext (h x)⟩, h⟩

abbrev EuclideanDistance := example_7_5

theorem p098_l22 (x y : E 1) : dist x y = |x 0 - y 0| := by
  simp [(example_7_5 1).2, Real.sqrt_sq_eq_abs]

abbrev EuclideanLine := p098_l22

theorem example_7_4 (x y : E 2) :
    dist x y = √((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2) := by
  rw [(example_7_5 2).2, Fin.sum_univ_two]

abbrev EuclideanPlaneDistance := example_7_4

theorem example_7_6 (x y : V 1 2) :
    dist x y = |x 0 - y 0| + |x 1 - y 1| := by
  simp only [PiLp.dist_eq_of_L1, Fin.sum_univ_two, Real.dist_eq]

abbrev TaxicabDistance := example_7_6

theorem p098_l30 (x y : V 1 2) :
    ∃ z : V 1 2, z 0 = x 0 ∧ z 1 = y 1 ∧ dist x y = dist x z + dist z y := by
  refine ⟨WithLp.toLp 1 ![x 0, y 1], rfl, rfl, ?_⟩
  simp [example_7_6, PiLp.toLp_apply, add_comm]

abbrev RectangularRoute := p098_l30

theorem example_7_7 (x y : V ∞ 2) :
    dist x y = max |x 0 - y 0| |x 1 - y 1| := by
  rw [PiLp.dist_eq_iSup]
  simp only [Real.dist_eq]
  refine le_antisymm (ciSup_le fun i => ?_) ?_
  · fin_cases i
    · exact le_max_left _ _
    · exact le_max_right _ _
  · have hb := (Set.finite_range fun i => |x i - y i|).bddAbove
    exact max_le (le_ciSup hb 0) (le_ciSup hb 1)

abbrev MaximumDistance := example_7_7

variable {K : Type*} [TopologicalSpace K] [CompactSpace K]

theorem example_7_9 (f g : C(K, ℝ)) :
    dist f g = (⨆ x, |f x - g x|) ∧ BddAbove (range fun x => |f x - g x|) ∧
    BddBelow (range f) ∧ BddAbove (range f) ∧
    ∀ r > (0 : ℝ), dist f g < r ↔ ∀ x, |f x - g x| < r := by
  have hf := isCompact_range f.continuous
  refine ⟨ContinuousMap.dist_eq_iSup, ⟨dist f g, ?_⟩,
    hf.bddBelow, hf.bddAbove, fun _ hr => ContinuousMap.dist_lt_iff hr⟩
  rintro _ ⟨x, rfl⟩
  exact ContinuousMap.dist_apply_le_dist (f := f) (g := g) x

abbrev CompactUniformDistance := @example_7_9

theorem p099_l04 (a b : ℝ) : IsCompact (Icc a b) := isCompact_Icc

abbrev ClosedIntervalParameter := p099_l04

theorem p099_l10_counterexample :
    IsCompact (∅ : Set ℝ) ∧ ∃ f g : C(↥(∅ : Set ℝ), ℝ), ¬ ∃ x, |f x - g x| = dist f g := by
  refine ⟨isCompact_empty, 0, 0, ?_⟩
  rintro ⟨x, _⟩
  exact x.property

abbrev EmptyParameterHasNoMaximizer := p099_l10_counterexample

theorem p099_l10_corrected [Nonempty K] (f g : C(K, ℝ)) :
    (∃ M, IsGreatest (range f) M) ∧
      IsGreatest (range fun x => |f x - g x|) (dist f g) := by
  refine ⟨(isCompact_range f.continuous).exists_isGreatest (range_nonempty f), ?_⟩
  obtain ⟨x, _, hx⟩ := isCompact_univ.exists_isMaxOn univ_nonempty
    (f.continuous.dist g.continuous).continuousOn
  have h : dist f g ≤ dist (f x) (g x) :=
    ContinuousMap.dist_le_iff_of_nonempty.mpr (isMaxOn_univ_iff.mp hx)
  refine ⟨⟨x, le_antisymm (ContinuousMap.dist_apply_le_dist (f := f) (g := g) x) h⟩, ?_⟩
  rintro _ ⟨y, rfl⟩
  exact ContinuousMap.dist_apply_le_dist (f := f) (g := g) y

abbrev AttainedUniformDistance := @p099_l10_corrected

theorem definition_7_10 [MetricSpace X] (A : Set X) (x y : A) :
    dist x y = dist (x : X) (y : X) := rfl

abbrev RestrictedDistance := @definition_7_10

end Hunter.AnIntroductionToRealAnalysis.Chapter07
