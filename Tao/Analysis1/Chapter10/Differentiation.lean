import Tao.Analysis1.Chapter09.Continuity
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

noncomputable section
namespace Tao.Analysis1.Chapter10
open Set Filter Chapter09
open scoped Topology

variable {X Y : Set ℝ} {f g : ℝ → ℝ} {x y L M : ℝ}

-- 268:17-25. Adherence is part of HasValue, not an extra convention for empty filters.
def definition_10_1_1 (X : Set ℝ) (f : ℝ → ℝ) (x L : ℝ) :=
  x ∈ X ∧ HasValue (X \ {x}) (fun y => (f y - f x) / (y - x)) x L
abbrev HasSlope := definition_10_1_1

def definition_10_1_1_at (X : Set ℝ) (f : ℝ → ℝ) (x : ℝ) := ∃ L, HasSlope X f x L
abbrev DifferentiableHere := definition_10_1_1_at

def definition_10_1_1_value (h : DifferentiableHere X f x) : ℝ := Classical.choose h
abbrev SlopeValue := @definition_10_1_1_value

theorem definition_10_1_1_unique (h : DifferentiableHere X f x) :
    HasSlope X f x (definition_10_1_1_value h) ∧
    ∀ L, HasSlope X f x L → L = definition_10_1_1_value h := by
  have k : HasSlope X f x (definition_10_1_1_value h) := Classical.choose_spec h
  exact ⟨k,fun _ p => corollary_9_3_13 p.2 k.2⟩
abbrev UniqueSlopeValue := @definition_10_1_1_unique

theorem definition_10_1_1_iff :
    HasSlope X f x L ↔ x ∈ X ∧ Cluster X x ∧ HasDerivWithinAt f L X x := by
  rw [hasDerivWithinAt_iff_tendsto_slope,
    show slope f x = fun y => (f y - f x) / (y - x) from funext (slope_def_field f x)]
  exact ⟨fun h => ⟨h.1,h.2.1,valueT h.2⟩,fun h =>
    ⟨h.1,(definition_9_3_6_iff h.2.1).mpr h.2.2⟩⟩
abbrev RelativeDerivativeBridge := @definition_10_1_1_iff

theorem withinD (h : HasSlope X f x L) : HasDerivWithinAt f L X x :=
  (definition_10_1_1_iff.mp h).2.2

theorem wholeD : HasSlope univ f x L ↔ HasDerivAt f L x :=
  ⟨fun h => hasDerivWithinAt_univ.mp (withinD h), fun h =>
    definition_10_1_1_iff.mpr ⟨mem_univ _,punctureAdheres _,h.hasDerivWithinAt⟩⟩

theorem definition_10_1_1_failure :
    ¬DifferentiableHere X f x ↔ x ∉ X ∨ ¬Cluster X x ∨
      NoValue (X \ {x}) (fun y => (f y - f x) / (y - x)) x := by
  constructor
  · intro h
    by_cases a : x ∈ X
    · by_cases b : Cluster X x
      · exact .inr (.inr ⟨b,fun ⟨L,k⟩ => h ⟨L,a,k⟩⟩)
      · exact .inr (.inl b)
    · exact .inl a
  · rintro (h|h|h) ⟨L,m,k⟩
    · exact h m
    · exact h k.1
    · exact h.2 ⟨L,k⟩
abbrev UndefinedDerivativeCases := @definition_10_1_1_failure

theorem remark_10_1_2 (h : IsolatedMember X x) : ¬DifferentiableHere X f x :=
  fun ⟨_,k⟩ => (AdherencePartition X x).2 ⟨k.2.1,h⟩
abbrev NoIsolatedDerivative := @remark_10_1_2

theorem remark_10_1_2_example :
    IsolatedMember (Icc 1 2 ∪ {3}) 3 ∧
    ¬DifferentiableHere (Icc 1 2 ∪ {3}) (· ^ 2) 3 := by
  have h : IsolatedMember (Icc 1 2 ∪ {3}) 3 := by
    refine ⟨Or.inr rfl,1/2,by norm_num,fun y p => ?_⟩
    have u : y ≤ 2 := (Or.resolve_right p.1 p.2).2
    linarith [le_abs_self (3-y)]
  exact ⟨h,remark_10_1_2 h⟩
abbrev SquareWithIsolatedThree := remark_10_1_2_example

-- 269:12-33. No cancellation at the base point.
theorem example_10_1_3 (x : ℝ) : HasSlope univ (· ^ 2) x (2*x) := by
  refine ⟨mem_univ _,(definition_9_3_6_iff (punctureAdheres x)).mpr ?_⟩
  have h : Tendsto (fun y => y+x) (𝓝[univ \ {x}] x) (𝓝 (2*x)) := by
    rw [two_mul]
    exact tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id.add tendsto_const_nhds)
  apply h.congr'
  filter_upwards [eventually_mem_nhdsWithin] with y m
  have n : y-x ≠ 0 := sub_ne_zero.mpr m.2
  exact (eq_div_iff n).mpr (by ring)
abbrev SquareByCancellation := example_10_1_3

theorem remark_10_1_4 (h : HasSlope X f x L) (e : EqOn g f X) : HasSlope X g x L :=
  definition_10_1_1_iff.mpr ⟨h.1,h.2.1,(withinD h).congr_of_mem (fun _ m => e m) h.1⟩
abbrev EqualMapsEqualSlopes := @remark_10_1_4

theorem remark_10_1_4_counterexample :
    ∃ f g : ℝ → ℝ, f 0 = g 0 ∧ HasSlope univ f 0 1 ∧ HasSlope univ g 0 0 ∧ (1:ℝ) ≠ 0 :=
  ⟨id,fun _ => 0,rfl,wholeD.mpr (hasDerivAt_id _),
    wholeD.mpr (hasDerivAt_const _ _),one_ne_zero⟩
abbrev AgreementOnlyAtZero := remark_10_1_4_counterexample

theorem remark_10_1_5 (x y : ℝ) :
    (fun x : ℝ => x^2) = (fun y => y^2) ∧ HasSlope univ (fun y => y^2) x (2*x) ∧
    HasSlope univ (fun _ => y^2) x 0 :=
  ⟨rfl,example_10_1_3 x,wholeD.mpr (hasDerivAt_const _ _)⟩
abbrev BoundVersusFixedInput := remark_10_1_5

theorem exercise_10_1_1 (h : HasSlope X f x L) (s : Y ⊆ X) (m : x ∈ Y)
    (c : Cluster Y x) : HasSlope Y f x L :=
  ⟨m,p242_l04 h.2 (fun _ p => ⟨s p.1,p.2⟩) c⟩
abbrev RestrictDerivative := @exercise_10_1_1

theorem exercise_10_1_1_explanation :
    HasSlope univ (· ^ 2) 3 6 ∧ (Icc (1:ℝ) 2 ∪ {3}) ⊆ univ ∧
    ¬Cluster (Icc 1 2 ∪ {3}) 3 ∧ ¬DifferentiableHere (Icc 1 2 ∪ {3}) (· ^ 2) 3 :=
  ⟨by convert example_10_1_3 3 using 1 <;> norm_num,subset_univ _,
    fun c => (AdherencePartition _ _).2 ⟨c,remark_10_1_2_example.1⟩,remark_10_1_2_example.2⟩
abbrev LostClusterHypothesis := exercise_10_1_1_explanation

-- 270:16-69. The two rays have different punctures.
theorem example_10_1_6_right : HasValue (Ioi 0) (fun y => |y|/y) 0 1 :=
  valueEq (rightAdheres 0) fun y h => by
    rw [abs_of_pos h,div_self (ne_of_gt h)]
abbrev RightAbsoluteSlope := example_10_1_6_right

theorem example_10_1_6_left :
    HasValue (Iio 0) (fun y => |y|/y) 0 (-1) ∧
    HasValue (Ioi 0) (fun y => -y/y) 0 (-1) := by
  refine ⟨valueEq (leftAdheres 0) ?_,valueEq (rightAdheres 0) ?_⟩
  · intro y h
    rw [abs_of_neg h,neg_div,div_self (ne_of_lt h)]
  · intro y h
    rw [neg_div,div_self (ne_of_gt h)]
abbrev LeftAbsoluteSlope := example_10_1_6_left

theorem example_10_1_6 : ¬DifferentiableHere univ (fun y => |y|) 0 := by
  rintro ⟨L,_,k⟩
  have t : HasValue (univ \ {0}) (fun y => |y|/y) 0 L := by simpa using k
  have r := corollary_9_3_13 (p242_l04 t (show Ioi 0 ⊆ univ \ {(0:ℝ)}
    from fun _ h => ⟨mem_univ _,ne_of_gt h⟩) (rightAdheres 0)) example_10_1_6_right
  have l := corollary_9_3_13 (p242_l04 t (show Iio 0 ⊆ univ \ {(0:ℝ)}
    from fun _ h => ⟨mem_univ _,ne_of_lt h⟩) (leftAdheres 0)) example_10_1_6_left.1
  linarith
abbrev AbsoluteCorner := example_10_1_6

theorem example_10_1_6_restrict :
    HasSlope (Ici 0) (fun y => |y|) 0 1 ∧ HasSlope (Iic 0) (fun y => |y|) 0 (-1) := by
  exact ⟨⟨le_refl (0:ℝ),by simpa [Ici_sdiff_left] using example_10_1_6_right⟩,
    ⟨le_refl (0:ℝ),by simpa [Iic_sdiff_right] using example_10_1_6_left.1⟩⟩
abbrev AbsoluteEndpointSlopes := example_10_1_6_restrict

-- 270:72-271:11 and 274:12-13.
theorem exercise_10_1_2_hint (f : ℝ → ℝ) (x y L e : ℝ) :
    (y = x → |f y - (f x + L*(y-x))| ≤ e*|y-x|) ∧
    (y ≠ x → (|f y - (f x + L*(y-x))| ≤ e*|y-x| ↔
      |(f y-f x)/(y-x)-L| ≤ e)) := by
  refine ⟨fun h => by simp [h],fun h => ?_⟩
  have n := sub_ne_zero.mpr h
  rw [show (f y-f x)/(y-x)-L = (f y-(f x+L*(y-x)))/(y-x) by
        field_simp <;> ring, abs_div,div_le_iff₀ (abs_pos.mpr n)]
abbrev NewtonCenterAndPuncture := exercise_10_1_2_hint

theorem proposition_10_1_7 (m : x ∈ X) (c : Cluster X x) :
    HasSlope X f x L ↔ ∀ e : ℝ, 0 < e → ∃ d : ℝ, 0 < d ∧
      ∀ y ∈ X, |y-x| ≤ d → |f y-(f x+L*(y-x))| ≤ e*|y-x| := by
  constructor
  · intro h e p
    obtain ⟨d,q,k⟩ := (p238_l35 c).mp h.2 e p
    refine ⟨d/2,half_pos q,fun y u v => ?_⟩
    rcases eq_or_ne y x with r|r
    · exact (exercise_10_1_2_hint f x y L e).1 r
    · exact ((exercise_10_1_2_hint f x y L e).2 r).mpr
        (k y ⟨u,r⟩ (v.trans_lt (half_lt_self q)))
  · intro h
    refine ⟨m,(p238_l35 c).mpr fun e p => ?_⟩
    obtain ⟨d,q,k⟩ := h e p
    exact ⟨d,q,fun y u v => ((exercise_10_1_2_hint f x y L e).2 u.2).mp (k y u.1 v.le)⟩
abbrev NewtonApproximation := @proposition_10_1_7
abbrev exercise_10_1_2 := @proposition_10_1_7
abbrev NewtonProof := @exercise_10_1_2

theorem p271_l19 :
    ContinuousAt (fun y : ℝ => |y|) 0 ∧ ¬DifferentiableHere univ (fun y => |y|) 0 :=
  ⟨continuous_id.abs.continuousAt,example_10_1_6⟩
abbrev ContinuousCorner := p271_l19

theorem exercise_10_1_3_hint (h : HasSlope X f x L) : HasValue (X \ {x}) f x (f x) := by
  have s : Tendsto (fun y => y) (𝓝[X \ {x}] x) (𝓝 x) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have t := (valueT h.2).mul (s.sub (tendsto_const_nhds (x := x)))
  have r := t.add (tendsto_const_nhds (x := f x))
  rw [sub_self,mul_zero,zero_add] at r
  apply (definition_9_3_6_iff h.2.1).mpr
  apply r.congr'
  filter_upwards [eventually_mem_nhdsWithin] with y m
  simp [div_mul_cancel₀ _ (sub_ne_zero.mpr (show y ≠ x from m.2))]
abbrev RecoverValueFromSlope := @exercise_10_1_3_hint

theorem exercise_10_1_3_newton (h : HasSlope X f x L) : ContinuousWithinAt f X x := by
  obtain ⟨d,p,k⟩ := (proposition_10_1_7 h.1 h.2.1).mp h 1 one_pos
  apply (definition_9_4_1_at h.1).mpr
  apply (p238_l35 (adheres h.1)).mpr
  intro e q
  have b : 0 < 1+|L| := by positivity
  refine ⟨min d (e/(1+|L|)),lt_min p (div_pos q b),fun t m r => ?_⟩
  obtain ⟨l,u⟩ := lt_min_iff.mp r
  calc
    |f t-f x| ≤ |f t-(f x+L*(t-x))| + |f x+L*(t-x)-f x| :=
      abs_sub_le _ _ _
    _ ≤ 1*|t-x|+|L| * |t-x| := by
      rw [add_sub_cancel_left,abs_mul]
      exact add_le_add (k t m l.le) le_rfl
    _ ≤ e := by rw [← add_mul,mul_comm]; exact ((lt_div_iff₀ b).mp u).le
abbrev NewtonContinuityBound := @exercise_10_1_3_newton

theorem proposition_10_1_10 (h : DifferentiableHere X f x) : ContinuousWithinAt f X x := by
  obtain ⟨L,k⟩ := h
  apply (definition_9_4_1_at k.1).mpr
  apply (p238_l35 (adheres k.1)).mpr
  intro e p
  obtain ⟨d,q,r⟩ := (p238_l35 k.2.1).mp (exercise_10_1_3_hint k) e p
  refine ⟨d,q,fun y m a => ?_⟩
  rcases eq_or_ne y x with z|z
  · simpa [z] using p.le
  · exact r y ⟨m,z⟩ a
abbrev SlopeGivesContinuity := @proposition_10_1_10
abbrev exercise_10_1_3 := @proposition_10_1_10
abbrev ContinuityFromLimitLaws := @exercise_10_1_3

def definition_10_1_11 (X : Set ℝ) (f : ℝ → ℝ) :=
  ∀ x ∈ X, Cluster X x → DifferentiableHere X f x
abbrev DomainDifferentiable := definition_10_1_11

theorem corollary_10_1_12 (h : DomainDifferentiable X f) : ContinuousOn f X := by
  intro x m
  rcases (AdherencePartition X x).1.mp (adheres m) with c|⟨_,d,q,k⟩
  · exact proposition_10_1_10 (h x m c)
  · apply (definition_9_4_1_at m).mpr
    apply (p238_l35 (adheres m)).mpr
    intro e p
    refine ⟨d,q,fun y u v => ?_⟩
    have r : y = x := Classical.byContradiction fun n =>
      (k y ⟨u,n⟩).not_ge (by rw [abs_sub_comm]; exact v.le)
    simpa [r] using p.le
abbrev ContinuityIncludingIsolatedPoints := @corollary_10_1_12

end Tao.Analysis1.Chapter10
