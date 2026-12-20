import Lebl.BasicAnalysis1.Chapter07.Bounds
import Lebl.BasicAnalysis1.Chapter05.Continuity
import Mathlib.Analysis.InnerProductSpace.l2Space

noncomputable section
namespace Lebl.BasicAnalysis1.Chapter07
open Set Metric Bornology MeasureTheory Chapter05
open scoped ENNReal RealInnerProductSpace

abbrev Segment (a b : ℝ) := C(Icc a b, ℝ)
abbrev UnitMaps := Segment 0 1

def stretch {a b : ℝ} (p : a ≤ b) (f : Segment a b) (x : ℝ) :=
  f (projIcc a b p x)

theorem stretchCont {a b : ℝ} (p : a ≤ b) (f : Segment a b) : Continuous (stretch p f) :=
  f.continuous.comp continuous_projIcc

@[simp] theorem stretchVal {a b : ℝ} (p : a ≤ b) (f : Segment a b) (x : Icc a b) :
    stretch p f x = f x := by simp [stretch]

def density (w f g : UnitMaps) (x : ℝ) :=
  |stretch zero_le_one f x - stretch zero_le_one g x| * stretch zero_le_one w x

def weighted (w f g : UnitMaps) := area (density w f g) 0 1

theorem exercise_7_1_7 (w : UnitMaps) (p : ∀ x, 0 < w x) : definition_7_1_1 (weighted w) := by
  have c (f g : UnitMaps) : Continuous (density w f g) :=
    ((stretchCont _ f).sub (stretchCont _ g)).abs.mul (stretchCont _ w)
  have e (f g : UnitMaps) : weighted w f g = ∫ t in (0:ℝ)..1, density w f g t :=
    continuousBridge zero_le_one (c f g).continuousOn
  have n (f g : UnitMaps) (x : ℝ) : 0 ≤ density w f g x :=
    mul_nonneg (abs_nonneg _) (p _).le
  constructor
  · intro f g; rw [e]; exact intervalIntegral.integral_nonneg zero_le_one fun x _ => n f g x
  · intro f g; rw [e]
    constructor
    · intro h; ext x
      by_contra k
      exact (intervalIntegral.integral_pos zero_lt_one (c f g).continuousOn
        (fun t _ => n f g t) ⟨x,x.property,by
          simp only [density,stretchVal]
          exact mul_pos (abs_pos.mpr (sub_ne_zero.mpr k)) (p _)⟩).ne' h
    · rintro rfl; simp [density]
  · intro f g; rw [e,e]; simp only [density,abs_sub_comm]
  · intro f g h; rw [e,e,e]
    have i (u v : UnitMaps) : IntervalIntegrable (density w u v) volume 0 1 :=
      (c u v).intervalIntegrable _ _
    rw [← intervalIntegral.integral_add (i f g) (i g h)]
    refine intervalIntegral.integral_mono_on zero_le_one (i f h) ((i f g).add (i g h)) ?_
    intro t _
    simp only [Pi.add_apply,density,← add_mul]
    exact mul_le_mul_of_nonneg_right (abs_sub_le _ _ _) (p _).le
abbrev PositiveWeightedIntegralMetric := exercise_7_1_7 -- 262:19-31 A continuous strictly positive weight makes the integral of the absolute difference separating.

variable {X : Type*} [MetricSpace X]

abbrev Body (X : Type*) [MetricSpace X] := {s : Set X // s.Nonempty ∧ IsBounded s}
def directed (s t : Set X) := ⨆ x : s, infDist x.val t
def haus (s t : Body X) := max (directed s.val t.val) (directed t.val s.val)

theorem p262_l32 (s t : Body X) :
    directed s.val t.val = (⨆ x : s.val, ⨅ y : t.val, dist x.val y.val) ∧
    haus s t = hausdorffDist s.val t.val := by
  have fin (a b : Body X) := hausdorffEDist_ne_top_of_nonempty_of_bounded
    a.property.1 b.property.1 a.property.2 b.property.2
  have u (a b : Body X) : directed a.val b.val ≤ hausdorffDist a.val b.val := by
    letI : Nonempty a.val := a.property.1.to_subtype
    exact ciSup_le fun x => infDist_le_hausdorffDist_of_mem x.property (fin a b)
  have l (a b : Body X) (x : X) (hx : x ∈ a.val) : infDist x b.val ≤ directed a.val b.val :=
    le_ciSup (f := fun y : a.val => infDist y.val b.val)
      ⟨hausdorffDist a.val b.val,by
        rintro _ ⟨y,rfl⟩; exact infDist_le_hausdorffDist_of_mem y.property (fin a b)⟩ ⟨x,hx⟩
  obtain ⟨x,hx⟩ := s.property.1
  exact ⟨by simp only [directed,infDist_eq_iInf],
    le_antisymm (max_le (u s t) ((u t s).trans_eq hausdorffDist_comm))
      (hausdorffDist_le_of_infDist
        ((infDist_nonneg.trans (l s t x hx)).trans (le_max_left ..))
        (fun y hy => (l s t y hy).trans (le_max_left ..))
        (fun y hy => (l t s y hy).trans (le_max_right ..)))⟩
abbrev HausdorffFormula := @p262_l32 -- 262:32-48 The larger directed supremum of infima equals the real Hausdorff distance.

abbrev p262_l49 (s t : Set X) := hausdorffEDist s t
abbrev ExtendedHausdorff := @p262_l49 -- 262:49-49 Extended Hausdorff distance does not require boundedness.

theorem exercise_7_1_8_a (s t u : Body X) : 0 ≤ haus s t ∧ haus s s = 0 ∧
    haus s t = haus t s ∧ haus s u ≤ haus s t + haus t u := by
  simp only [(p262_l32 _ _).2]
  exact ⟨hausdorffDist_nonneg,hausdorffDist_self_zero,hausdorffDist_comm,
    hausdorffDist_triangle (hausdorffEDist_ne_top_of_nonempty_of_bounded
      s.property.1 t.property.1 s.property.2 t.property.2)⟩
abbrev HausdorffPseudometric := @exercise_7_1_8_a -- 262:50-54 Hausdorff distance satisfies all but possibly separation.

theorem exercise_7_1_8_b : ∃ s t : Body ℝ, directed s.val t.val ≠ directed t.val s.val := by
  let s : Body ℝ := ⟨{0},singleton_nonempty _,isBounded_singleton⟩
  let t : Body ℝ := ⟨Icc 0 1,nonempty_Icc.mpr zero_le_one,isCompact_Icc.isBounded⟩
  refine ⟨s,t,fun e => ?_⟩
  have a : directed s.val t.val ≤ 0 := by
    letI : Nonempty s.val := s.property.1.to_subtype
    apply ciSup_le; rintro ⟨x,hx⟩
    have : x = 0 := hx
    subst x; exact (infDist_zero_of_mem (s := t.val) (left_mem_Icc.mpr zero_le_one)).le
  rw [e] at a
  have b : BddAbove (range fun y : t.val => infDist y.val s.val) := by
    refine ⟨1,?_⟩; rintro _ ⟨y,rfl⟩
    simpa [s,infDist_singleton,Real.dist_eq,abs_of_nonneg y.property.1] using y.property.2
  have := (le_ciSup (f := fun y : t.val => infDist y.val s.val) b
    ⟨1,right_mem_Icc.mpr zero_le_one⟩).trans a
  norm_num [s,infDist_singleton,Real.dist_eq] at this
abbrev DirectedDistanceAsymmetry := exercise_7_1_8_b -- 262:55-55 A singleton inside an interval gives different directed distances.

theorem exercise_7_1_8_c : ∃ s t : Body ℝ, s ≠ t ∧ haus s t = 0 := by
  let s : Body ℝ := ⟨Ioo 0 1,nonempty_Ioo.mpr zero_lt_one,
    isCompact_Icc.isBounded.subset Ioo_subset_Icc_self⟩
  let t : Body ℝ := ⟨closure s.val,s.property.1.mono subset_closure,s.property.2.closure⟩
  have c : t.val = Icc 0 1 := closure_Ioo zero_ne_one
  refine ⟨s,t,fun e => ?_,(p262_l32 s t).2.trans hausdorffDist_self_closure⟩
  have h : (0:ℝ) ∈ s.val := by rw [e,c]; simp
  exact lt_irrefl _ h.1
abbrev HausdorffSeparationFailure := exercise_7_1_8_c -- 262:56-56 The open unit interval and its closure are different bodies at distance zero.

abbrev Jet (a b : ℝ) (p : a ≤ b) :=
  {u : Segment a b × Segment a b // ∀ x : Icc a b,
    HasDerivWithinAt (stretch p u.1) (u.2 x) (Icc a b) x}

theorem exercise_7_1_12 {a b : ℝ} (p : a < b) :
    Function.Injective (fun u : Jet a b p.le => u.val.1) ∧
    definition_7_1_1 (fun u v : Jet a b p.le =>
      ‖u.val.1-v.val.1‖ + ‖u.val.2-v.val.2‖) := by
  constructor
  · intro u v e
    refine Subtype.ext (Prod.ext e ?_)
    ext x
    have h := u.property x
    change u.val.1 = v.val.1 at e
    rw [e] at h
    exact (h.derivWithin (uniqueDiffOn_Icc p _ x.property)).symm.trans
      ((v.property x).derivWithin (uniqueDiffOn_Icc p _ x.property))
  · simpa only [dist_eq_norm] using pull (exercise_7_1_6_a (Segment a b) (Segment a b))
      (show Function.Injective (fun u : Jet a b p.le => u.val) from Subtype.val_injective)
abbrev DifferentiableGraphMetric := @exercise_7_1_12 -- 263:8-11 Continuous derivative graphs are determined by values and carry the sum of uniform distances.

abbrev SquareSpace := lp (fun _ : ℕ => ℝ) 2

theorem p263_l12 (x : ℕ → ℝ) : Memℓp x 2 ↔ Summable (fun i => x i ^ 2) := by
  rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
  norm_num [Real.norm_eq_abs,Real.rpow_two]
abbrev SquareSummableSequences := p263_l12 -- 263:12-15 Membership in the real Hilbert sequence space is summability of the squares.

theorem exercise_7_1_13_a (x y : SquareSpace) :
    Summable (fun i => |x i * y i|) ∧
    (∑' i, x i * y i)^2 ≤ (∑' i, x i ^ 2)*(∑' i, y i ^ 2) := by
  constructor
  · simpa [Real.inner_apply,mul_comm] using (lp.summable_inner (𝕜 := ℝ) x y).abs
  · simpa only [lp.inner_eq_tsum,Real.inner_apply,pow_two,mul_comm]
      using real_inner_mul_inner_self_le x y
abbrev SequenceCauchySchwarz := exercise_7_1_13_a -- 263:16-38 Absolute summability and the infinite square-sum inequality.

theorem squareNorm (x : SquareSpace) : ‖x‖^2 = ∑' i, x i ^ 2 := by
  rw [← real_inner_self_eq_norm_sq,lp.inner_eq_tsum]
  simp [Real.inner_apply,pow_two]

theorem p263_l41 (x y : SquareSpace) : Summable (fun i => (x i-y i)^2) :=
  (p263_l12 _).mp (lp.memℓp (x-y))
abbrev FiniteSquaredDifferenceSeries := p263_l41 -- 263:41-42 The difference belongs to the same sequence space, so its square series has a finite sum.

theorem exercise_7_1_13_b : definition_7_1_1 (fun x y : SquareSpace =>
    Real.sqrt (∑' i, (x i-y i)^2)) ∧
    ∀ x y : SquareSpace, Summable (fun i => (x i-y i)^2) := by
  refine ⟨?_,p263_l41⟩
  have h (x y : SquareSpace) : Real.sqrt (∑' i, (x i-y i)^2) = dist x y := by
    rw [dist_eq_norm,← Real.sqrt_sq (norm_nonneg (x-y)),squareNorm]; rfl
  simp only [h]; exact laws _
abbrev SquareSequenceMetric := exercise_7_1_13_b -- 263:39-42 The distance square sum converges for every pair, and its square root is a metric.

end Lebl.BasicAnalysis1.Chapter07
