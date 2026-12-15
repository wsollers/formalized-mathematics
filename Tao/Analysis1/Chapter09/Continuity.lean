import Tao.Analysis1.Chapter09.Envelopes
import Tao.Analysis1.Chapter06.RealPowers
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Data.Fin.VecNotation
import Mathlib.Topology.Algebra.Monoid

noncomputable section
namespace Tao.Analysis1.Chapter09
open Filter Set Chapter06
open scoped Topology

variable {X Y : Set ℝ} {x : ℝ} {f g : ℝ → ℝ}

-- 244:28-34 Continuity at a member requires the full relative limit to equal the value.
theorem definition_9_4_1_at (m : x ∈ X) :
    ContinuousWithinAt f X x ↔ HasValue X f x (f x) :=
  (definition_9_3_6_iff (adheres m)).symm
abbrev ContinuityValue := @definition_9_4_1_at

-- 244:34-35 Continuity on a domain tests each of its members.
abbrev definition_9_4_1_on (f : ℝ → ℝ) (X : Set ℝ) := ContinuousOn f X
abbrev RealContinuousOn := definition_9_4_1_on

-- 244:35-36 Discontinuity at a point requires that the point be in the domain.
def definition_9_4_1_failure (X : Set ℝ) (f : ℝ → ℝ) (x : ℝ) :=
  x ∈ X ∧ ¬ContinuousWithinAt f X x
abbrev DiscontinuousIn := definition_9_4_1_failure

-- 244:37-45 Constant functions are continuous on the whole line.
theorem example_9_4_2 (c : ℝ) : Continuous (fun _ : ℝ => c) := continuous_const
abbrev ConstantContinuous := example_9_4_2

-- 245:4-11 The identity is continuous everywhere.
theorem example_9_4_3 : Continuous (id : ℝ → ℝ) := continuous_id
abbrev IdentityContinuous := example_9_4_3

theorem localConstant {c : ℝ} (e : ∀ᶠ y in 𝓝 x, f y = c) : ContinuousAt f x := by
  change Tendsto f _ (𝓝 (f x))
  rw [show f x = c from e.self_of_nhds]
  exact tendsto_const_nhds.congr' (EventuallyEq.symm e)

-- 245:12-25 Sign is locally constant off zero, including on the sample window around one.
theorem example_9_4_4 :
    (∀ x, ContinuousAt Signum x ↔ x ≠ 0) ∧ HasValue (Ioo 0.9 1.1) Signum 1 1 := by
  refine ⟨fun x => ⟨fun h e => ?_,fun h => ?_⟩,valueEq (adheres (by norm_num)) ?_⟩
  · subst x
    exact OppositeSignLimits.2.2.2 ⟨_,(definition_9_4_1_at (mem_univ _)).mp h.continuousWithinAt⟩
  · rcases lt_or_gt_of_ne h with l|l
    · apply localConstant (c := -1)
      filter_upwards [gt_mem_nhds l] with y hy
      simp [Signum,example_9_3_16_sign,hy.not_gt,hy.ne]
    · exact localConstant (c := 1) ((lt_mem_nhds l).mono fun y hy => if_pos hy)
  · intro y m
    exact if_pos (by linarith [m.1])
abbrev SignContinuity := example_9_4_4

theorem indicatorValues (y : ℝ) :
    (y ∈ Qset → RationalIndicator y = 1) ∧ (Irrational y → RationalIndicator y = 0) := by
  classical
  exact ⟨fun h => if_pos h,fun h => if_neg h⟩

theorem indicatorConflict (a : AdherentTo (X ∩ Qset) x)
    (b : AdherentTo (X ∩ {y | Irrational y}) x) : ¬∃ L, HasValue X RationalIndicator x L := by
  rintro ⟨L,t⟩
  have p := corollary_9_3_13 (p242_l04 t inter_subset_left a)
    (valueEq a fun y m => (indicatorValues y).1 m.2)
  have q := corollary_9_3_13 (p242_l04 t inter_subset_left b)
    (valueEq b fun y m => (indicatorValues y).2 m.2)
  linarith

-- 245:26-34 Rational and irrational density force discontinuity at every point.
theorem example_9_4_5 (x : ℝ) : ¬ContinuousAt RationalIndicator x := by
  intro h
  apply indicatorConflict (X := univ) (x := x) (by simpa using RationalHits x)
    (by simp only [univ_inter,AdherenceBridge]; exact dense_irrational x)
  exact ⟨_,(definition_9_4_1_at (mem_univ _)).mp h.continuousWithinAt⟩
abbrev IndicatorNowhereContinuous := example_9_4_5

def step (y : ℝ) : ℝ := if 0 ≤ y then 1 else 0

-- 245:35-45 The step jumps only at zero but is continuous on the nonnegative ray.
theorem example_9_4_6 :
    (∀ x, ContinuousAt step x ↔ x ≠ 0) ∧ ContinuousOn step (Ici 0) := by
  refine ⟨fun x => ⟨fun t e => ?_,fun h => ?_⟩,fun x m => ?_⟩
  · subst x
    have k := (definition_9_3_6_iff (leftAdheres 0)).mpr
      (t.continuousWithinAt (s := Iio 0) |>.tendsto)
    have e := corollary_9_3_13 k (valueEq (f := step) (L := 0) (leftAdheres 0)
      fun y h => if_neg (not_le.mpr h))
    norm_num [step] at e
  · rcases lt_or_gt_of_ne h with l|l
    · exact localConstant (c := 0) ((gt_mem_nhds l).mono fun y hy => if_neg hy.not_ge)
    · exact localConstant (c := 1) ((lt_mem_nhds l).mono fun y hy => if_pos hy.le)
  · apply (definition_9_4_1_at m).mpr
    exact valueEq (adheres m) fun y h => (if_pos h).trans (if_pos m).symm
abbrev StepRestriction := example_9_4_6

-- 246:6-12 Continuity is equivalent to preserving limits of all domain streams.
theorem proposition_9_4_7_b (m : x ∈ X) :
    ContinuousWithinAt f X x ↔ ∀ u : Stream, (∀ i, u i ∈ X) → Approaches u x →
      Approaches (f ∘ u) (f x) :=
  (definition_9_4_1_at m).trans (exercise_9_3_1 (adheres m))
abbrev ContinuousSequenceTest := @proposition_9_4_7_b

-- 246:13-14 Both inequalities can be strict.
theorem proposition_9_4_7_c (_m : x ∈ X) :
    ContinuousWithinAt f X x ↔ ∀ e : ℝ, 0 < e → ∃ d : ℝ, 0 < d ∧
      ∀ y ∈ X, |y-x| < d → |f y-f x| < e := by
  simpa only [Real.dist_eq] using (Metric.continuousWithinAt_iff (f := f) (s := X) (a := x))
abbrev StrictContinuityTest := @proposition_9_4_7_c

-- 246:15-17 Both inequalities can be weak by halving one budget in each direction.
theorem proposition_9_4_7_d (m : x ∈ X) :
    ContinuousWithinAt f X x ↔ ∀ e : ℝ, 0 < e → ∃ d : ℝ, 0 < d ∧
      ∀ y ∈ X, |y-x| ≤ d → |f y-f x| ≤ e := by
  rw [proposition_9_4_7_c m]
  constructor
  · intro h e p
    obtain ⟨d,q,k⟩ := h e p
    exact ⟨d/2,half_pos q,fun y n l => (k y n (l.trans_lt (half_lt_self q))).le⟩
  · intro h e p
    obtain ⟨d,q,k⟩ := h _ (half_pos p)
    exact ⟨d,q,fun y n l => (k y n l.le).trans_lt (half_lt_self p)⟩
abbrev WeakContinuityTest := @proposition_9_4_7_d

-- 248:5-10 A directed implication cycle gives the equivalences.
theorem exercise_9_4_1_hint {A B C : Prop} (p : A → B) (q : B → C) (r : C → A) :
    (A ↔ B) ∧ (B ↔ C) ∧ (C ↔ A) :=
  ⟨⟨p,r ∘ q⟩,⟨q,p ∘ r⟩,⟨r,q ∘ p⟩⟩
abbrev ThreeImplicationCycle := @exercise_9_4_1_hint

-- 248:5-10 Link the sequence formulation to both metric formulations through continuity.
theorem exercise_9_4_1 (m : x ∈ X) :
    ((∀ u : Stream, (∀ i, u i ∈ X) → Approaches u x → Approaches (f ∘ u) (f x)) ↔
      ∀ e : ℝ, 0 < e → ∃ d : ℝ, 0 < d ∧ ∀ y ∈ X, |y-x| < d → |f y-f x| < e) ∧
    (ContinuousWithinAt f X x ↔ ∀ e : ℝ, 0 < e → ∃ d : ℝ, 0 < d ∧
      ∀ y ∈ X, |y-x| ≤ d → |f y-f x| ≤ e) := by
  have b := proposition_9_4_7_b (f := f) m
  have c := proposition_9_4_7_c (f := f) m
  have cycle := exercise_9_4_1_hint b.mp (c.mp ∘ b.mpr) c.mpr
  exact ⟨cycle.2.1,proposition_9_4_7_d m⟩
abbrev ContinuityCriteriaProof := @exercise_9_4_1

-- 246:18-23 Apply continuity to a specified convergent domain stream.
theorem remark_9_4_8 (m : x ∈ X) (h : ContinuousWithinAt f X x) (u : Stream)
    (n : ∀ i, u i ∈ X) (t : Approaches u x) : Approaches (f ∘ u) (f x) :=
  (proposition_9_4_7_b m).mp h u n t
abbrev ContinuousImageSequence := @remark_9_4_8

-- 246:24-30 The six operations preserve continuity at a member under the divisor proviso.
theorem proposition_9_4_9 (m : x ∈ X) (p : ContinuousWithinAt f X x) (q : ContinuousWithinAt g X x) :
    ContinuousWithinAt (f+g) X x ∧ ContinuousWithinAt (f-g) X x ∧
    ContinuousWithinAt (f ⊔ g) X x ∧ ContinuousWithinAt (f ⊓ g) X x ∧
    ContinuousWithinAt (f*g) X x ∧ ((∀ y ∈ X, g y ≠ 0) → ContinuousWithinAt (f/g) X x) :=
  ⟨p.add q,p.sub q,p.max q,p.min q,p.mul q,fun h => p.div q (h _ m)⟩
abbrev ContinuousArithmetic := @proposition_9_4_9

-- 246:31-34 Apply the same operations on the entire domain.
theorem p246_l31 (p : ContinuousOn f X) (q : ContinuousOn g X) :
    ContinuousOn (f+g) X ∧ ContinuousOn (f-g) X ∧ ContinuousOn (f ⊔ g) X ∧
    ContinuousOn (f ⊓ g) X ∧ ContinuousOn (f*g) X ∧
    ((∀ y ∈ X, g y ≠ 0) → ContinuousOn (f/g) X) :=
  ⟨p.add q,p.sub q,(fun x hx => (p x hx).max (q x hx)),(fun x hx => (p x hx).min (q x hx)),p.mul q,fun h => p.div q h⟩
abbrev ContinuousDomainArithmetic := @p246_l31

-- 246:35-42 The maximum quotient is continuous off the two denominator zeros.
theorem p246_l39 :
    (∀ y : ℝ, y^2-4 = 0 ↔ y = 2 ∨ y = -2) ∧
    ContinuousOn (fun y : ℝ => max (y^3+4*y^2+y+5) (y^4-y^3)/(y^2-4)) (univ \ {2,-2}) := by
  have z (y : ℝ) : y^2-4 = 0 ↔ y = 2 ∨ y = -2 := by
    rw [show y^2-4 = (y-2)*(y-(-2)) by ring,mul_eq_zero,sub_eq_zero,sub_eq_zero]
  exact ⟨z,ContinuousOn.div (by fun_prop) (by fun_prop) (fun y m e => m.2 (by simpa using (z y).mp e))⟩
abbrev MaximumQuotient := p246_l39

-- 248:11-13 Restrict the two elementary maps to arbitrary subsets.
theorem exercise_9_4_2 (X : Set ℝ) (c : ℝ) :
    ContinuousOn (fun _ : ℝ => c) X ∧ ContinuousOn id X :=
  ⟨(ConstantContinuous c).continuousOn,IdentityContinuous.continuousOn⟩
abbrev BasicRestrictedContinuity := exercise_9_4_2

-- 247:16-19 Absolute value is a maximum of two continuous maps.
theorem proposition_9_4_12 : Continuous (fun x : ℝ => |x|) := by
  simp only [abs_eq_max_neg]
  exact IdentityContinuous.max IdentityContinuous.neg
abbrev AbsoluteContinuous := proposition_9_4_12

-- 248:20-20 Transport a stream first into Y and then along g.
theorem exercise_9_4_5 (m : x ∈ X) (r : MapsTo f X Y) (p : ContinuousWithinAt f X x)
    (q : ContinuousWithinAt g Y (f x)) : ContinuousWithinAt (g ∘ f) X x :=
  (proposition_9_4_7_b m).mpr fun u n t =>
    remark_9_4_8 (r m) q (f ∘ u) (fun i => r (n i)) (remark_9_4_8 m p u n t)
abbrev CompositeContinuityProof := @exercise_9_4_5

-- 247:20-27 Composition preserves relative continuity.
abbrev proposition_9_4_13 := @exercise_9_4_5
abbrev CompositeContinuity := @proposition_9_4_13

-- 248:23-24 The relative neighborhood of the smaller set is finer.
theorem exercise_9_4_6_hint (s : Y ⊆ X) (x : ℝ) : 𝓝[Y] x ≤ 𝓝[X] x :=
  nhdsWithin_mono _ s
abbrev RestrictedNeighborhood := @exercise_9_4_6_hint

-- 248:21-24 Restriction retains continuity even at new endpoints.
theorem exercise_9_4_6 (h : ContinuousOn f X) (s : Y ⊆ X) : ContinuousOn f Y :=
  fun y m => (h y (s m)).tendsto.mono_left (exercise_9_4_6_hint s y)
abbrev RestrictContinuity := @exercise_9_4_6

-- 248:25-32 Sum all monomials from exponent zero through n inclusive.
def exercise_9_4_7_polynomial (n : ℕ) (c : Fin (n+1) → ℝ) (y : ℝ) :=
  ∑ i : Fin (n+1), c i * y^i.val
abbrev RealPolynomial := exercise_9_4_7_polynomial

-- 248:25-33 Every such finite sum is continuous including at degree zero.
theorem exercise_9_4_7 (n : ℕ) (c : Fin (n+1) → ℝ) : Continuous (RealPolynomial n c) :=
  continuous_finsetSum _ fun _ _ => continuous_const.mul (continuous_id.pow _)
abbrev PolynomialContinuity := exercise_9_4_7

-- 248:32-33 The displayed quartic has zero odd coefficients.
theorem exercise_9_4_7_example :
    RealPolynomial 4 ![4,0,-3,0,6] = (fun y => 6*y^4-3*y^2+4) ∧
    Continuous (fun y : ℝ => 6*y^4-3*y^2+4) := by
  constructor
  · funext y
    simp [RealPolynomial,exercise_9_4_7_polynomial,Fin.sum_univ_succ]
    ring
  · fun_prop
abbrev QuarticExample := exercise_9_4_7_example

end Tao.Analysis1.Chapter09
