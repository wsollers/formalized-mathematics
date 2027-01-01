import Kinsey.TopologyOfSurfaces.Chapter10.Balls
import Kinsey.TopologyOfSurfaces.Chapter01.Applications
import Mathlib.Tactic.FieldSimp

namespace Kinsey.TopologyOfSurfaces.Chapter10
open Chapter01 Chapter02 Set
open scoped RealInnerProductSpace
noncomputable section

variable {n : ℕ}

def travel (x y : Point n) : ℝ :=
  (Real.sqrt (⟪x,x-y⟫^2 + ‖x-y‖^2 * (1 - ‖x‖^2)) - ⟪x,x-y⟫) / ‖x-y‖^2

-- The last point on the ray: changed because of Errata Kinsey-044.
theorem figure_10_1 (x y : Solid n) (hne : x ≠ y) :
    0 ≤ travel x.val y.val ∧ ∀ t : ℝ, 0 ≤ t →
      (‖x.val + t • (x.val-y.val)‖ = 1 ↔ t = travel x.val y.val) := by
  let d := x.val - y.val
  let a := ‖d‖^2
  let b := ⟪x.val,d⟫
  let c := 1 - ‖x.val‖^2
  have ha : 0 < a := sq_pos_of_pos (norm_pos_iff.mpr
    (sub_ne_zero.mpr (fun h => hne (Subtype.ext h))))
  have hc : 0 ≤ c := by unfold c; nlinarith [bound x,norm_nonneg x.val]
  have hy : ‖y.val‖^2 = ‖x.val‖^2 - 2*b + a := by
    rw [← show x.val - d = y.val by simp [d],norm_sub_sq_real]
  have hbc : 0 < c + 2*b := by
    unfold c
    nlinarith [bound y,norm_nonneg y.val]
  let r := Real.sqrt (b^2+a*c)
  have hr : r^2 = b^2+a*c := Real.sq_sqrt (by positivity)
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hrb : b ≤ r := by nlinarith [mul_nonneg ha.le hc]
  have pos : 0 < b+r := by
    rcases hc.eq_or_lt with h|h
    · linarith
    · nlinarith [mul_pos ha h]
  change 0 ≤ (r-b)/a ∧ _
  refine ⟨div_nonneg (sub_nonneg.mpr hrb) ha.le,fun t ht => ?_⟩
  have ht' : 0 < a*t + b + r := by linarith [mul_nonneg ha.le ht]
  have eq : ‖x.val + t • d‖^2 - 1 = a*t^2+2*b*t-c := by
    rw [norm_add_sq_real,real_inner_smul_right,norm_smul,Real.norm_of_nonneg ht]
    unfold a b c
    ring
  have fac : (a*t+b-r)*(a*t+b+r) = a * (‖x.val + t • d‖^2-1) := by
    rw [eq]
    nlinarith only [hr]
  change ‖x.val + t • d‖ = 1 ↔ t = (r-b)/a
  rw [eq_div_iff ha.ne']
  constructor
  · intro h
    rw [h,one_pow,sub_self,mul_zero] at fac
    linarith [(mul_eq_zero.mp fac).resolve_right ht'.ne']
  · intro h
    rw [show a*t+b-r = 0 by linarith,zero_mul] at fac
    have hsq := (mul_eq_zero.mp fac.symm).resolve_left ha.ne'
    nlinarith [norm_nonneg (x.val + t • d)]
abbrev UniqueForwardExit := @figure_10_1

theorem p206_l21 (f : Solid n → Solid n) (hf : Continuous f) (hn : ∀ x, f x ≠ x) :
    ∃ g : Solid n → Skin n, Continuous g ∧ (∀ x, (g x).val =
      x.val + travel x.val (f x).val • (x.val-(f x).val)) ∧ ∀ x, g (includeSkin x) = x := by
  have hit (x) := figure_10_1 x (f x) (hn x).symm
  have hc : Continuous fun x => (f x).val := continuous_subtype_val.comp hf
  have ht : Continuous fun x => travel x.val (f x).val := by
    unfold travel
    apply Continuous.div
    · fun_prop
    · fun_prop
    · exact fun x => pow_ne_zero _ (norm_ne_zero_iff.mpr
        (sub_ne_zero.mpr fun h => hn x (Subtype.ext h.symm)))
  refine ⟨fun x => ⟨_,mem_sphere_zero_iff_norm.mpr
    (((hit x).2 _ (hit x).1).mpr rfl)⟩,
    (continuous_subtype_val.add (ht.smul (continuous_subtype_val.sub hc))).subtype_mk _,
    fun _ => rfl,fun x => Subtype.ext ?_⟩
  have boundaryExit := ((hit (includeSkin x)).2 0 le_rfl).mp (by simp [includeSkin,unit x])
  change x.val + travel (includeSkin x).val (f (includeSkin x)).val •
    (x.val - (f (includeSkin x)).val) = x.val
  rw [← boundaryExit,zero_smul,add_zero]
abbrev ExitMapFixesTheBoundary := @p206_l21

theorem p206_l21_counterexample :
    ∃ x y : ℝ, |x| ≤ 1 ∧ |y| ≤ 1 ∧ x ≠ y ∧
      ∃ s t : ℝ, 0 ≤ s ∧ s < t ∧ |y+s*(x-y)| = 1 ∧ |y+t*(x-y)| = 1 :=
  ⟨0,-1,by norm_num,by norm_num,by norm_num,0,2,by norm_num,by norm_num,by norm_num,by norm_num⟩
abbrev RayOriginCanBeASecondIntersection := p206_l21_counterexample

theorem p207_l12 {S : Set (Point 2)} (hc : Convex ℝ S) (hk : IsCompact S)
    (hi : (interior S).Nonempty) :
    Nonempty (S ≃ₜ Solid 2) ∧ FixedPointProperty S := by
  obtain ⟨e,_,he,_⟩ :=
    exists_homeomorph_image_interior_closure_frontier_eq_unitBall hc hi hk.isBounded
  rw [hk.isClosed.closure_eq] at he
  let h := (e.image S).trans (Homeomorph.setCongr he)
  exact ⟨⟨h⟩,(theorem_2_32 h).mpr (theorem_10_2 2)⟩
abbrev ConvexSheetFixedPoint := @p207_l12

theorem corollary_10_3 {S : Set (Point 2)} (hc : Convex ℝ S) (hk : IsCompact S)
    (hi : (interior S).Nonempty) (p : S → Point 2 × ℝ) (hp : Continuous p)
    (over : ∀ x, (p x).1 ∈ S) : ∃ x, (p x).1 = x.val := by
  obtain ⟨x,hx⟩ := (p207_l12 hc hk hi).2 (fun x => ⟨(p x).1,over x⟩)
    (hp.fst.subtype_mk _)
  exact ⟨x,congrArg Subtype.val hx⟩
abbrev CoincidenceUnderVerticalProjection := @corollary_10_3

abbrev definition_10_4 (A : Set (Point n)) := C(A,Point n)
abbrev VectorField := @definition_10_4

def p207_l23 {A : Set (Point n)} (v : definition_10_4 A) (x : A) := v x = 0
abbrev VanishesAt := @p207_l23

theorem p208_l14 {X : Type} [TopologicalSpace X] (v : X → Point n)
    (hv : Continuous v) (hn : ∀ x, v x ≠ 0) :
    Continuous (fun x => ‖v x‖⁻¹ • v x) ∧ ∀ x, ‖‖v x‖⁻¹ • v x‖ = 1 :=
  ⟨(hv.norm.inv₀ fun x => norm_ne_zero_iff.mpr (hn x)).smul hv,
    fun x => norm_smul_inv_norm (𝕜 := ℝ) (hn x)⟩
abbrev ContinuousUnitField := @p208_l14

theorem p209_l02 (v : Solid n → Point n) (hv : Continuous v) (hn : ∀ x, v x ≠ 0) :
    ∃ z : Skin n, v (includeSkin z) = ‖v (includeSkin z)‖ • z.val := by
  obtain ⟨hc,hu⟩ := p208_l14 v hv hn
  let direction (x : Solid n) : Skin n :=
    ⟨‖v x‖⁻¹ • v x,mem_sphere_zero_iff_norm.mpr (hu x)⟩
  obtain ⟨x,fixed⟩ := theorem_10_2 n (fun x => includeSkin (direction x)) (hc.subtype_mk _)
  refine ⟨direction x,?_⟩
  change includeSkin (direction x) = x at fixed
  rw [fixed]
  exact (smul_inv_smul₀ (norm_ne_zero_iff.mpr (hn x)) (v x)).symm
abbrev NormalizedFieldFixedPointIsOutward := @p209_l02

theorem corollary_10_5 (v : Disc → ℂ) (hc : Continuous v) :
    (∃ x, v x = 0) ∨
      ((∃ z : Circle, ∃ r : ℝ, 0 < r ∧ v (rim z) = (r : ℂ) * z) ∧
       (∃ z : Circle, ∃ r : ℝ, 0 < r ∧ v (rim z) = -((r : ℂ) * z))) :=
  p012_l22 v hc
abbrev ZeroOrBothRadialDirections := corollary_10_5

theorem exercise_10_2 (v : Disc → ℂ) (hc : Continuous v) :
    (∃ x, v x = 0) ∨ ∃ z : Circle, ∃ r : ℝ, 0 < r ∧ v (rim z) = -((r : ℂ)*z) := by
  by_cases h : ∃ x, v x = 0
  · exact .inl h
  · exact .inr (((corollary_10_5 v hc).resolve_left h).2)
abbrev InwardExceptionForANonvanishingScalpField := exercise_10_2

theorem corollary_10_6 (v : Disc → ℂ) (hc : Continuous v) :
    (∃ x, v x = 0) ∨ ∃ z : Circle, ∃ r : ℝ, 0 < r ∧ v (rim z) = -((r : ℂ)*z) :=
  exercise_10_2 v hc
abbrev ScalpZeroOrCowlick := corollary_10_6

end
end Kinsey.TopologyOfSurfaces.Chapter10
