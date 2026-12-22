import Laures.ABasicCourseInTopology.Chapter06.Degree
import Mathlib.Analysis.InnerProductSpace.Basic

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter06
open ContinuousMap Set
open scoped InnerProductSpace

abbrev PlaneDisk := ↥(Metric.closedBall (0 : ℂ) 1)

def boundaryIn : C(Circle,PlaneDisk) :=
  ⟨fun z => ⟨z.val,by simpa [Metric.mem_closedBall] using z.norm_coe.le⟩,
    by apply Continuous.subtype_mk; exact continuous_subtype_val⟩

theorem corollary_6_4_5_retract : ¬ ∃ r : C(PlaneDisk,Circle),
    r.comp boundaryIn = ContinuousMap.id Circle := by
  rintro ⟨r,h⟩
  letI : ContractibleSpace PlaneDisk :=
    (convex_closedBall _ _).contractibleSpace ⟨0,by simp⟩
  apply corollary_6_4_5
  apply (exercise_6_3_103).mpr
  rw [← h]
  exact ((id_nullhomotopic PlaneDisk).comp_right r).comp_left _
abbrev NoDiskRetraction := corollary_6_4_5_retract

private def root (a b c : ℝ) := (Real.sqrt (b^2 + a*c) - b) / a

private lemma root_eq {a b c : ℝ} (ha : 0 < a) (hc : 0 ≤ c) :
    0 ≤ root a b c ∧ a * (root a b c)^2 + 2*b*root a b c = c := by
  have d := mul_nonneg ha.le hc
  have e := Real.sq_sqrt (show 0 ≤ b^2 + a*c from add_nonneg (sq_nonneg _) d)
  have h : b ≤ Real.sqrt (b^2 + a*c) := by
    nlinarith [Real.sqrt_nonneg (b^2 + a*c)]
  unfold root
  refine ⟨div_nonneg (sub_nonneg.mpr h) ha.le,?_⟩
  field_simp
  nlinarith

private def hitTime (x d : ℂ) := root (‖d‖^2) ⟪x,d⟫_ℝ (1-‖x‖^2)

private lemma reachesBoundary (x : PlaneDisk) (d : ℂ) (hd : d ≠ 0) :
    0 ≤ hitTime x.val d ∧ ‖x.val + hitTime x.val d • d‖ = 1 := by
  have hx : ‖x.val‖ ≤ 1 := by simpa only [dist_zero_right] using Metric.mem_closedBall.mp x.property
  have hc : 0 ≤ 1-‖x.val‖^2 := by nlinarith [norm_nonneg x.val]
  have e := root_eq (b := ⟪x.val,d⟫_ℝ) (pow_pos (norm_pos_iff.mpr hd) 2) hc
  refine ⟨e.1,?_⟩
  have h : ‖x.val + hitTime x.val d • d‖^2 = 1 := by
    rw [norm_add_sq_real,real_inner_smul_right,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
    unfold hitTime
    linarith [e.2]
  nlinarith [norm_nonneg (x.val + hitTime x.val d • d)]

theorem figure_6_7 (f : C(PlaneDisk,PlaneDisk)) (h : ∀ x, f x ≠ x) :
    ∃ r : C(PlaneDisk,Circle), r.comp boundaryIn = ContinuousMap.id Circle ∧
      ∀ x, ∃ t : ℝ, 0 ≤ t ∧ (r x : ℂ) = x.val + t • (x.val - (f x).val) := by
  let d := fun x : PlaneDisk => x.val - (f x).val
  have hd (x) : d x ≠ 0 := sub_ne_zero.mpr (fun e => h x (Subtype.ext e.symm))
  have hc : Continuous d := continuous_subtype_val.sub (continuous_subtype_val.comp f.continuous)
  have ht : Continuous (fun x : PlaneDisk => hitTime x.val (d x)) := by
    unfold hitTime root
    apply Continuous.div
    · fun_prop
    · fun_prop
    · exact fun x => pow_ne_zero _ (norm_ne_zero_iff.mpr (hd x))
  let r : C(PlaneDisk,Circle) := ⟨fun x => ⟨x.val + hitTime x.val (d x) • d x,
    mem_sphere_zero_iff_norm.mpr (reachesBoundary x _ (hd x)).2⟩,
    (continuous_subtype_val.add (ht.smul hc)).subtype_mk _⟩
  refine ⟨r,ContinuousMap.ext fun z => ?_,fun x =>
    ⟨_,(reachesBoundary x _ (hd x)).1,rfl⟩⟩
  have hb : 0 ≤ ⟪z.val,d (boundaryIn z)⟫_ℝ := by
    let y := (f (boundaryIn z)).val
    have hy : ‖y‖ ≤ 1 := by
      simpa only [y,dist_zero_right] using Metric.mem_closedBall.mp (f (boundaryIn z)).property
    change 0 ≤ ⟪z.val,z.val-y⟫_ℝ
    rw [inner_sub_right,real_inner_self_eq_norm_sq,z.norm_coe]
    have hzy := real_inner_le_norm z.val y
    rw [z.norm_coe] at hzy
    linarith
  have e : hitTime z.val (d (boundaryIn z)) = 0 := by
    rw [hitTime,root,z.norm_coe,one_pow,sub_self,mul_zero,add_zero,Real.sqrt_sq hb,sub_self,zero_div]
  apply Circle.ext
  change z.val + hitTime z.val (d (boundaryIn z)) • d (boundaryIn z) = z.val
  rw [e,zero_smul,add_zero]
abbrev RayToBoundary := figure_6_7

def remark_6_4_7 (X : Type*) [TopologicalSpace X] := ∀ f : C(X,X), ∃ x, f x = x
abbrev FixedPointProperty := remark_6_4_7

theorem corollary_6_4_6 : FixedPointProperty PlaneDisk := by
  intro f
  by_contra! h
  obtain ⟨r,hr,_⟩ := figure_6_7 f h
  exact corollary_6_4_5_retract ⟨r,hr⟩
abbrev BrouwerDisk := corollary_6_4_6

theorem remark_6_4_7_interval {a b : ℝ} (hab : a ≤ b) : FixedPointProperty ↥(Icc a b) := by
  intro f
  letI : PreconnectedSpace ↥(Icc a b) := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  let x : Icc a b := ⟨a,le_rfl,hab⟩
  let y : Icc a b := ⟨b,hab,le_rfl⟩
  obtain ⟨t,ht⟩ := intermediate_value_univ₂ (continuous_subtype_val.comp f.continuous)
    continuous_subtype_val (a := y) (b := x) (f y).property.2 (f x).property.1
  exact ⟨t,Subtype.ext ht⟩
abbrev ClosedIntervalFixedPoint := @remark_6_4_7_interval

end Laures.ABasicCourseInTopology.Chapter06
