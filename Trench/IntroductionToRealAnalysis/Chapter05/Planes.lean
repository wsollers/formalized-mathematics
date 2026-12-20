import Trench.IntroductionToRealAnalysis.Chapter05.Chain

noncomputable section
namespace Trench.IntroductionToRealAnalysis.Chapter05
open Set Filter Real
open scoped Topology
open Lebl.BasicAnalysis2.Chapter08 (axis part HasPartial)
variable {f : E 2 → ℝ} {x : E 2}

def p341_l09 (S : Set (E 2)) (f : E 2 → ℝ) := {p : E 2 × ℝ | p.1 ∈ S ∧ p.2 = f p.1}

theorem p341_l23 (h : DifferentiableAt ℝ f x) :
    let T := fun y : E 2 => f x+part f x 0*(y 0-x 0)+part f x 1*(y 1-x 1)
    T x = f x ∧ Tendsto (fun y => (f y-T y)/‖y-x‖) (𝓝[≠] x) (𝓝 0) := by
  intro T
  refine ⟨by simp [T],((errorTest.mp h.hasFDerivAt).mono_left nhdsWithin_le_nhds).congr' ?_⟩
  exact Eventually.of_forall fun y => by simp [T,expand h,Fin.sum_univ_succ]; ring

def wedge (u v : E 2) := u 0*v 1-v 0*u 1
def coeff (u v : E 2) (a b : ℝ) := ![(a*v 1-b*u 1)/wedge u v,(b*u 0-a*v 0)/wedge u v]

theorem p342_l13 (u v : E 2) (a b : ℝ) (h : wedge u v ≠ 0) (A B : ℝ) :
    (A*u 0+B*u 1 = a ∧ A*v 0+B*v 1 = b) ↔ A = coeff u v a b 0 ∧ B = coeff u v a b 1 := by
  simp [coeff]; constructor
  · rintro ⟨rfl,rfl⟩
    constructor <;> rw [eq_div_iff h] <;> unfold wedge <;> ring
  · rintro ⟨rfl,rfl⟩
    constructor <;> field_simp <;> unfold wedge <;> ring

def slopeRay (f : E 2 → ℝ) (x u : E 2) (t : ℝ) := (f (x+t • u)-f x)/t

theorem p342_l33 (u v : E 2) (a : wedge u v ≠ 0) (d : DifferentiableAt ℝ f x) :
    let C := fun t => coeff u v (slopeRay f x u t) (slopeRay f x v t)
    (∀ t : ℝ, t ≠ 0 → ∀ w ∈ ({u,v} : Set (E 2)),
      f (x+t • w) = f x+C t 0*(t*w 0)+C t 1*(t*w 1)) ∧
      ∀ i, Tendsto (fun t => C t i) (𝓝[≠] 0) (𝓝 (part f x i)) := by
  intro C
  have k (w) : Tendsto (slopeRay f x w) (𝓝[≠] 0)
      (𝓝 (part f x 0*w 0+part f x 1*w 1)) := by
    unfold slopeRay
    simpa [Fin.sum_univ_succ,smul_eq_mul,div_eq_inv_mul] using
      hasLineDerivAt_iff_tendsto_slope_zero.mp (exercise_5_3_19_a d w)
  constructor
  · intro t ht w hw
    have e := (p342_l13 u v (slopeRay f x u t) (slopeRay f x v t) a (C t 0) (C t 1)).mpr
      ⟨rfl,rfl⟩
    have b : C t 0*w 0+C t 1*w 1 = slopeRay f x w t := by
      simp only [mem_insert_iff,mem_singleton_iff] at hw
      rcases hw with rfl|rfl
      · exact e.1
      · exact e.2
    rw [slopeRay,eq_div_iff ht] at b; linarith
  · intro i
    have e := (p342_l13 u v _ _ a (part f x 0) (part f x 1)).mp ⟨rfl,rfl⟩
    fin_cases i
    · rw [show part f x (⟨0, by decide⟩ : Fin 2) = _ from e.1]; exact (((k u).mul_const (v 1)).sub ((k v).mul_const (u 1))).div_const _
    · rw [show part f x (⟨1, by decide⟩ : Fin 2) = _ from e.2]; exact (((k v).mul_const (u 0)).sub ((k u).mul_const (v 0))).div_const _

theorem exercise_5_3_23 (x y z : E 2) :
    (∃ w : E 2, w ≠ 0 ∧ ∃ a b : ℝ, y = x+a • w ∧ z = x+b • w) ↔
      wedge (y-x) (z-x) = 0 := by
  constructor
  · rintro ⟨w,_,a,b,rfl,rfl⟩
    simp [wedge]; ring
  · intro e
    let u := y-x
    let v := z-x
    change u 0*v 1-v 0*u 1 = 0 at e
    by_cases h : u = 0
    · by_cases k : v = 0
      · exact ⟨!₂[1,0],by intro a; have := congrArg (fun z : E 2 => z 0) a; simp at this,
          0,0,by simp [sub_eq_zero.mp h],by simp [sub_eq_zero.mp k]⟩
      exact ⟨v,k,0,1,by simp [sub_eq_zero.mp h],by simp [v]⟩
    have r : ∃ b : ℝ, v = b • u := by
      by_cases a : u 0 = 0
      · have b : u 1 ≠ 0 := fun l => h (by ext i; fin_cases i <;> simp [a,l])
        refine ⟨v 1/u 1,?_⟩
        ext i; fin_cases i <;> simp <;> field_simp <;> linarith
      · refine ⟨v 0/u 0,?_⟩
        ext i; fin_cases i <;> simp <;> field_simp <;> linarith
    obtain ⟨b,hb⟩ := r
    exact ⟨u,h,1,b,by simp [u],by rw [← hb]; simp [v]⟩

def tangent (f : E 2 → ℝ) (x : E 2) (T : E 2 → ℝ) :=
  DifferentiableAt ℝ f x ∧ ∀ y, f x+fderiv ℝ f x (y-x) = T y

theorem exercise_5_3_24_a :
    tangent (fun z => z 0^2+z 1^2-1) !₂[1,2] (fun y => 2*y 0+4*y 1-6) := by
  have d := show DifferentiableAt ℝ (fun z : E 2 => z 0^2+z 1^2-1) !₂[1,2] by fun_prop
  refine ⟨d,fun y => ?_⟩
  have h := ray !₂[1,2] (y-!₂[1,2])
  rw [(d.hasFDerivAt.hasLineDerivAt _).unique ((((h 0).pow 2).add ((h 1).pow 2)).sub_const 1)]
  norm_num; ring

theorem exercise_5_3_24_b :
    tangent (fun z => 2*z 0+3*z 1+1) !₂[1,-1] (fun y => 2*y 0+3*y 1+1) := by
  have d := show DifferentiableAt ℝ (fun z : E 2 => 2*z 0+3*z 1+1) !₂[1,-1] by fun_prop
  refine ⟨d,fun y => ?_⟩
  have h := ray !₂[1,-1] (y-!₂[1,-1])
  rw [(d.hasFDerivAt.hasLineDerivAt _).unique
    ((((h 0).const_mul 2).add ((h 1).const_mul 3)).add_const 1)]
  norm_num; ring

theorem exercise_5_3_24_c :
    tangent (fun z => z 0*z 1*sin (z 0*z 1)) !₂[1,π/2] (fun y => π*y 0/2+y 1-π/2) := by
  have d := show DifferentiableAt ℝ (fun z : E 2 => z 0*z 1*sin (z 0*z 1)) !₂[1,π/2] by fun_prop
  refine ⟨d,fun y => ?_⟩
  have h := ray !₂[1,π/2] (y-!₂[1,π/2])
  have r := (h 0).mul (h 1)
  rw [(d.hasFDerivAt.hasLineDerivAt _).unique (r.mul r.sin)]
  norm_num; ring

theorem exercise_5_3_24_d :
    tangent (fun z => z 0^2-2*z 1^2+3*z 0*z 1) !₂[2,-1] (fun y => y 0+10*y 1+4) := by
  have d := show DifferentiableAt ℝ (fun z : E 2 => z 0^2-2*z 1^2+3*z 0*z 1) !₂[2,-1] by fun_prop
  refine ⟨d,fun y => ?_⟩
  have h := ray !₂[2,-1] (y-!₂[2,-1])
  rw [(d.hasFDerivAt.hasLineDerivAt _).unique
    ((((h 0).pow 2).sub (((h 1).pow 2).const_mul 2)).add (((h 0).const_mul 3).mul (h 1)))]
  norm_num; ring

theorem exercise_5_3_25 {a b c : ℝ} (d : DifferentiableAt ℝ f x)
    (h : Tendsto (fun y => (f y-a-b*(y 0-x 0)-c*(y 1-x 1))/‖y-x‖) (𝓝[≠] x) (𝓝 0)) :
    a = f x ∧ b = part f x 0 ∧ c = part f x 1 := by
  let r := fun y : E 2 => f y-a-b*(y 0-x 0)-c*(y 1-x 1)
  have l : Tendsto r (𝓝[≠] x) (𝓝 0) := by
    have k := h.mul ((tendsto_nhdsWithin_of_tendsto_nhds
      (tendsto_id.sub tendsto_const_nhds) : Tendsto (fun y => y-x) (𝓝[≠] x) (𝓝 (x-x))).norm)
    rw [zero_mul] at k
    apply k.congr'; filter_upwards [self_mem_nhdsWithin] with y hy
    exact div_mul_cancel₀ _ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hy))
  have w := tendsto_nhds_unique ((show ContinuousAt r x by
    have df := d.continuousAt; unfold r; fun_prop).tendsto.mono_left nhdsWithin_le_nhds) l
  simp [r,sub_eq_zero] at w; subst a
  have v : HasFDerivAt f (p335_l10 ![b,c]) x := by
    rw [errorTest]
    let u := fun y => (f y-f x-p335_l10 ![b,c] (y-x))/‖y-x‖
    have z : ContinuousAt u x := by
      rw [← continuousWithinAt_univ,← continuousWithinAt_sdiff_self,← compl_eq_univ_sdiff,ContinuousWithinAt]
      simpa [u,Fin.sum_univ_succ,sub_add_eq_sub_sub] using h
    simpa [u] using z.tendsto
  exact ⟨rfl,(theorem_5_3_6 v 0).2.symm,(theorem_5_3_6 v 1).2.symm⟩

abbrev GraphSurface := @p341_l09 -- 341:9-15
abbrev TangentPlaneApproximation := @p341_l23 -- 341:23-342:12
abbrev InterpolatingPlaneCoefficients := @p342_l13 -- 342:13-32
abbrev SecantsWithTwoFixedIndependentRays := @p342_l33 -- 342:33-344:18
abbrev ThreeCollinearPoints := @exercise_5_3_23 -- 348:44-46
abbrev ParaboloidPlane := @exercise_5_3_24_a -- 348:52-54
abbrev AffineGraphIsItsOwnPlane := @exercise_5_3_24_b -- 348:55-57
abbrev SineProductPlane := @exercise_5_3_24_c -- 348:58-60
abbrev IndefiniteQuadraticPlane := @exercise_5_3_24_d -- 348:61-63
abbrev UniquenessIncludingTheConstantTerm := @exercise_5_3_25 -- 349:3-11

end Trench.IntroductionToRealAnalysis.Chapter05
