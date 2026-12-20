import Trench.IntroductionToRealAnalysis.Chapter06.GraphData

noncomputable section
namespace Trench.IntroductionToRealAnalysis.Chapter06
open Set Filter Function WithLp Matrix
open scoped Topology
open Chapter05 (E ray)
open Lebl.BasicAnalysis2.Chapter08 (coord axis cubes exercise_8_5_4)

variable {n m : ℕ} [NeZero m] (L : E n →L[ℝ] E m) (x : E n) (u : E m)

def powerSystem (r s : ℕ) (p : E n × E m) : E m :=
  toLp 2 fun i => (L (p.1-x) i)^r-(p.2 i-u i)^s

lemma powerZero {r s : ℕ} (p : E n × E m) :
    powerSystem L x u r s p = 0 ↔ ∀ i, (L (p.1-x) i)^r = (p.2 i-u i)^s := by
  constructor
  · intro e i; exact sub_eq_zero.mp (congrArg (fun z : E m => z i) e)
  · intro e; ext i; exact sub_eq_zero.mpr (e i)

def singularData (F : E n × E m → E m) :=
  ContDiff ℝ 1 F ∧ F (x,u) = 0 ∧ (DU F (x,u)).det = 0

theorem answer_6_4_3 {r s : ℕ} (hr : 0 < r) (hs : 1 < s) :
    singularData x u (powerSystem L x u r s) := by
  refine ⟨?_,(powerZero L x u _).mpr (by simp [hr.ne',show s ≠ 0 by omega]),?_⟩
  · rw [contDiff_piLp]; intro i; simp [powerSystem]; fun_prop
  have e : DU (powerSystem L x u r s) (x,u) = 0 := by
    ext i j
    change lineDeriv ℝ (fun v => powerSystem L x u r s (x,v) i) u (axis j) = 0
    apply HasLineDerivAt.lineDeriv
    have d := ((ray u (axis j) i).sub_const (u i)).pow s
    have h := d.const_sub ((L (x-x) i)^r)
    simpa [HasLineDerivAt,powerSystem,show s-1 ≠ 0 by omega] using h
  rw [e,det_zero]

theorem p441_l41 [NeZero n] : ∃ K : E n →L[ℝ] E m, K ≠ 0 := by
  refine ⟨(coord (0 : Fin n)).smulRight (axis (0 : Fin m)),fun e => ?_⟩
  have h := congrArg (fun K : E n →L[ℝ] E m => K (axis 0) 0) e
  simp [coord,axis,EuclideanSpace.single_apply] at h

theorem exercise_6_4_3_a :
    singularData x u (powerSystem L x u 3 3) ∧
    ∃ g : E n → E m, ContDiff ℝ 1 g ∧ g x = u ∧
      ∀ y v, powerSystem L x u 3 3 (y,v) = 0 ↔ v = g y := by
  refine ⟨answer_6_4_3 L x u (by decide) (by decide),fun y => L (y-x)+u,
    by fun_prop,by simp,fun y v => ?_⟩
  rw [powerZero]
  constructor
  · intro e; ext i
    have d : L (y-x) i = v i-u i := (show Odd 3 by decide).pow_injective (e i)
    simp at d ⊢; linarith
  · rintro rfl; simp

private def cubeOrder : ℝ ≃o ℝ := by
  have b : Bijective (fun x : ℝ => x^3) := by
    refine ⟨(show Odd 3 by decide).pow_injective,fun y => ?_⟩
    obtain ⟨v,h⟩ := (exercise_8_5_4 1).1.2 !₂[y]
    exact ⟨v 0,congrArg (fun z : E 1 => z 0) h⟩
  exact ⟨Equiv.ofBijective _ b,fun {_ _} => (show Odd 3 by decide).strictMono_pow.le_iff_le⟩

theorem exercise_6_4_3_b (l : L ≠ 0) :
    singularData x u (powerSystem L x u 1 3) ∧
    ∃ g : E n → E m, Continuous g ∧ g x = u ∧ ¬DifferentiableAt ℝ g x ∧
      ∀ y v, powerSystem L x u 1 3 (y,v) = 0 ↔ v = g y := by
  let g : E n → E m := fun y => toLp 2 (fun i => cubeOrder.symm (L (y-x) i)) + u
  have e (y : E n) : cubes (g y-u) = L (y-x) := by
    unfold g; rw [add_sub_cancel_right]; ext i
    exact cubeOrder.apply_symm_apply _
  have v : g x-u = 0 := (exercise_8_5_4 m).1.1 (by rw [e]; ext i; simp [cubes])
  refine ⟨answer_6_4_3 L x u (by decide) (by decide),g,?_,sub_eq_zero.mp v,?_,?_⟩
  · apply Continuous.add _ continuous_const
    apply (PiLp.continuous_toLp 2 (fun _ : Fin m => ℝ)).comp
      (f := fun y => fun i => cubeOrder.symm (L (y-x) i))
    apply continuous_pi; intro i
    exact cubeOrder.symm.continuous.comp ((coord i).continuous.comp
      (L.continuous.comp (continuous_id.sub continuous_const)))
  · intro d
    have h : HasFDerivAt (𝕜 := ℝ) cubes 0 (g x-u) := by rw [v]; exact (exercise_8_5_4 m).2.2
    have t := h.comp x (d.hasFDerivAt.sub_const u)
    change HasFDerivAt (fun y => cubes (g y-u)) _ x at t
    simp_rw [e] at t
    have a := (L.hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const x)).unique t
    exact l (by simpa using a)
  · intro y w
    rw [powerZero]
    have a (i) : (g y i-u i)^3 = L (y-x) i := congrArg (fun z : E m => z i) (e y)
    constructor
    · intro h; ext i
      have b : w i-u i = g y i-u i := (show Odd 3 by decide).pow_injective
        ((h i).symm.trans (by simpa using (a i).symm))
      linarith
    · rintro rfl i; simpa using (a i).symm

theorem exercise_6_4_3_c (l : L ≠ 0) :
    singularData x u (powerSystem L x u 2 2) ∧
    ∃ g h : E n → E m, ContDiff ℝ 1 g ∧ ContDiff ℝ 1 h ∧ g x = u ∧ h x = u ∧
      g ≠ h ∧ ∀ y, powerSystem L x u 2 2 (y,g y) = 0 ∧ powerSystem L x u 2 2 (y,h y) = 0 := by
  refine ⟨answer_6_4_3 L x u (by decide) (by decide),fun y => u+L (y-x),fun y => u-L (y-x),
    by fun_prop,by fun_prop,by simp,by simp,?_,fun y => ?_⟩
  · intro e; apply l; ext y i
    have h := congrArg (fun g : E n → E m => g (y+x) i) e
    simp at h; simp; linarith
  · constructor <;> rw [powerZero] <;> intro i <;> simp <;> ring

abbrev SingularUnknownBlockOfPowerSystems := @answer_6_4_3 -- 573:168-180
abbrev NonzeroLinearInputForEveryPositiveDimension := @p441_l41 -- 441:41-44
abbrev CubesDetermineASmoothGraph := @exercise_6_4_3_a -- 441:41-46
abbrev CubeRootsDetermineOnlyAContinuousGraph := @exercise_6_4_3_b -- 441:47-49
abbrev SquaresGiveDistinctGlobalGraphs := @exercise_6_4_3_c -- 441:50-51

end Trench.IntroductionToRealAnalysis.Chapter06
