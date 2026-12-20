import Trench.IntroductionToRealAnalysis.Chapter06.Intersections

noncomputable section
namespace Trench.IntroductionToRealAnalysis.Chapter06
open Filter Matrix
open scoped Topology
open Chapter05 (E ray)
open Lebl.BasicAnalysis2.Chapter08 (axis coord part)

variable {g : E 2 → E 2} {x : E 2}

def H (g : E 2 → E 2) (x : E 2) (i : Fin 2) : Mat 2 2 :=
  Matrix.of fun j k => part (fun y => D g y i j) x k

lemma slope (d : DifferentiableAt ℝ g x) (i j : Fin 2) :
    HasDerivAt (fun t : ℝ => g (x+t • axis j) i) (D g x i j) 0 :=
  ((coord i).differentiableAt.comp x d).lineDifferentiableAt.hasLineDerivAt

lemma curvature (d : ContDiffAt ℝ 2 g x) (i j k : Fin 2) :
    HasDerivAt (fun t : ℝ => D g (x+t • axis k) i j) (H g x i j k) 0 := by
  have c : ContDiffAt ℝ 1 (fun y => fderiv ℝ g y (axis j) i) x :=
    (coord i).contDiff.contDiffAt.comp x ((d.fderiv_right (by norm_num : (1+1:WithTop ℕ∞) ≤ 2)).clm_apply
      contDiffAt_const)
  have a : ContDiffAt ℝ 1 (fun y => D g y i j) x := by
    apply c.congr_of_eventuallyEq
    filter_upwards [d.eventually (by simp)] with y dy
    rw [← p392_l03 (dy.differentiableAt (by norm_num)),act_axis]
  exact (a.differentiableAt one_ne_zero).lineDifferentiableAt.hasLineDerivAt

lemma zeroOnAxis {f : ℝ → ℝ} {a : ℝ} (d : HasDerivAt f a 0)
    (e : ∀ᶠ t in 𝓝 (0:ℝ), f t = 0) : a = 0 :=
  d.unique ((hasDerivAt_const (0:ℝ) (0:ℝ)).congr_of_eventuallyEq e)

lemma along {P : E 2 → Prop} (h : ∀ᶠ y in 𝓝 x, P y) (k : Fin 2) :
    ∀ᶠ t : ℝ in 𝓝 0, P (x+t • axis k) := by
  have d : Continuous (fun t : ℝ => x+t • axis k) := by fun_prop
  exact (show Filter.Tendsto (fun t : ℝ => x+t • axis k) (𝓝 0) (𝓝 x) by
    simpa using (d.continuousAt (x := 0)).tendsto).eventually h

lemma sphereSystem (d : DifferentiableAt ℝ g x) (h : ∀ᶠ y in 𝓝 x, spherePlane (y,g y) = 0)
    (j : Fin 2) :
    x 0*axis j 0+x 1*axis j 1+g x 0*D g x 0 j+g x 1*D g x 1 j = 0 ∧
    axis j 0+axis j 1+D g x 0 j+D g x 1 j = 0 := by
  have r := ray x (axis j)
  have u := slope d 0 j; have v := slope d 1 j
  have a := zeroOnAxis ((((((r 0).pow 2).add ((r 1).pow 2)).add (u.pow 2)).add
    (v.pow 2)).sub_const 3) ((along h j).mono fun _ e => congrArg (fun z : E 2 => z 0) e)
  have b := zeroOnAxis (((((r 0).add (r 1)).add u).add v).sub_const 3)
    ((along h j).mono fun _ e => congrArg (fun z : E 2 => z 1) e)
  fin_cases j <;> norm_num [axis,EuclideanSpace.single_apply] at a b ⊢ <;> constructor <;> linarith

theorem exercise_6_4_18 (c : ContinuousAt g !₂[1,1]) (v : g !₂[1,1] = !₂[0,1])
    (h : ∀ᶠ y in 𝓝 !₂[1,1], spherePlane (y,g y) = 0) :
    ContDiffAt ℝ 2 g !₂[1,1] ∧ D g !₂[1,1] = !![0,0;-1,-1] ∧
    H g !₂[1,1] 0 = !![2,1;1,2] ∧ H g !₂[1,1] 1 = !![-2,-1;-1,-2] := by
  have d : ContDiffAt ℝ 2 g !₂[1,1] := by
    refine exercise_6_4_17_corrected (q := 2) (by decide) ?_ p444_l04.1 ?_ c v h
    · rw [contDiffAt_piLp]; intro i; fin_cases i <;> simp [spherePlane] <;> fun_prop
    · simpa [v] using h.self_of_nhds
  have t := valueOfDerivative (p444_l04.unique c v h)
  have e (j k : Fin 2) :
      H g !₂[1,1] 0 j k = (!![2,1;1,2] : Mat 2 2) j k ∧
      H g !₂[1,1] 1 j k = (!![-2,-1;-1,-2] : Mat 2 2) j k := by
    have l := along (((d.eventually (by simp)).and h.eventually_nhds).mono fun y q =>
      sphereSystem (q.1.differentiableAt (by norm_num)) q.2 j) k
    have r := ray !₂[1,1] (axis k)
    have a := curvature d 0 j k; have b := curvature d 1 j k
    have u := slope (d.differentiableAt (by norm_num)) 0 k
    have w := slope (d.differentiableAt (by norm_num)) 1 k
    have y := zeroOnAxis (((((r 0).mul_const (axis j 0)).add
      ((r 1).mul_const (axis j 1))).add (u.mul a)).add (w.mul b)) (l.mono fun _ q => q.1)
    have z := zeroOnAxis ((a.const_add (axis j 0+axis j 1)).add b) (l.mono fun _ q => q.2)
    fin_cases j <;> fin_cases k <;> norm_num [v,t,axis,EuclideanSpace.single_apply] at y z ⊢ <;>
      constructor <;> linarith
  exact ⟨d,t,Matrix.ext fun j k => (e j k).1,Matrix.ext fun j k => (e j k).2⟩

lemma shiftedSystem (d : DifferentiableAt ℝ g x) (h : ∀ᶠ y in 𝓝 x, shiftedSquare (y,g y) = 0)
    (j : Fin 2) :
    2*g x 0*D g x 0 j-2*g x 1*D g x 1 j-(axis j 0-axis j 1) = 0 ∧
    2*g x 0*D g x 1 j+2*g x 1*D g x 0 j-(axis j 0+axis j 1) = 0 := by
  have r := ray x (axis j)
  have u := slope d 0 j; have v := slope d 1 j
  have a := zeroOnAxis (((((u.pow 2).sub (v.pow 2)).sub (r 0)).add (r 1)).add_const 2)
    ((along h j).mono fun _ e => congrArg (fun z : E 2 => z 0) e)
  have b := zeroOnAxis (((((u.const_mul 2).mul v).sub (r 0)).sub (r 1)).add_const 2)
    ((along h j).mono fun _ e => congrArg (fun z : E 2 => z 1) e)
  fin_cases j <;> norm_num [axis,EuclideanSpace.single_apply] at a b ⊢ <;> constructor <;> linarith

theorem exercise_6_4_19 (c : ContinuousAt g !₂[1,-1]) (v : g !₂[1,-1] = !₂[-1,1])
    (h : ∀ᶠ y in 𝓝 !₂[1,-1], shiftedSquare (y,g y) = 0) :
    ContDiffAt ℝ 2 g !₂[1,-1] ∧ D g !₂[1,-1] = !![0,1/2;-1/2,0] ∧
    H g !₂[1,-1] 0 = !![-1/8,1/8;1/8,1/8] ∧ H g !₂[1,-1] 1 = !![-1/8,-1/8;-1/8,1/8] := by
  have d : ContDiffAt ℝ 2 g !₂[1,-1] := by
    refine exercise_6_4_17_corrected (q := 2) (by decide) ?_ p444_l11.1 ?_ c v h
    · rw [contDiffAt_piLp]; intro i; fin_cases i <;> simp [shiftedSquare] <;> fun_prop
    · simpa [v] using h.self_of_nhds
  have t := valueOfDerivative (p444_l11.unique c v h)
  have e (j k : Fin 2) :
      H g !₂[1,-1] 0 j k = (!![-1/8,1/8;1/8,1/8] : Mat 2 2) j k ∧
      H g !₂[1,-1] 1 j k = (!![-1/8,-1/8;-1/8,1/8] : Mat 2 2) j k := by
    have l := along (((d.eventually (by simp)).and h.eventually_nhds).mono fun y q =>
      shiftedSystem (q.1.differentiableAt (by norm_num)) q.2 j) k
    have a := curvature d 0 j k; have b := curvature d 1 j k
    have u := (slope (d.differentiableAt (by norm_num)) 0 k).const_mul 2
    have w := (slope (d.differentiableAt (by norm_num)) 1 k).const_mul 2
    have y := zeroOnAxis (((u.mul a).sub (w.mul b)).sub_const (axis j 0-axis j 1))
      (l.mono fun _ q => q.1)
    have z := zeroOnAxis (((u.mul b).add (w.mul a)).sub_const (axis j 0+axis j 1))
      (l.mono fun _ q => q.2)
    fin_cases j <;> fin_cases k <;> norm_num [v,t] at y z ⊢ <;> constructor <;> linarith
  exact ⟨d,t,Matrix.ext fun j k => (e j k).1,Matrix.ext fun j k => (e j k).2⟩

abbrev OrderedSecondPartialsForSphereAndPlane := @exercise_6_4_18 -- 444:3-9
abbrev OrderedSecondPartialsForRotatedSquareRoot := @exercise_6_4_19 -- 444:10-16

end Trench.IntroductionToRealAnalysis.Chapter06
