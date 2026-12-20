import Trench.IntroductionToRealAnalysis.Chapter06.Curvature

noncomputable section
namespace Trench.IntroductionToRealAnalysis.Chapter06
open Filter Matrix
open scoped Topology
open Chapter05 (E ray)
open Lebl.BasicAnalysis2.Chapter08 (axis)

def minorPair (p : E 3) : E 2 :=
  !₂[3*p 0^2+2*p 0*p 1+p 2^2,4*p 0^2+2*p 0*p 1^2+p 2^3]

def twoCols (A : Mat 2 3) (i j : Fin 3) : Mat 2 2 := A.submatrix id ![i,j]

theorem example_6_4_5 (z : E 3) :
    D minorPair z = !![6*z 0+2*z 1,2*z 0,2*z 2;8*z 0+2*z 1^2,4*z 0*z 1,3*z 2^2] ∧
    let A := D minorPair !₂[-1,1,0]
    (twoCols A 0 1).det = 4 ∧ (twoCols A 1 2).det = 0 ∧ (twoCols A 2 0).det = 0 := by
  have d (x : E 3) : D minorPair x =
      !![6*x 0+2*x 1,2*x 0,2*x 2;8*x 0+2*x 1^2,4*x 0*x 1,3*x 2^2] := by
    apply valueOfDerivative; apply byRows
    · rw [differentiableAt_piLp]; intro i; fin_cases i <;> simp [minorPair] <;> fun_prop
    intro i j; have r := ray x (axis j)
    change HasDerivAt (fun t : ℝ => minorPair (x+t • axis j) i) _ 0
    fin_cases i
    · convert! ((((r 0).pow 2).const_mul 3).add (((r 0).const_mul 2).mul (r 1))).add
        ((r 2).pow 2) using 1 <;>
        fin_cases j <;> norm_num [Fin.ext_iff,Matrix.cons_val_two,Pi.add_def,Pi.pow_def,Pi.sub_def,Pi.div_def,Pi.mul_def,minorPair,axis,EuclideanSpace.single_apply] <;> ring!
    · convert! ((((r 0).pow 2).const_mul 4).add (((r 0).const_mul 2).mul ((r 1).pow 2))).add
        ((r 2).pow 3) using 1 <;>
        fin_cases j <;> norm_num [Fin.ext_iff,Matrix.cons_val_two,Pi.add_def,Pi.pow_def,Pi.sub_def,Pi.div_def,Pi.mul_def,minorPair,axis,EuclideanSpace.single_apply] <;> ring!
  exact ⟨d z,by norm_num [Fin.ext_iff,Matrix.cons_val_two,Pi.add_def,Pi.pow_def,Pi.sub_def,Pi.div_def,Pi.mul_def,minorPair,d,twoCols,det_fin_two]⟩

def heightParameter (p : E 1 × E 2) : E 2 :=
  !₂[6*p.2 0+6*p.2 1+4*p.1 0^3-44,8*p.1 0-p.2 0^2-p.2 1^2-14]

theorem example_6_4_8 :
    graphFit (fun p : E 1 × E 2 =>
      !₂[6*p.1 0+6*p.2 0+4*p.2 1^3-44,8*p.2 1-p.1 0^2-p.2 0^2-14])
      (!₂[1] : E 1) !₂[1,2] !![-1;0] ∧
    (!![6,48;-2,8] : Mat 2 2).det = 144 ∧
    (DU heightParameter (!₂[2],!₂[1,1])).det = 0 := by
  have h : rates heightParameter (!₂[2] : E 1) !₂[1,1] !![48;8] !![6,6;-2,-2] := by
    intro a b i
    have d := ray (!₂[2] : E 1) a 0; have e := ray !₂[1,1] b
    fin_cases i
    · convert! ((((e 0).const_mul 6).add ((e 1).const_mul 6)).add
        ((d.pow 3).const_mul 4)).sub_const 44 using 1 <;>
        norm_num [Fin.ext_iff,Matrix.cons_val_two,Pi.add_def,Pi.pow_def,Pi.sub_def,Pi.div_def,Pi.mul_def,minorPair,heightParameter,theorem_6_1_7_a,Fin.sum_univ_succ] <;> ring!
    · convert! (((d.const_mul 8).sub ((e 0).pow 2)).sub ((e 1).pow 2)).sub_const 14 using 1 <;>
        norm_num [Fin.ext_iff,Matrix.cons_val_two,Pi.add_def,Pi.pow_def,Pi.sub_def,Pi.div_def,Pi.mul_def,minorPair,heightParameter,theorem_6_1_7_a,Fin.sum_univ_succ] <;> ring!
  refine ⟨?_,by norm_num [det_fin_two],by rw [(blocks h).2]; norm_num [det_fin_two]⟩
  convert! example_6_4_7 using 1
  funext p; ext i; fin_cases i <;> simp [heightOverY] <;> ring!

def twin (p : E 2 × E 2) : E 2 :=
  !₂[p.1 0-p.2 0^2-p.2 1^2+9,p.1 1-p.2 0^2+p.2 1^2-10]

def twinD (u : E 2) : Mat 2 2 := !![1/(4*u 0),1/(4*u 0);1/(4*u 1),-1/(4*u 1)]

theorem example_6_4_9 (x u : E 2) (z : twin (x,u) = 0) (h : u 0*u 1 ≠ 0) :
    (DU twin (x,u)).det = -8*u 0*u 1 ∧ graphFit twin x u (twinD u) := by
  have r : rates twin x u 1 !![-2*u 0,-2*u 1;-2*u 0,2*u 1] := by
    intro a b i
    have d := ray x a; have e := ray u b
    fin_cases i
    · convert! (((d 0).sub ((e 0).pow 2)).sub ((e 1).pow 2)).add_const 9 using 1 <;>
        norm_num [Fin.ext_iff,Matrix.cons_val_two,Pi.add_def,Pi.pow_def,Pi.sub_def,Pi.div_def,Pi.mul_def,minorPair,twin,act_one,theorem_6_1_7_a,Fin.sum_univ_two,one_apply] <;> ring!
    · convert! (((d 1).sub ((e 0).pow 2)).add ((e 1).pow 2)).sub_const 10 using 1 <;>
        norm_num [Fin.ext_iff,Matrix.cons_val_two,Pi.add_def,Pi.pow_def,Pi.sub_def,Pi.div_def,Pi.mul_def,minorPair,twin,act_one,theorem_6_1_7_a,Fin.sum_univ_two,one_apply] <;> ring!
  have a := left_ne_zero_of_mul h; have b := right_ne_zero_of_mul h
  refine ⟨by rw [(blocks r).2]; simp [det_fin_two]; ring,graphFit_of ?_ z r ?_ ?_⟩
  · rw [contDiffAt_piLp]; intro i; fin_cases i <;> simp [twin] <;> fun_prop
  · simp [det_fin_two]; convert! mul_ne_zero (show (-8:ℝ) ≠ 0 by norm_num) h using 1; ring
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [twinD,mul_apply,Fin.sum_univ_two,one_apply] <;> field_simp <;> ring!

theorem p440_l99 {g : E 2 → E 2} {x : E 2} (c : ContinuousAt g x)
    (h : g x 0*g x 1 ≠ 0) (e : ∀ᶠ y in 𝓝 x, twin (y,g y) = 0)
    (q : ℕ) (p : 0 < q) : ContDiffAt ℝ q g x := by
  have z := e.self_of_nhds
  have b := (example_6_4_9 x (g x) z h).2.1
  refine exercise_6_4_17_corrected p ?_ b z c rfl e
  rw [contDiffAt_piLp]; intro i; fin_cases i <;> simp [twin] <;> fun_prop

theorem p440_l107_corrected {g : E 2 → E 2} {x : E 2} (c : ContDiffAt ℝ 1 g x)
    (h : g x 0*g x 1 ≠ 0) (e : ∀ᶠ y in 𝓝 x, twin (y,g y) = 0) :
    (∀ k, H g x 0 0 k = -1/(16*g x 0^3)) ∧ H g x 1 1 0 = 1/(16*g x 1^3) := by
  have a := left_ne_zero_of_mul h; have b := right_ne_zero_of_mul h
  have s : ∀ᶠ y in 𝓝 x, D g y = twinD (g y) := by
    have d : ContinuousAt (fun y => g y 0*g y 1) x :=
      ((Lebl.BasicAnalysis2.Chapter08.coord 0).continuous.continuousAt.comp c.continuousAt).mul
        ((Lebl.BasicAnalysis2.Chapter08.coord 1).continuous.continuousAt.comp c.continuousAt)
    filter_upwards [c.eventually (by simp),d.eventually_ne h,e.eventually_nhds] with y m r u
    exact valueOfDerivative (((example_6_4_9 y _ u.self_of_nhds r).2).unique m.continuousAt rfl u)
  have w := s.self_of_nhds
  constructor
  · intro k
    change lineDeriv ℝ (fun y => D g y 0 0) x (axis k) = _
    apply HasLineDerivAt.lineDeriv
    have z := (hasDerivAt_const (0:ℝ) (1:ℝ)).div
      ((slope (c.differentiableAt one_ne_zero) 0 k).const_mul 4) (by simpa using a)
    have l : HasLineDerivAt ℝ (fun y => 1/(4*g y 0)) (-1/(16*g x 0^3)) x (axis k) := by
      unfold HasLineDerivAt; convert! z using 1 <;> fin_cases k <;>
        simp [w,twinD] <;> field_simp <;> ring!
    exact l.congr_of_eventuallyEq (s.mono fun y t => by dsimp only; rw [t]; rfl)
  · change lineDeriv ℝ (fun y => D g y 1 1) x (axis 0) = _
    apply HasLineDerivAt.lineDeriv
    have z := (hasDerivAt_const (0:ℝ) (-1:ℝ)).div
      ((slope (c.differentiableAt one_ne_zero) 1 0).const_mul 4) (by simpa using b)
    have l : HasLineDerivAt ℝ (fun y => -1/(4*g y 1)) (1/(16*g x 1^3)) x (axis 0) := by
      unfold HasLineDerivAt; convert! z using 1 <;> simp [w,twinD] <;> field_simp <;> ring!
    exact l.congr_of_eventuallyEq (s.mono fun y t => by dsimp only; rw [t]; rfl)

theorem p440_l107_counterexample :
    ∃ g : E 2 → E 2,
      let x : E 2 := !₂[-4,7]
      ContDiffAt ℝ 1 g x ∧ g x = !₂[1,2] ∧ (∀ᶠ y in 𝓝 x, twin (y,g y) = 0) ∧
        H g x 1 1 0 ≠ 1/(16*g x 1^2) := by
  let x : E 2 := !₂[-4,7]
  have z : twin (x,!₂[1,2]) = 0 := by ext i; fin_cases i <;> norm_num [twin,x]
  obtain ⟨_,g,c,v,e,_⟩ := (example_6_4_9 x !₂[1,2] z (by norm_num)).2
  refine ⟨g,c,v.1,e,?_⟩
  have h : g x 0*g x 1 ≠ 0 := by rw [v.1]; norm_num
  rw [(p440_l107_corrected c h e).2,v.1]; norm_num

abbrev ThreeCyclicMinorsAndTheirValues := @example_6_4_5 -- 436:81-437:66
abbrev SymmetricExchangeAndSingularRemainingMinor := @example_6_4_8 -- 439:74-440:23
abbrev PairedSquaresFirstPartialTable := @example_6_4_9 -- 440:27-98
abbrev RegularPairedSquaresAdmitAllDerivativeOrders := @p440_l99 -- 440:99-99
abbrev MixedSlopeAtHeightTwo := @p440_l107_counterexample -- 440:107-110
abbrev DifferentiatedReciprocalSlopes := @p440_l107_corrected -- 440:100-110

end Trench.IntroductionToRealAnalysis.Chapter06
