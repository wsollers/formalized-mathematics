import Trench.IntroductionToRealAnalysis.Chapter05.Substitution
import Trench.IntroductionToRealAnalysis.Chapter05.Squares

noncomputable section
namespace Trench.IntroductionToRealAnalysis.Chapter05
open Set Filter Real
open scoped Topology
open Lebl.BasicAnalysis2.Chapter08 (axis part HasPartial Mixed)
variable {n : ℕ}

theorem scalarSub {f : ℝ → ℝ} {x : E n} {g : E n → ℝ} {i : Fin n} {a : ℝ}
    (d : DifferentiableAt ℝ f (g x)) (h : HasPartial g a x i) :
    part (f ∘ g) x i = deriv f (g x)*a := by
  apply HasLineDerivAt.lineDeriv
  unfold HasLineDerivAt
  exact d.hasDerivAt.comp_of_eq 0 h (by simp)

theorem exercise_5_4_5_a {f : ℝ → ℝ} (x : E 2) (d : DifferentiableAt ℝ f (x 0^2+x 1^2)) :
    let h := fun z : E 2 => f (z 0^2+z 1^2)
    x 1*part h x 0-x 0*part h x 1 = 0 := by
  let g := fun z : E 2 => z 0^2+z 1^2
  have p (i : Fin 2) : HasPartial g (2*x i) x i := by
    unfold HasPartial Lebl.BasicAnalysis2.Chapter08.definition_8_3_8 HasLineDerivAt
    have b := ray x (axis i)
    convert! ((b 0).pow 2).add ((b 1).pow 2) using 1
    fin_cases i <;> norm_num [axis,EuclideanSpace.single_apply,Fin.ext_iff,g,Pi.add_def,Pi.pow_def] <;> rfl
  intro h; change x 1*part (f ∘ g) x 0-x 0*part (f ∘ g) x 1 = 0
  rw [scalarSub d (p 0),scalarSub d (p 1)]; ring

theorem exercise_5_4_5_b {f : ℝ → ℝ} (x : E 2)
    (d : DifferentiableAt ℝ f (sin (x 0)+cos (x 1))) :
    let h := fun z : E 2 => f (sin (z 0)+cos (z 1))
    part h x 0*sin (x 1)+part h x 1*cos (x 0) = 0 := by
  let g := fun z : E 2 => sin (z 0)+cos (z 1)
  have p (i : Fin 2) : HasPartial g (![cos (x 0),-sin (x 1)] i) x i := by
    unfold HasPartial Lebl.BasicAnalysis2.Chapter08.definition_8_3_8 HasLineDerivAt
    have b := ray x (axis i)
    convert! (b 0).sin.add (b 1).cos using 1
    fin_cases i <;> norm_num [axis,EuclideanSpace.single_apply]
  intro h; change part (f ∘ g) x 0*_+part (f ∘ g) x 1*_ = 0
  rw [scalarSub d (p 0),scalarSub d (p 1)]; simp; ring

theorem exercise_5_4_5_c {f : ℝ → ℝ} (x : E 2) (e : x 1 ≠ 0)
    (d : DifferentiableAt ℝ f (x 0/x 1)) :
    let h := fun z : E 2 => f (z 0/z 1)
    x 0*part h x 0+x 1*part h x 1 = 0 := by
  let g := fun z : E 2 => z 0/z 1
  have p (i : Fin 2) : HasPartial g (![1/x 1,-x 0/x 1^2] i) x i := by
    unfold HasPartial Lebl.BasicAnalysis2.Chapter08.definition_8_3_8 HasLineDerivAt
    have b := ray x (axis i)
    convert! (b 0).div (b 1) (by simpa using e) using 1
    fin_cases i <;> norm_num [axis,EuclideanSpace.single_apply] <;> field_simp
  intro h; change x 0*part (f ∘ g) x 0+x 1*part (f ∘ g) x 1 = 0
  rw [scalarSub d (p 0),scalarSub d (p 1)]; simp; field_simp; ring

theorem exercise_5_4_5_d {f g : E 2 → ℝ} (x : E 2) (h : DifferentiableAt ℝ g x)
    (d : DifferentiableAt ℝ f !₂[g x,-g x]) :
    let p := part f !₂[g x,-g x]
    jet (fun z => f !₂[g z,-g z]) x (fun v => (p 0-p 1)*fderiv ℝ g x v) := by
  let G := fun z => (!₂[g z,-g z] : E 2)
  have u := substitute (f := f) (g := G) (x := x) d
    (fun v => ![fderiv ℝ g x v,-fderiv ℝ g x v])
    (by intro i; fin_cases i; exact h; exact h.neg) (by
      intro v i; fin_cases i
      · exact h.hasFDerivAt.hasLineDerivAt v
      · exact HasDerivAt.neg (h.hasFDerivAt.hasLineDerivAt v))
  exact ⟨u.1,fun v => (u.2 v).trans (by simp [G,Fin.sum_univ_succ]; ring)⟩

theorem exercise_5_4_6 {g : E 4 → ℝ} {a b : E 2 → ℝ} (x : E 2)
    (p : DifferentiableAt ℝ a x) (q : DifferentiableAt ℝ b x)
    (d : DifferentiableAt ℝ g !₂[a x,x 0,x 1,b x]) :
    let l := part g !₂[a x,x 0,x 1,b x]
    rowAt (fun z => g !₂[a z,z 0,z 1,b z]) x
      (fun i => l 0*part a x i+l i.succ.castSucc+l 3*part b x i) := by
  intro l
  let G := fun z : E 2 => (!₂[a z,z 0,z 1,b z] : E 4)
  have e : DifferentiableAt ℝ G x := by
    rw [differentiableAt_piLp]
    intro i; fin_cases i <;> simp [G] <;> fun_prop
  intro i; convert! corollary_5_4_4 (f := g) e d i using 1
  have h (j : Fin 2) : part (fun z : E 2 => z j) x i = axis i j :=
    (show HasPartial (fun z : E 2 => z j) (axis i j) x i from ray x (axis i) j).lineDeriv
  simp only [G,l,Fin.sum_univ_succ,Matrix.cons_val_zero,Matrix.cons_val_succ,WithLp.ofLp_toLp]
  simp_rw [h]
  fin_cases i <;> simp [axis,EuclideanSpace.single_apply,Matrix.cons_val_two,Matrix.cons_val_three,Fin.ext_iff] <;> ring

def characteristic (z : E 2) : E 2 := !₂[z 0+z 1,z 0-z 1]

theorem charSecond {f : E 2 → ℝ} {x : E 2} (d : ∀ᶠ z in 𝓝 (characteristic x),
    DifferentiableAt ℝ f z) (p : ∀ j, DifferentiableAt ℝ (fun z => part f z j) (characteristic x))
    (i k : Fin 2) :
    Mixed (f ∘ characteristic) k i x =
      ∑ j, (∑ l, Mixed f l j (characteristic x)*characteristic (axis k) l)*characteristic (axis i) j := by
  have g (y) : DifferentiableAt ℝ characteristic y := by
    rw [differentiableAt_piLp]; intro j; fin_cases j <;> simp [characteristic] <;> fun_prop
  have e (j) (a : Fin 2) (y) : part (fun z => characteristic z j) y a = characteristic (axis a) j := by
    apply HasLineDerivAt.lineDeriv
    fin_cases j
    · exact (ray y (axis a) 0).add (ray y (axis a) 1)
    · exact (ray y (axis a) 0).sub (ray y (axis a) 1)
  have z (j) : Mixed (fun y => characteristic y j) k i x = 0 := by
    unfold Mixed Lebl.BasicAnalysis2.Chapter08.p060_l06; simp_rw [e]
    exact (show HasPartial (fun _ : E 2 => characteristic (axis i) j) 0 x k from
      hasDerivAt_const _ _).lineDeriv
  have a := p355_l03 (g := characteristic) (f := f) i k (Eventually.of_forall g)
    ((g x).continuousAt.eventually d) p (fun j => by rw [z]; simp_rw [e]; exact hasDerivAt_const _ _)
  simpa [e,z] using! a.lineDeriv

theorem exercise_5_4_12_a {f : E 2 → ℝ} {x : E 2} (d : ∀ᶠ z in 𝓝 (characteristic x),
    DifferentiableAt ℝ f z) (p : ∀ j, DifferentiableAt ℝ (fun z => part f z j) (characteristic x)) :
    Mixed f 0 0 (characteristic x)-Mixed f 1 1 (characteristic x) =
      Mixed (f ∘ characteristic) 1 0 x := by
  have a (i) : nearby f (characteristic x) i := by
    filter_upwards [d] with z hz
    have t := hz.hasFDerivAt.hasLineDerivAt (axis i)
    rw [show part f z i = _ from t.lineDeriv]; exact t
  have e := exercise_5_3_22_a (a 1) (a 0) (p 1) (p 0)
  rw [charSecond d p]
  simp [Fin.sum_univ_succ,characteristic,axis,EuclideanSpace.single_apply] at *
  linarith

theorem exercise_5_4_12_b {f : E 2 → ℝ} {x : E 2} (d : ∀ᶠ z in 𝓝 (characteristic x),
    DifferentiableAt ℝ f z) (p : ∀ j, DifferentiableAt ℝ (fun z => part f z j) (characteristic x)) :
    Mixed f 0 0 (characteristic x)+Mixed f 1 1 (characteristic x) =
      (Mixed (f ∘ characteristic) 0 0 x+Mixed (f ∘ characteristic) 1 1 x)/2 := by
  rw [charSecond d p,charSecond d p]
  simp [Fin.sum_univ_succ,characteristic,axis,EuclideanSpace.single_apply]; ring

theorem exercise_5_4_11 {f g : ℝ → ℝ} (c : ℝ) (x : E 2)
    (df : Differentiable ℝ f) (dg : Differentiable ℝ g)
    (pf : Differentiable ℝ (deriv f)) (pg : Differentiable ℝ (deriv g)) :
    let u := fun z : E 2 => f (z 0-c*z 1)+g (z 0+c*z 1)
    Mixed u 1 1 x = c^2*Mixed u 0 0 x := by
  intro u
  let A := fun z : E 2 => z 0-c*z 1
  let B := fun z : E 2 => z 0+c*z 1
  have h (z : E 2) (i : Fin 2) (F G : ℝ → ℝ) (a : Differentiable ℝ F) (b : Differentiable ℝ G) :=
    ((a (A z)).hasDerivAt.comp_of_eq 0
      ((ray z (axis i) 0).sub ((ray z (axis i) 1).const_mul c)) (by simp [A])).add
      ((b (B z)).hasDerivAt.comp_of_eq 0
        ((ray z (axis i) 0).add ((ray z (axis i) 1).const_mul c)) (by simp [B]))
  have l (z) (i) : part u z i = deriv f (A z)*(axis i 0-c*axis i 1)+
      deriv g (B z)*(axis i 0+c*axis i 1) :=
    (show HasPartial u _ z i from h z i f g df dg).lineDeriv
  have r (i : Fin 2) : Mixed u i i x = deriv (deriv f) (A x)*(axis i 0-c*axis i 1)^2+
      deriv (deriv g) (B x)*(axis i 0+c*axis i 1)^2 := by
    unfold Mixed Lebl.BasicAnalysis2.Chapter08.p060_l06; simp_rw [l]
    apply HasLineDerivAt.lineDeriv
    have a := (pf (A x)).hasDerivAt.comp_of_eq 0
      ((ray x (axis i) 0).sub ((ray x (axis i) 1).const_mul c)) (by simp [A])
    have b := (pg (B x)).hasDerivAt.comp_of_eq 0
      ((ray x (axis i) 0).add ((ray x (axis i) 1).const_mul c)) (by simp [B])
    unfold HasLineDerivAt
    convert! (a.mul_const (axis i 0-c*axis i 1)).add
      (b.mul_const (axis i 0+c*axis i 1)) using 1 <;> simp [Function.comp_def,Pi.add_def,Pi.sub_def,A,B,mul_comm] <;> ring
  rw [r,r]; simp [axis,EuclideanSpace.single_apply]; ring

theorem p368_l15_counterexample : (√((-1:ℝ)^2+0^2))*cos (arctan (0/(-1))) ≠ -1 := by
  norm_num

abbrev RadialRotationIdentity := @exercise_5_4_5_a -- 367:41-42
abbrev TrigonometricCharacteristic := @exercise_5_4_5_b -- 367:43-44
abbrev RatioCharacteristicOffTheAxis := @exercise_5_4_5_c -- 367:45-46
abbrev OppositeCoordinatesDifferential := @exercise_5_4_5_d -- 367:47-48
abbrev TwoInsertedCoordinates := @exercise_5_4_6 -- 367:49-51
abbrev CharacteristicDifference := @exercise_5_4_12_a -- 368:29-29
abbrev CharacteristicTrace := @exercise_5_4_12_b -- 368:30-31
abbrev SuperpositionOfTravellingWaves := @exercise_5_4_11 -- 368:23-26
abbrev PrincipalAngleMissesTheLeftHalfPlane := @p368_l15_counterexample -- 368:15-17

end Trench.IntroductionToRealAnalysis.Chapter05
