import Trench.IntroductionToRealAnalysis.Chapter05.Chain

noncomputable section
namespace Trench.IntroductionToRealAnalysis.Chapter05
open Set Filter Real
open scoped Topology
open Lebl.BasicAnalysis2.Chapter08 (axis part HasPartial Mixed)
variable {m n : ℕ}

def bothWays (f : E n → ℝ) (g : E m → E n) (x : E m) (L : E m → ℝ) :=
  (∀ v, (∑ j, part f (g x) j*fderiv ℝ (fun z => g z j) x v) = L v) ∧ jet (f ∘ g) x L

theorem twoProofs {f : E n → ℝ} {g : E m → E n} {x : E m} {L : E m → ℝ}
    (a : DifferentiableAt ℝ f (g x)) (b : DifferentiableAt ℝ g x)
    (h : rates (f ∘ g) x L) : bothWays f g x L := by
  have k := theorem_5_4_3 b a
  exact ⟨fun v => (k.rate v).unique (h v),jetOf (a.comp x b) h⟩

theorem example_5_4_1 :
    let f := fun z : E 3 => 2*z 0^2+4*z 0*z 1+3*z 1*z 2
    let g := fun z : E 2 => !₂[z 0^2+z 1^2,z 0^2-2*z 1^2,z 0*z 1]
    (∀ z, f (g z) = 6*z 0^4+3*z 0^3*z 1-6*z 0*z 1^3-6*z 1^4) ∧
      bothWays f g !₂[1,-1] (fun v => 21*v 0+9*v 1) := by
  intro f g
  refine ⟨fun z => by simp [f,g]; ring,twoProofs (by unfold f; fun_prop) ?_ ?_⟩
  · rw [differentiableAt_piLp]; intro i; fin_cases i <;> simp [g] <;> fun_prop
  intro v
  have a := ray !₂[1,-1] v
  have x := ((a 0).pow 2).add ((a 1).pow 2)
  have y := ((a 0).pow 2).sub (((a 1).pow 2).const_mul 2)
  have z := (a 0).mul (a 1)
  unfold HasLineDerivAt
  convert! ((((x.pow 2).const_mul 2).add ((x.const_mul 4).mul y)).add
    ((y.const_mul 3).mul z)) using 1 <;> norm_num [Function.comp_def,f,g,Pi.mul_def,Pi.pow_def,Pi.sub_def,Pi.add_def] <;> ring

theorem exercise_5_4_2_a :
    bothWays (fun z : E 2 => 3*z 0^2+4*z 0*z 1^2+3*z 0)
      (fun u : E 2 => !₂[u 1*exp (u 0+u 1-1),exp (-u 0+u 1-1)])
      !₂[0,1] (fun v => 5*v 0+34*v 1) := by
  apply twoProofs (by fun_prop)
  · rw [differentiableAt_piLp]; intro i; fin_cases i <;> simp <;> fun_prop
  intro v; have a := ray !₂[0,1] v
  have x := (a 1).mul (((a 0).add (a 1)).sub_const 1).exp
  have y := (((a 0).neg.add (a 1)).sub_const 1).exp
  unfold HasLineDerivAt
  convert! (((x.pow 2).const_mul 3).add ((x.const_mul 4).mul (y.pow 2))).add (x.const_mul 3)
    using 1 <;> norm_num [Function.comp_def] <;> ring

theorem exercise_5_4_2_b :
    bothWays decay3
      (fun u : E 3 => !₂[log (u 0)-log (u 1)+log (u 2),-2*log (u 0)-3*log (u 2),
        log (u 0)+log (u 1)+2*log (u 2)]) !₂[1,1,1] (fun _ => 0) := by
  apply twoProofs (by unfold decay3; fun_prop)
  · rw [differentiableAt_piLp]; intro i; fin_cases i <;> simp [Matrix.cons_val_two] <;> fun_prop (disch := norm_num [Matrix.cons_val_two])
  intro v
  unfold HasLineDerivAt
  apply (hasDerivAt_const (0:ℝ) (1:ℝ)).congr_of_eventuallyEq
  refine Eventually.of_forall fun t => ?_
  simp [Function.comp_def,decay3]; ring_nf <;> simp

def polar (z : E 2) : E 2 := !₂[z 0*cos (z 1),z 0*sin (z 1)]

theorem exercise_5_4_2_c :
    bothWays (fun z : E 2 => (z 0+z 1)^2) polar !₂[3,π/2] (fun v => 6*v 0-18*v 1) := by
  apply twoProofs (by fun_prop)
  · rw [differentiableAt_piLp]; intro i; fin_cases i <;> simp [polar,Pi.mul_def] <;> fun_prop
  intro v
  have d := ray !₂[3,π/2] v
  unfold HasLineDerivAt
  convert! (((d 0).mul (d 1).cos).add ((d 0).mul (d 1).sin)).pow 2 using 1 <;>
    norm_num [Function.comp_def,polar] <;> ring

theorem exercise_5_4_2_d :
    bothWays (fun z : E 3 => z 0^2+z 1^2+z 2^2)
      (fun u : E 3 => !₂[u 0*cos (u 1)*sin (u 2),u 0*cos (u 1)*cos (u 2),u 0*sin (u 1)])
      !₂[4,π/3,π/6] (fun v => 8*v 0) := by
  apply twoProofs (by fun_prop)
  · rw [differentiableAt_piLp]; intro i; fin_cases i <;> simp <;> fun_prop
  intro v
  have d := (ray !₂[4,π/3,π/6] v 0).pow 2
  unfold HasLineDerivAt
  apply (d.congr_deriv (by norm_num <;> ring)).congr_of_eventuallyEq
  refine Eventually.of_forall fun t => ?_
  simp only [Function.comp_apply,Pi.pow_apply]
  generalize !₂[4,π/3,π/6]+t • v = u
  simp
  linear_combination (u 0*cos (u 1))^2 * sin_sq_add_cos_sq (u 2) +
    u 0^2 * sin_sq_add_cos_sq (u 1)

theorem substitute {g : E m → E n} {f : E n → ℝ} {x : E m}
    (d : DifferentiableAt ℝ f (g x)) (A : E m → Fin n → ℝ)
    (h : ∀ j, DifferentiableAt ℝ (fun z => g z j) x)
    (r : ∀ v j, HasLineDerivAt ℝ (fun z => g z j) (A v j) x v) :
    jet (f ∘ g) x (fun v => ∑ j, part f (g x) j*A v j) := by
  have b := theorem_5_4_3 ((differentiableAt_piLp 2).mpr h) d
  refine ⟨b.1,fun v => (b.2 v).trans (Finset.sum_congr rfl fun j _ => ?_)⟩
  rw [((h j).hasFDerivAt.hasLineDerivAt v).unique (r v j)]

theorem example_5_4_2 {f : E 2 → ℝ} (x : E 2) (d : DifferentiableAt ℝ f (polar x)) :
    let a := part f (polar x)
    rowAt (f ∘ polar) x ![a 0*cos (x 1)+a 1*sin (x 1),
      x 0*(-a 0*sin (x 1)+a 1*cos (x 1))] := by
  intro a
  have h := substitute (g := polar) (x := x) d
    (fun v => ![v 0*cos (x 1)-x 0*sin (x 1)*v 1,v 0*sin (x 1)+x 0*cos (x 1)*v 1])
    (by intro j; fin_cases j <;> simp [polar,Pi.mul_def] <;> fun_prop) (by
      intro v j; have l := ray x v
      unfold HasLineDerivAt
      fin_cases j
      · convert! (l 0).mul (l 1).cos using 1 <;> simp [polar,Pi.mul_def] <;> ring
      · convert! (l 0).mul (l 1).sin using 1 <;> simp [polar,Pi.mul_def] <;> ring)
  intro i; convert! h.rate (axis i) using 1
  fin_cases i <;> simp [a,Fin.sum_univ_succ,axis,EuclideanSpace.single_apply] <;> ring

theorem example_5_4_3 {f : E 3 → ℝ} {a b : E 2 → ℝ} (x : E 3)
    (da : DifferentiableAt ℝ a !₂[x 0,x 1]) (db : DifferentiableAt ℝ b !₂[x 0,x 1])
    (d : DifferentiableAt ℝ f !₂[a !₂[x 0,x 1],b !₂[x 0,x 1],x 2]) :
    let g := fun y : E 3 => !₂[a !₂[y 0,y 1],b !₂[y 0,y 1],y 2]
    let p := part f (g x)
    let q := part a !₂[x 0,x 1]
    let r := part b !₂[x 0,x 1]
    rowAt (f ∘ g) x ![p 0*q 0+p 1*r 0,p 0*q 1+p 1*r 1,p 2] := by
  intro g p q r
  let L := fun y : E 3 => (!₂[y 0,y 1] : E 2)
  have l : DifferentiableAt ℝ L x := by
    rw [differentiableAt_piLp]; intro i; fin_cases i <;> simp [L] <;> fun_prop
  have h : DifferentiableAt ℝ g x := by
    rw [differentiableAt_piLp]; intro i; fin_cases i
    · exact da.comp x l
    · exact db.comp x l
    · change DifferentiableAt ℝ (fun z : E 3 => z 2) x; fun_prop
  have e (a : E 2 → ℝ) (da : DifferentiableAt ℝ a (L x)) (i) :
      part (a ∘ L) x i = ∑ j, part a (L x) j*(axis i : E 3) j.castSucc := by
    refine (corollary_5_4_4 l da i).lineDeriv.trans ?_
    apply Finset.sum_congr rfl; intro j _
    have u : HasPartial (fun z => L z j) (axis i j.castSucc) x i := by
      fin_cases j <;> exact ray x (axis i) _
    exact congrArg (fun r => part a (L x) j * r) u.lineDeriv
  intro i; convert! corollary_5_4_4 (f := f) h d i using 1
  have w : HasPartial (fun z : E 3 => z 2) (axis i 2) x i := ray x _ _
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ]
  change _ = p 0*part (a ∘ L) x i+(p 1*part (b ∘ L) x i+
    (p 2*part (fun z : E 3 => z 2) x i+_))
  rw [e a da,e b db,show part (fun z : E 3 => z 2) x i = axis i 2 from w.lineDeriv]
  fin_cases i <;> simp [q,r,L,Fin.sum_univ_succ,axis,EuclideanSpace.single_apply]

def cylinder (z : E 3) : E 3 := !₂[z 0*cos (z 1),z 0*sin (z 1),z 2]
def globe (z : E 3) : E 3 :=
  !₂[z 0*sin (z 2)*cos (z 1),z 0*sin (z 2)*sin (z 1),z 0*cos (z 2)]

theorem exercise_5_4_3 {f : E 3 → ℝ} (x : E 3) (d : DifferentiableAt ℝ f (cylinder x)) :
    let a := part f (cylinder x)
    rowAt (f ∘ cylinder) x ![a 0*cos (x 1)+a 1*sin (x 1),
      x 0*(-a 0*sin (x 1)+a 1*cos (x 1)),a 2] := by
  intro a
  have h := substitute (g := cylinder) (x := x) d
    (fun v => ![v 0*cos (x 1)-x 0*sin (x 1)*v 1,v 0*sin (x 1)+x 0*cos (x 1)*v 1,v 2])
    (by intro j; fin_cases j <;> simp [cylinder,Matrix.cons_val_two,Pi.mul_def] <;> fun_prop) (by
      intro v j; have l := ray x v
      unfold HasLineDerivAt
      fin_cases j
      · convert! (l 0).mul (l 1).cos using 1 <;> simp [cylinder,Matrix.cons_val_two,Pi.mul_def] <;> ring
      · convert! (l 0).mul (l 1).sin using 1 <;> simp [cylinder,Matrix.cons_val_two,Pi.mul_def] <;> ring
      · exact l 2)
  intro i; convert! h.rate (axis i) using 1
  fin_cases i <;> simp [a,Fin.sum_univ_succ,axis,EuclideanSpace.single_apply] <;> ring

def globeRates (x v : E 3) : Fin 3 → ℝ :=
  let h := v 0*sin (x 2)+x 0*cos (x 2)*v 2
  ![h*cos (x 1)-x 0*sin (x 2)*sin (x 1)*v 1,h*sin (x 1)+x 0*sin (x 2)*cos (x 1)*v 1,
    v 0*cos (x 2)-x 0*sin (x 2)*v 2]

theorem globePartial (x v : E 3) (i : Fin 3) :
    HasLineDerivAt ℝ (fun z => globe z i) (globeRates x v i) x v := by
  have l := ray x v
  have h := (l 0).mul (l 2).sin
  unfold HasLineDerivAt
  fin_cases i
  · convert! h.mul (l 1).cos using 1 <;> simp [globe,globeRates,Matrix.cons_val_two,Pi.mul_def] <;> ring
  · convert! h.mul (l 1).sin using 1 <;> simp [globe,globeRates,Matrix.cons_val_two,Pi.mul_def] <;> ring
  · convert! (l 0).mul (l 2).cos using 1 <;> simp [globe,globeRates,Matrix.cons_val_two,Pi.mul_def] <;> ring

theorem exercise_5_4_4 {f : E 3 → ℝ} (x : E 3) (d : DifferentiableAt ℝ f (globe x)) :
    let a := part f (globe x)
    rowAt (f ∘ globe) x ![sin (x 2)*(a 0*cos (x 1)+a 1*sin (x 1))+a 2*cos (x 2),
      x 0*sin (x 2)*(-a 0*sin (x 1)+a 1*cos (x 1)),
      x 0*(cos (x 2)*(a 0*cos (x 1)+a 1*sin (x 1))-a 2*sin (x 2))] := by
  intro a
  have h := substitute (g := globe) (x := x) d (globeRates x)
    (by intro j; fin_cases j <;> simp [globe] <;> fun_prop) (globePartial x)
  intro i; convert! h.rate (axis i) using 1
  fin_cases i <;> simp [a,globeRates,Fin.sum_univ_succ,axis,EuclideanSpace.single_apply] <;> ring

abbrev QuarticCompositeDifferential := @example_5_4_1 -- 351:35-352:22
abbrev ExponentialSubstitutionTwoWays := @exercise_5_4_2_a -- 367:6-10
abbrev LogarithmicCancellationTwoWays := @exercise_5_4_2_b -- 367:11-16
abbrev PolarSumSquareTwoWays := @exercise_5_4_2_c -- 367:17-21
abbrev LatitudeNormTwoWays := @exercise_5_4_2_d -- 367:22-27
abbrev RadialAndAngularPartials := @example_5_4_2 -- 353:48-76
abbrev TwoDependentAndOneFreeCoordinate := @example_5_4_3 -- 354:11-63
abbrev CylindricalJacobian := @exercise_5_4_3 -- 367:28-30
abbrev SphericalJacobian := @exercise_5_4_4 -- 367:31-38

end Trench.IntroductionToRealAnalysis.Chapter05
