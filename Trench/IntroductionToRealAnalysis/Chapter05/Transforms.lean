import Trench.IntroductionToRealAnalysis.Chapter05.CompositionLaws
import Trench.IntroductionToRealAnalysis.Chapter05.Squares

noncomputable section
namespace Trench.IntroductionToRealAnalysis.Chapter05
open Set Filter Real
open scoped Topology
open Lebl.BasicAnalysis2.Chapter08 (axis part HasPartial Mixed CoordinateSmooth)
variable {n m : ℕ} {g : E m → E n} {f : E n → ℝ} {x : E m}

def bilinear (f : E n → ℝ) (p : E n) (a b : Fin n → ℝ) :=
  ∑ j, (∑ l, Mixed f l j p*b l)*a j

theorem second {A B C : Fin n → ℝ} {i j : Fin m}
    (r : ∀ᶠ z in 𝓝 x, DifferentiableAt ℝ g z)
    (d : ∀ᶠ z in 𝓝 (g x), DifferentiableAt ℝ f z)
    (p : ∀ k, DifferentiableAt ℝ (slice f k) (g x))
    (a : ∀ k, HasPartial (fun z => g z k) (A k) x i)
    (b : ∀ k, HasPartial (fun z => g z k) (B k) x j)
    (c : ∀ k, HasPartial (fun z => part (fun y => g y k) z i) (C k) x j) :
    Mixed (f ∘ g) j i x = bilinear f (g x) A B + ∑ k, part f (g x) k*C k := by
  have q (k) : Mixed (fun y => g y k) j i x = C k := (c k).lineDeriv
  have u := (p355_l03 (f := f) i j r (r.self_of_nhds.continuousAt.eventually d) p
    (fun k => by rw [q]; exact c k)).lineDeriv
  simp only [q,show ∀ k, part (fun y => g y k) x i = A k from fun k => (a k).lineDeriv,
    show ∀ k, part (fun y => g y k) x j = B k from fun k => (b k).lineDeriv,
    Finset.sum_add_distrib] at u
  exact u

def radialUnit (t : ℝ) := ![cos t,sin t]
def angularUnit (t : ℝ) := ![-sin t,cos t]
def polarMap (x : E 2) (i : Fin 2) (k : Fin 2) :=
  ![radialUnit (x 1) k,x 0*angularUnit (x 1) k] i
def polarTwo (x : E 2) (i j k : Fin 2) :=
  ![![0,angularUnit (x 1) k],![angularUnit (x 1) k,-x 0*radialUnit (x 1) k]] i j

theorem polarEntries (x : E 2) (i k : Fin 2) :
    HasPartial (fun y => polar y k) (polarMap x i k) x i := by
  have d := ray x (axis i)
  unfold HasPartial Lebl.BasicAnalysis2.Chapter08.definition_8_3_8 HasLineDerivAt
  fin_cases k
  · convert! (d 0).mul (d 1).cos using 1
    fin_cases i <;> simp [polarMap,angularUnit,radialUnit,axis,EuclideanSpace.single_apply] <;> ring
  · convert! (d 0).mul (d 1).sin using 1
    fin_cases i <;> simp [polarMap,angularUnit,radialUnit,axis,EuclideanSpace.single_apply] <;> ring

theorem example_5_4_5 {f : E 2 → ℝ} (x : E 2)
    (d : ∀ᶠ z in 𝓝 (polar x), DifferentiableAt ℝ f z)
    (p : ∀ k, DifferentiableAt ℝ (slice f k) (polar x)) (i j : Fin 2) :
    Mixed (f ∘ polar) j i x = bilinear f (polar x) (polarMap x i) (polarMap x j) +
      ∑ k, part f (polar x) k * polarTwo x i j k := by
  refine second ?_ d p (polarEntries x i) (polarEntries x j) ?_
  · exact Eventually.of_forall fun z => (differentiableAt_piLp 2).mpr
      (by intro k; fin_cases k <;> simp [polar] <;> fun_prop)
  intro k
  have q (z) := (polarEntries z i k).lineDeriv
  simp_rw [q]
  have r := ray x (axis j)
  unfold HasPartial Lebl.BasicAnalysis2.Chapter08.definition_8_3_8 HasLineDerivAt
  fin_cases i <;> fin_cases k
  · convert! (r 1).cos using 1
    fin_cases j <;> simp [polarTwo,angularUnit,axis,EuclideanSpace.single_apply]
  · convert! (r 1).sin using 1
    fin_cases j <;> simp [polarTwo,angularUnit,axis,EuclideanSpace.single_apply]
  · convert! (r 0).mul (r 1).sin.neg using 1
    fin_cases j <;> simp [polarTwo,angularUnit,radialUnit,axis,EuclideanSpace.single_apply] <;> ring
  · convert! (r 0).mul (r 1).cos using 1
    fin_cases j <;> simp [polarTwo,angularUnit,radialUnit,axis,EuclideanSpace.single_apply] <;> ring

theorem exercise_5_4_9 {f : E 2 → ℝ} (x : E 2) (a : x 0 ≠ 0)
    (d : ∀ᶠ z in 𝓝 (polar x), DifferentiableAt ℝ f z)
    (p : ∀ k, DifferentiableAt ℝ (slice f k) (polar x)) :
    let h := f ∘ polar
    Mixed f 0 0 (polar x)+Mixed f 1 1 (polar x) =
      Mixed h 0 0 x+part h x 0/x 0+Mixed h 1 1 x/x 0^2 := by
  intro h
  unfold h
  rw [example_5_4_5 x d p,example_5_4_5 x d p]
  unfold part
  rw [(example_5_4_2 x d.self_of_nhds 0).lineDeriv]
  simp [bilinear,Fin.sum_univ_succ,polarMap,polarTwo,angularUnit,radialUnit]
  field_simp
  linear_combination -(x 0)*(Mixed f 0 0 (polar x)+Mixed f 1 1 (polar x)) *
    sin_sq_add_cos_sq (x 1)

theorem exercise_5_4_10 {f : E 2 → ℝ} {S : Set (E 2)} {a b : E 2 → ℝ} {x : E 2}
    (o : IsOpen S) (hx : x ∈ S) (c : CoordinateSmooth S 2 a) (e : CoordinateSmooth S 2 b)
    (q : ∀ z ∈ S, part a z 0 = part b z 1) (r : ∀ z ∈ S, part a z 1 = -part b z 0)
    (d : ∀ᶠ z in 𝓝 (!₂[a x,b x] : E 2), DifferentiableAt ℝ f z)
    (p : ∀ k, DifferentiableAt ℝ (slice f k) !₂[a x,b x]) :
    let g := fun z => (!₂[a z,b z] : E 2)
    Mixed (f ∘ g) 0 0 x+Mixed (f ∘ g) 1 1 x =
      (Mixed f 0 0 (g x)+Mixed f 1 1 (g x))*(part a x 0^2+part a x 1^2) := by
  intro g
  have w := harmonicOnInterior c e q r (mem_interior_iff_mem_nhds.mpr (o.mem_nhds hx))
  have l : ∀ᶠ z in 𝓝 x, DifferentiableAt ℝ g z := by
    filter_upwards [o.mem_nhds hx] with z hz
    rw [differentiableAt_piLp]
    intro i; fin_cases i
    · exact (((Lebl.BasicAnalysis2.Chapter08.p060_l51 o 2).mp c).differentiableOn
        (by simp)).differentiableAt (o.mem_nhds hz)
    · exact (((Lebl.BasicAnalysis2.Chapter08.p060_l51 o 2).mp e).differentiableOn
        (by simp)).differentiableAt (o.mem_nhds hz)
  have t (i : Fin 2) : Mixed (f ∘ g) i i x =
      bilinear f (g x) ![part a x i,part b x i] ![part a x i,part b x i] +
      ∑ k, part f (g x) k*(![Mixed a i i x,Mixed b i i x] k) := by
    apply second l d p
    · intro k; fin_cases k; exact (c i).1 x hx; exact (e i).1 x hx
    · intro k; fin_cases k; exact (c i).1 x hx; exact (e i).1 x hx
    · intro k; fin_cases k; exact ((c i).2 i).1 x hx; exact ((e i).2 i).1 x hx
  rw [t,t]
  simp [bilinear,Fin.sum_univ_succ,q x hx,r x hx]
  linear_combination part f (g x) 0*w.1+part f (g x) 1*w.2

theorem exercise_5_4_13 {f : E 3 → ℝ} (x : E 3)
    (d : ∀ᶠ z in 𝓝 (globe x), DifferentiableAt ℝ f z)
    (p : ∀ k, DifferentiableAt ℝ (slice f k) (globe x)) :
    let a := globeRates x (axis 0)
    let b := globeRates x (axis 1)
    Mixed (f ∘ globe) 0 0 x = bilinear f (globe x) a a ∧
    Mixed (f ∘ globe) 1 0 x = bilinear f (globe x) a b +
      sin (x 2)*(-part f (globe x) 0*sin (x 1)+part f (globe x) 1*cos (x 1)) := by
  intro a b
  have l : ∀ᶠ z in 𝓝 x, DifferentiableAt ℝ globe z :=
    Eventually.of_forall fun z => (differentiableAt_piLp 2).mpr
      (by intro i; fin_cases i <;> simp [globe] <;> fun_prop)
  let C := ![-sin (x 2)*sin (x 1),sin (x 2)*cos (x 1),0]
  have e (j k : Fin 3) : HasPartial (fun z => part (fun y => globe y k) z 0)
      (![0,C k,![cos (x 2)*cos (x 1),cos (x 2)*sin (x 1),-sin (x 2)] k] j) x j := by
    simp_rw [show ∀ z, part (fun y => globe y k) z 0 = globeRates z (axis 0) k from
      fun z => (globePartial z _ k).lineDeriv]
    have q := ray x (axis j)
    unfold HasPartial Lebl.BasicAnalysis2.Chapter08.definition_8_3_8 HasLineDerivAt
    fin_cases k <;> simp [globeRates,axis,EuclideanSpace.single_apply,Matrix.cons_val_two]
    · convert! (q 2).sin.mul (q 1).cos using 1 <;>
      fin_cases j <;> norm_num [axis,EuclideanSpace.single_apply,C,Matrix.cons_val_two,Fin.ext_iff,Pi.mul_def] <;> ring
    · convert! (q 2).sin.mul (q 1).sin using 1 <;>
      fin_cases j <;> norm_num [axis,EuclideanSpace.single_apply,C,Matrix.cons_val_two,Fin.ext_iff,Pi.mul_def] <;> ring
    · convert! (q 2).cos using 1 <;>
      fin_cases j <;> norm_num [axis,EuclideanSpace.single_apply,C,Matrix.cons_val_two,Fin.ext_iff,Pi.mul_def]
  have r := second (i := 0) (j := 0) (C := fun _ => 0) l d p
    (globePartial x _) (globePartial x _) (e 0)
  have w := second (i := 0) (j := 1) (C := C) l d p
    (globePartial x _) (globePartial x _) (e 1)
  exact ⟨by simpa [a] using r,by rw [w]; simp [a,b,C,Fin.sum_univ_succ]; ring⟩

theorem answer_5_4_13 {f : E 3 → ℝ} (x : E 3)
    (d : ∀ᶠ z in 𝓝 (globe x), DifferentiableAt ℝ f z)
    (p : ∀ k, DifferentiableAt ℝ (slice f k) (globe x)) :
    let H := fun i j => Mixed f j i (globe x)
    let g := part f (globe x)
    let u := x 1
    let v := x 2
    Mixed (f ∘ globe) 0 0 x =
      sin v^2*(H 0 0*cos u^2+H 1 1*sin u^2+H 0 1*sin (2*u))+
      H 2 2*cos v^2+sin (2*v)*(H 0 2*cos u+H 1 2*sin u) ∧
    Mixed (f ∘ globe) 1 0 x =
      sin v*(g 1*cos u-g 0*sin u)+x 0*sin v^2*
        ((H 1 1-H 0 0)*sin (2*u)/2+H 0 1*cos (2*u))+
      x 0*sin (2*v)*(H 2 1*cos u-H 2 0*sin u)/2 := by
  intro H g u v
  have b (i) : nearby f (globe x) i := by
    filter_upwards [d] with z hz
    have w := hz.hasFDerivAt.hasLineDerivAt (axis i)
    rw [show part f z i = _ from w.lineDeriv]
    exact w
  have s (i j) : Mixed f j i (globe x) = Mixed f i j (globe x) :=
    exercise_5_3_22_a (b i) (b j) (p i) (p j)
  obtain ⟨a,c⟩ := exercise_5_4_13 x d p
  rw [a,c]
  simp [H,g,u,v,bilinear,globeRates,axis,EuclideanSpace.single_apply,Fin.sum_univ_succ,
    Real.sin_two_mul,Real.cos_two_mul',s 0 1,s 0 2,s 1 2]
  constructor <;> ring

abbrev SecondPolarEntries := @example_5_4_5 -- 356:3-101
abbrev PolarLaplacianAwayFromThePole := @exercise_5_4_9 -- 368:10-17
abbrev ConformalLaplacianScaling := @exercise_5_4_10 -- 368:18-22
abbrev SecondSphericalRadialAndAzimuthEntries := @exercise_5_4_13 -- 368:32-34
abbrev DoubleAngleSphericalEntries := @answer_5_4_13 -- 569:40-55

end Trench.IntroductionToRealAnalysis.Chapter05
