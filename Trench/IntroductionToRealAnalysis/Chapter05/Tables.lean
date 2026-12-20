import Trench.IntroductionToRealAnalysis.Chapter05.Directions

noncomputable section
namespace Trench.IntroductionToRealAnalysis.Chapter05
open Set Filter Real
open scoped Topology
open Lebl.BasicAnalysis2.Chapter08 (axis part HasPartial)
variable {n : ℕ}

def rowAt (f : E n → ℝ) (x : E n) (u : Fin n → ℝ) :=
  ∀ i, HasPartial f (u i) x i

def tableAt (f : E n → ℝ) (x : E n) (A : Fin n → Fin n → ℝ) :=
  ∀ i, rowAt (fun y => part f y i) x (A i)

theorem fromRow {f : E n → ℝ} {x : E n} {g : E n → Fin n → ℝ}
    {A : Fin n → Fin n → ℝ} (h : ∀ᶠ z in 𝓝 x, rowAt f z (g z))
    (d : ∀ i, rowAt (fun y => g y i) x (A i)) : tableAt f x A := by
  intro i j
  exact (d i j).congr_of_eventuallyEq (h.mono fun y hy => (hy i).lineDeriv)

def quint (z : E 2) := 3*z 0^2*z 1^3+z 0*z 1
def quintG (z : E 2) := ![6*z 0*z 1^3+z 1,9*z 0^2*z 1^2+z 0]
def quintH (z : E 2) := ![![6*z 1^3,18*z 0*z 1^2+1],![18*z 0*z 1^2+1,18*z 0^2*z 1]]

theorem example_5_3_3 (z : E 2) : rowAt quint z (quintG z) ∧ tableAt quint z (quintH z) ∧
    ∀ i j k : Fin 2, i.val+j.val+k.val = 1 →
      HasPartial (fun x => part (fun y => part quint y i) x j) (18*z 1^2) z k := by
  have g (x) : rowAt quint x (quintG x) := by
    intro i
    have d := ray x (axis i)
    have a := ((((d 0).pow 2).const_mul 3).mul ((d 1).pow 3)).add ((d 0).mul (d 1))
    change HasDerivAt (fun t : ℝ => quint (x+t • axis i)) _ _
    convert! a using 1
    fin_cases i <;> norm_num [show (⟨2,by decide⟩ : Fin 3) = 2 from rfl,Matrix.cons_val_two,quintG,axis,EuclideanSpace.single_apply] <;> ring <;> simp
  have h (x) : tableAt quint x (quintH x) := by
    apply fromRow (g := quintG) (Eventually.of_forall g)
    intro i j
    have d := ray x (axis j)
    change HasDerivAt (fun t : ℝ => quintG (x+t • axis j) i) _ _
    fin_cases i
    · convert! (((d 0).const_mul 6).mul ((d 1).pow 3)).add (d 1) using 1
      fin_cases j <;> norm_num [show (⟨2,by decide⟩ : Fin 3) = 2 from rfl,Matrix.cons_val_two,quintH,axis,EuclideanSpace.single_apply] <;> ring <;> simp
    · convert! ((((d 0).pow 2).const_mul 9).mul ((d 1).pow 2)).add (d 0) using 1
      fin_cases j <;> norm_num [show (⟨2,by decide⟩ : Fin 3) = 2 from rfl,Matrix.cons_val_two,quintH,axis,EuclideanSpace.single_apply] <;> ring <;> simp
  refine ⟨g z,h z,fun i j k e => ?_⟩
  have b : (fun x => part (fun y => part quint y i) x j) = fun x => quintH x i j :=
    funext fun x => (h x i j).lineDeriv
  rw [b]
  change HasDerivAt (fun t : ℝ => quintH (z+t • axis k) i j) _ _
  fin_cases i <;> fin_cases j <;> fin_cases k <;> norm_num at e
  · convert! ((ray z (axis 1) 1).pow 3).const_mul 6 using 1 <;>
      norm_num [show (⟨2,by decide⟩ : Fin 3) = 2 from rfl,Matrix.cons_val_two,quintH,axis,EuclideanSpace.single_apply] <;> ring <;> simp
  all_goals
    convert! (((ray z (axis 0) 0).const_mul 18).mul ((ray z (axis 0) 1).pow 2)).add_const 1
      using 1 <;> norm_num [show (⟨2,by decide⟩ : Fin 3) = 2 from rfl,Matrix.cons_val_two,quintH,axis,EuclideanSpace.single_apply] <;> ring <;> simp

def mass (x : E 3) := x 0+x 1+2*x 2
def weights : Fin 3 → ℝ := ![1,1,2]
def poly (x : E 3) := x 0^2+3*x 0*x 1*x 2+2*x 0*x 1
def amplified (x : E 3) := x 0*exp (x 1*x 2)
def drift (x : E 3) := x 2+sin (x 0^2*x 1)
def polyG (x : E 3) := ![2*x 0+3*x 1*x 2+2*x 1,3*x 0*x 2+2*x 0,3*x 0*x 1]
def ampRow (x : E 3) := ![exp (x 1*x 2),x 0*x 2*exp (x 1*x 2),x 0*x 1*exp (x 1*x 2)]
def driftG (x : E 3) := ![2*x 0*x 1*cos (x 0^2*x 1),x 0^2*cos (x 0^2*x 1),1]

theorem massD (x : E 3) (i : Fin 3) : HasDerivAt (fun t : ℝ => mass (x+t • axis i))
    (weights i) 0 := by
  have d := ray x (axis i)
  convert! ((d 0).add (d 1)).add ((d 2).const_mul 2) using 1
  fin_cases i <;> norm_num [show (⟨2,by decide⟩ : Fin 3) = 2 from rfl,Matrix.cons_val_two,weights,axis,EuclideanSpace.single_apply] <;> simp [show (0:Fin 3) ≠ 2 by decide,show (1:Fin 3) ≠ 2 by decide]

theorem exercise_5_3_5_a (x : E 3) (p : 0 < mass x) :
    rowAt (log ∘ mass) x (fun i => weights i/mass x) := by
  intro i
  simpa [HasPartial,Lebl.BasicAnalysis2.Chapter08.definition_8_3_8,HasLineDerivAt] using
    (massD x i).log (by simpa using p.ne')

theorem exercise_5_3_5_b (x : E 3) : rowAt poly x (polyG x) := by
  intro i
  have d := ray x (axis i)
  change HasDerivAt (fun t : ℝ => poly (x+t • axis i)) _ _
  convert! (((d 0).pow 2).add ((((d 0).const_mul 3).mul (d 1)).mul (d 2))).add
    (((d 0).const_mul 2).mul (d 1)) using 1
  fin_cases i <;> norm_num [show (⟨2,by decide⟩ : Fin 3) = 2 from rfl,Matrix.cons_val_two,polyG,axis,EuclideanSpace.single_apply] <;> ring <;> simp

theorem exercise_5_3_5_c (x : E 3) : rowAt amplified x (ampRow x) := by
  intro i
  have d := ray x (axis i)
  change HasDerivAt (fun t : ℝ => amplified (x+t • axis i)) _ _
  convert! (d 0).mul ((d 1).mul (d 2)).exp using 1
  fin_cases i <;> norm_num [show (⟨2,by decide⟩ : Fin 3) = 2 from rfl,Matrix.cons_val_two,ampRow,axis,EuclideanSpace.single_apply] <;> ring <;> simp

theorem exercise_5_3_5_d (x : E 3) : rowAt drift x (driftG x) := by
  intro i
  have d := ray x (axis i)
  change HasDerivAt (fun t : ℝ => drift (x+t • axis i)) _ _
  convert! (d 2).add (((d 0).pow 2).mul (d 1)).sin using 1
  fin_cases i <;> norm_num [show (⟨2,by decide⟩ : Fin 3) = 2 from rfl,Matrix.cons_val_two,driftG,axis,EuclideanSpace.single_apply] <;> ring <;> simp

theorem exercise_5_3_6_a (x : E 3) (p : 0 < mass x) :
    tableAt (log ∘ mass) x (fun i j => -(weights i*weights j)/mass x^2) := by
  apply fromRow (g := fun z i => weights i/mass z)
  · exact (((show Continuous mass by unfold mass; fun_prop).tendsto x).eventually
      (lt_mem_nhds p)).mono fun z h => exercise_5_3_5_a z h
  intro i j
  change HasDerivAt (fun t : ℝ => weights i/mass (x+t • axis j)) _ _
  simpa using! (hasDerivAt_const (0:ℝ) (weights i)).div (massD x j) (by simpa using p.ne')

theorem exercise_5_3_6_b (x : E 3) : tableAt poly x
    ![![2,3*x 2+2,3*x 1],![3*x 2+2,0,3*x 0],![3*x 1,3*x 0,0]] := by
  apply fromRow (g := polyG) (Eventually.of_forall exercise_5_3_5_b)
  intro i j
  have d := ray x (axis j)
  change HasDerivAt (fun t : ℝ => polyG (x+t • axis j) i) _ _
  fin_cases i
  · convert! (((d 0).const_mul 2).add (((d 1).const_mul 3).mul (d 2))).add ((d 1).const_mul 2) using 1
    fin_cases j <;> norm_num [show (⟨2,by decide⟩ : Fin 3) = 2 from rfl,Matrix.cons_val_two,axis,EuclideanSpace.single_apply] <;> ring <;> simp
  · convert! (((d 0).const_mul 3).mul (d 2)).add ((d 0).const_mul 2) using 1
    fin_cases j <;> norm_num [show (⟨2,by decide⟩ : Fin 3) = 2 from rfl,Matrix.cons_val_two,axis,EuclideanSpace.single_apply] <;> ring <;> simp
  · convert! ((d 0).const_mul 3).mul (d 1) using 1
    fin_cases j <;> norm_num [show (⟨2,by decide⟩ : Fin 3) = 2 from rfl,Matrix.cons_val_two,axis,EuclideanSpace.single_apply] <;> ring <;> simp

theorem exercise_5_3_6_c (x : E 3) : tableAt amplified x
    (fun i j => ![![0,x 2,x 1],![x 2,x 0*x 2^2,x 0*(1+x 1*x 2)],
      ![x 1,x 0*(1+x 1*x 2),x 0*x 1^2]] i j * exp (x 1*x 2)) := by
  apply fromRow (g := ampRow) (Eventually.of_forall exercise_5_3_5_c)
  intro i j
  have d := ray x (axis j)
  have e := ((d 1).mul (d 2)).exp
  change HasDerivAt (fun t : ℝ => ampRow (x+t • axis j) i) _ _
  fin_cases i
  · convert! e using 1
    fin_cases j <;> norm_num [show (⟨2,by decide⟩ : Fin 3) = 2 from rfl,Matrix.cons_val_two,axis,EuclideanSpace.single_apply] <;> ring <;> simp
  · convert! ((d 0).mul (d 2)).mul e using 1
    fin_cases j <;> norm_num [show (⟨2,by decide⟩ : Fin 3) = 2 from rfl,Matrix.cons_val_two,axis,EuclideanSpace.single_apply] <;> ring <;> simp
  · convert! ((d 0).mul (d 1)).mul e using 1
    fin_cases j <;> norm_num [show (⟨2,by decide⟩ : Fin 3) = 2 from rfl,Matrix.cons_val_two,axis,EuclideanSpace.single_apply] <;> ring <;> simp

theorem answer_5_3_6_c_counterexample :
    part (fun z => part amplified z 1) !₂[1,1,1] 2 ≠ exp 1 := by
  unfold part
  rw [(exercise_5_3_6_c !₂[1,1,1] 1 2).lineDeriv]
  norm_num [Matrix.cons_val_two]

theorem exercise_5_3_6_d (x : E 3) :
    let c := cos (x 0^2*x 1)
    let s := sin (x 0^2*x 1)
    let m := 2*x 0*c-2*x 0^3*x 1*s
    tableAt drift x ![![2*x 1*c-4*x 0^2*x 1^2*s,m,0],![m,-x 0^4*s,0],![0,0,0]] := by
  dsimp only
  apply fromRow (g := driftG) (Eventually.of_forall exercise_5_3_5_d)
  intro i j
  have d := ray x (axis j)
  have e := (((d 0).pow 2).mul (d 1)).cos
  change HasDerivAt (fun t : ℝ => driftG (x+t • axis j) i) _ _
  fin_cases i
  · convert! (((d 0).const_mul 2).mul (d 1)).mul e using 1
    fin_cases j <;> norm_num [show (⟨2,by decide⟩ : Fin 3) = 2 from rfl,Matrix.cons_val_two,axis,EuclideanSpace.single_apply] <;> ring <;> simp
  · convert! ((d 0).pow 2).mul e using 1
    fin_cases j <;> norm_num [show (⟨2,by decide⟩ : Fin 3) = 2 from rfl,Matrix.cons_val_two,axis,EuclideanSpace.single_apply] <;> ring <;> simp
  · fin_cases j <;> exact hasDerivAt_const _ _

abbrev PolynomialThroughThirdOrder := @example_5_3_3 -- 329:37-50
abbrev LogMassPartials := @exercise_5_3_5_a -- 345:90-90
abbrev PolynomialPartials := @exercise_5_3_5_b -- 345:91-91
abbrev ExponentialPartials := @exercise_5_3_5_c -- 345:92-92
abbrev SineDriftPartials := @exercise_5_3_5_d -- 345:93-93
abbrev LogMassHessian := @exercise_5_3_6_a -- 345:94-95
abbrev PolynomialHessian := @exercise_5_3_6_b -- 345:94-95
abbrev ExponentialHessianWithProductTerm := @exercise_5_3_6_c -- 345:94-95
abbrev MissingExponentialCrossTerm := @answer_5_3_6_c_counterexample -- 568:74-75
abbrev SineDriftHessian := @exercise_5_3_6_d -- 345:94-95

end Trench.IntroductionToRealAnalysis.Chapter05
