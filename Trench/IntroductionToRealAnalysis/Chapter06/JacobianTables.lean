import Trench.IntroductionToRealAnalysis.Chapter06.Differential

noncomputable section
namespace Trench.IntroductionToRealAnalysis.Chapter06
open Filter Matrix Real
open scoped Topology
open Chapter05 (E ray rowAt)
open Lebl.BasicAnalysis2.Chapter08 (axis HasPartial)

def quad (x : E 3) : E 3 :=
  !₂[x 0^2+2*x 0*x 1+x 2,x 0+2*x 0*x 2+x 1,x 0^2+x 1^2+x 2^2]

theorem example_6_2_2 :
    let a : E 3 := !₂[1,0,2]
    quad a = !₂[3,5,5] ∧ Approx quad a !![2,2,1;5,1,2;2,0,4] := by
  intro a
  refine ⟨by ext i; fin_cases i <;> norm_num [cons_val_two,cons_val_three,Fin.ext_iff,Pi.mul_def,Pi.add_def,Pi.pow_def,Pi.div_def,quad,a],error_iff.mpr (byRows ?_ ?_)⟩
  · rw [differentiableAt_piLp]; intro i; fin_cases i <;> simp [cons_val_two,cons_val_three,Pi.mul_def,Pi.add_def,Pi.pow_def,Pi.div_def,quad] <;> fun_prop
  intro i j; have d := ray a (axis j)
  change HasDerivAt (fun t : ℝ => quad (a+t • axis j) i) _ 0
  fin_cases i
  · convert! (((d 0).pow 2).add (((d 0).const_mul 2).mul (d 1))).add (d 2) using 1 <;>
      fin_cases j <;> norm_num [cons_val_two,cons_val_three,Fin.ext_iff,Pi.mul_def,Pi.add_def,Pi.pow_def,Pi.div_def,quad,a,axis,EuclideanSpace.single_apply]
  · convert! ((d 0).add (((d 0).const_mul 2).mul (d 2))).add (d 1) using 1 <;>
      fin_cases j <;> norm_num [cons_val_two,cons_val_three,Fin.ext_iff,Pi.mul_def,Pi.add_def,Pi.pow_def,Pi.div_def,quad,a,axis,EuclideanSpace.single_apply]
  · convert! (((d 0).pow 2).add ((d 1).pow 2)).add ((d 2).pow 2) using 1 <;>
      fin_cases j <;> norm_num [cons_val_two,cons_val_three,Fin.ext_iff,Pi.mul_def,Pi.add_def,Pi.pow_def,Pi.div_def,quad,a,axis,EuclideanSpace.single_apply]

def reciprocalPair (x : E 2) : E 3 :=
  !₂[x 0/(x 0^2+x 1^2),x 1/(x 0^2+x 1^2),2*x 0*x 1]

theorem example_6_2_4 :
    (∀ x : E 2, x ≠ 0 → let r := (x 0^2+x 1^2)^2
      HasFDerivAt reciprocalPair (act !![(x 1^2-x 0^2)/r,-(2*x 0*x 1)/r;
        -(2*x 0*x 1)/r,(x 0^2-x 1^2)/r;2*x 1,2*x 0]) x) ∧
    reciprocalPair !₂[1,1] = !₂[1/2,1/2,2] ∧
    Approx reciprocalPair !₂[1,1] !![0,-1/2;-1/2,0;2,2] := by
  suffices h : ∀ x : E 2, x ≠ 0 → let r := (x 0^2+x 1^2)^2
      HasFDerivAt reciprocalPair (act !![(x 1^2-x 0^2)/r,-(2*x 0*x 1)/r;
        -(2*x 0*x 1)/r,(x 0^2-x 1^2)/r;2*x 1,2*x 0]) x by
    refine ⟨h,by ext i; fin_cases i <;> norm_num [cons_val_two,cons_val_three,Fin.ext_iff,Pi.mul_def,Pi.add_def,Pi.pow_def,Pi.div_def,reciprocalPair],error_iff.mpr ?_⟩
    convert! h !₂[1,1] (fun e => by simpa using congrArg (fun x : E 2 => x 0) e) using 2
    congr 1; ext i j; fin_cases i <;> fin_cases j <;> norm_num [cons_val_two,cons_val_three]
  intro x hx r
  have q : x 0^2+x 1^2 ≠ 0 := by
    simpa [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_two] using pow_ne_zero 2 (norm_ne_zero_iff.mpr hx)
  apply byRows
  · rw [differentiableAt_piLp]; intro i; fin_cases i <;> simp [cons_val_two,cons_val_three,Pi.mul_def,Pi.add_def,Pi.pow_def,Pi.div_def,reciprocalPair] <;> fun_prop (disch := assumption)
  intro i j; have d := ray x (axis j)
  have b := ((d 0).pow 2).add ((d 1).pow 2)
  change HasDerivAt (fun t : ℝ => reciprocalPair (x+t • axis j) i) _ 0
  fin_cases i
  · convert! (d 0).div b (by simpa using q) using 1 <;>
      fin_cases j <;> norm_num [cons_val_two,cons_val_three,Fin.ext_iff,Pi.mul_def,Pi.add_def,Pi.pow_def,Pi.div_def,reciprocalPair,r,axis,EuclideanSpace.single_apply] <;> ring
  · convert! (d 1).div b (by simpa using q) using 1 <;>
      fin_cases j <;> norm_num [cons_val_two,cons_val_three,Fin.ext_iff,Pi.mul_def,Pi.add_def,Pi.pow_def,Pi.div_def,reciprocalPair,r,axis,EuclideanSpace.single_apply] <;> ring
  · convert! ((d 0).const_mul 2).mul (d 1) using 1 <;>
      fin_cases j <;> norm_num [cons_val_two,cons_val_three,Fin.ext_iff,Pi.mul_def,Pi.add_def,Pi.pow_def,Pi.div_def,reciprocalPair,r,axis,EuclideanSpace.single_apply] <;> ring

def cubicMap (x : E 3) : E 3 :=
  !₂[x 0^2-2*x 0+x 2,x 0+2*x 0*x 1+x 2^2,x 0+x 1+x 2]

theorem example_6_2_5 (x : E 3) :
    D cubicMap x = !![2*x 0-2,0,1;1+2*x 1,2*x 0,2*x 2;1,1,1] ∧
    J cubicMap x = (2*x 0-2)*(2*x 0-2*x 2)+(1+2*x 1-2*x 0) ∧
    J cubicMap !₂[1,-1,1] = -3 ∧ IsUnit (D cubicMap !₂[1,-1,1]) := by
  have h (z : E 3) : D cubicMap z = !![2*z 0-2,0,1;1+2*z 1,2*z 0,2*z 2;1,1,1] := by
    apply valueOfDerivative; apply byRows
    · rw [differentiableAt_piLp]; intro i; fin_cases i <;> simp [cons_val_two,cons_val_three,Pi.mul_def,Pi.add_def,Pi.pow_def,Pi.div_def,cubicMap] <;> fun_prop
    intro i j; have d := ray z (axis j)
    change HasDerivAt (fun t : ℝ => cubicMap (z+t • axis j) i) _ 0
    fin_cases i
    · convert! (((d 0).pow 2).sub ((d 0).const_mul 2)).add (d 2) using 1 <;>
        fin_cases j <;> norm_num [cons_val_two,cons_val_three,Fin.ext_iff,Pi.mul_def,Pi.add_def,Pi.pow_def,Pi.div_def,cubicMap,axis,EuclideanSpace.single_apply] <;> ring
    · convert! ((d 0).add (((d 0).const_mul 2).mul (d 1))).add ((d 2).pow 2) using 1 <;>
        fin_cases j <;> norm_num [cons_val_two,cons_val_three,Fin.ext_iff,Pi.mul_def,Pi.add_def,Pi.pow_def,Pi.div_def,cubicMap,axis,EuclideanSpace.single_apply] <;> ring
    · convert! ((d 0).add (d 1)).add (d 2) using 1 <;>
        fin_cases j <;> norm_num [cons_val_two,cons_val_three,Fin.ext_iff,Pi.mul_def,Pi.add_def,Pi.pow_def,Pi.div_def,cubicMap,axis,EuclideanSpace.single_apply] <;> ring
  refine ⟨h _,?_,?_,(p394_l76 _ _).mpr ?_⟩ <;> norm_num [cons_val_two,cons_val_three,Fin.ext_iff,Pi.mul_def,Pi.add_def,Pi.pow_def,Pi.div_def,J,p394_l40,h,det_fin_three] <;> ring

theorem exercise_6_2_2_a (a : E 3) : Approx (act !![3,4,0;2,-1,0;1,1,0]) a
    !![3,4,0;2,-1,0;1,1,0] := error_iff.mpr (act _).hasFDerivAt

theorem exercise_6_2_2_b :
    Approx (fun x : E 2 => (!₂[2*x 0^2+x 0*x 1+1,x 0*x 1,x 0^2+x 1^2] : E 3))
      !₂[1,-1] !![3,1;-1,1;2,-2] := by
  apply error_iff.mpr; apply byRows
  · rw [differentiableAt_piLp]; intro i; fin_cases i <;> simp <;> fun_prop
  intro i j; have d := ray (!₂[1,-1] : E 2) (axis j)
  unfold HasPartial Lebl.BasicAnalysis2.Chapter08.definition_8_3_8 HasLineDerivAt
  fin_cases i
  · convert! ((((d 0).pow 2).const_mul 2).add ((d 0).mul (d 1))).add_const 1 using 1 <;>
      fin_cases j <;> norm_num [cons_val_two,cons_val_three,Fin.ext_iff,Pi.mul_def,Pi.add_def,Pi.pow_def,Pi.div_def,axis,EuclideanSpace.single_apply]
  · convert! (d 0).mul (d 1) using 1 <;>
      fin_cases j <;> norm_num [cons_val_two,cons_val_three,Fin.ext_iff,Pi.mul_def,Pi.add_def,Pi.pow_def,Pi.div_def,axis,EuclideanSpace.single_apply]
  · convert! ((d 0).pow 2).add ((d 1).pow 2) using 1 <;>
      fin_cases j <;> norm_num [cons_val_two,cons_val_three,Fin.ext_iff,Pi.mul_def,Pi.add_def,Pi.pow_def,Pi.div_def,axis,EuclideanSpace.single_apply]

theorem exercise_6_2_2_c :
    let q := cos (π/4)
    Approx (fun x : E 3 => (!₂[sin (x 0+x 1),sin (x 1+x 2),sin (x 0+x 2)] : E 3))
      !₂[π/4,0,π/4] !![q,q,0;0,q,q;0,0,0] := by
  intro q; apply error_iff.mpr; apply byRows
  · rw [differentiableAt_piLp]; intro i; fin_cases i <;> simp <;> fun_prop
  intro i j; have d := ray (!₂[π/4,0,π/4] : E 3) (axis j)
  unfold HasPartial Lebl.BasicAnalysis2.Chapter08.definition_8_3_8 HasLineDerivAt
  fin_cases i
  · convert! ((d 0).add (d 1)).sin using 1 <;>
      fin_cases j <;> simp [cons_val_two,cons_val_three,Pi.mul_def,Pi.add_def,Pi.pow_def,Pi.div_def,q,axis,EuclideanSpace.single_apply,show π/4+π/4=π/2 by ring]
  · convert! ((d 1).add (d 2)).sin using 1 <;>
      fin_cases j <;> simp [cons_val_two,cons_val_three,Pi.mul_def,Pi.add_def,Pi.pow_def,Pi.div_def,q,axis,EuclideanSpace.single_apply,show π/4+π/4=π/2 by ring]
  · convert! ((d 0).add (d 2)).sin using 1 <;>
      fin_cases j <;> simp [cons_val_two,cons_val_three,Pi.mul_def,Pi.add_def,Pi.pow_def,Pi.div_def,q,axis,EuclideanSpace.single_apply,show π/4+π/4=π/2 by ring]

theorem exercise_6_2_15_counterexample :
    Tendsto (fun x : E 1 => ‖x‖⁻¹ • ((0 : E 1)-id (0 : E 1))) (𝓝[≠] 0) (𝓝 0) ∧
    (fun _ : E 1 => (0 : E 1)) ≠ id := by
  refine ⟨by simp,fun e => ?_⟩
  simpa [axis] using congrArg norm (congrFun e (axis 0))

theorem exercise_6_2_15_corrected {m n : ℕ} [NeZero n] (a : E n) (b c : E m)
    (A B : Mat m n) (h : Tendsto (fun x => ‖x-a‖⁻¹ •
      (tangent b A a x-tangent c B a x)) (𝓝[≠] a) (𝓝 0)) :
    tangent b A a = tangent c B a := by
  let f := tangent b A a
  let g := tangent c B a
  have t : Tendsto (fun x => ‖x-a‖) (𝓝[≠] a) (𝓝 0) := by
    simpa using ((tendsto_nhdsWithin_of_tendsto_nhds (s := {a}ᶜ)
      (tendsto_id (α := E n) (x := 𝓝 a))).sub_const a).norm
  have u : Tendsto (fun x => f x-g x) (𝓝[≠] a) (𝓝 0) := by
    apply Tendsto.congr' _ (show Tendsto _ _ (𝓝 (0 : E m)) by simpa using t.smul h)
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact smul_inv_smul₀ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hx)) _
  have d : HasFDerivAt f (act A) a := ((act A).hasFDerivAt.comp a
    ((hasFDerivAt_id a).sub_const a)).const_add b
  have v : HasFDerivAt g (act B) a := ((act B).hasFDerivAt.comp a
    ((hasFDerivAt_id a).sub_const a)).const_add c
  have e := tendsto_nhds_unique ((d.continuousAt.sub v.continuousAt).continuousWithinAt
    (s := {a}ᶜ)).tendsto u
  have eq : b = c := by simpa [f,g,tangent,p390_l82] using sub_eq_zero.mp e
  subst c
  have z : Approx f a B := by
    simpa [Approx,p390_l03,f,tangent,p390_l82,sub_add_eq_sub_sub] using h
  rw [act_inj (d.unique (error_iff.mp z))]

abbrev AffineFitAtPolynomialPoint := @example_6_2_2 -- 391:3-63
abbrev PlaneInversionAndProduct := @example_6_2_4 -- 393:42-394:42
abbrev NonsingularPolynomialPoint := @example_6_2_5 -- 394:79-395:18
abbrev ZeroThirdColumnRemainder := @exercise_6_2_2_a -- 401:12-21
abbrev PlaneQuadraticRemainder := @exercise_6_2_2_b -- 401:22-31
abbrev SineTripleRemainder := @exercise_6_2_2_c -- 401:32-41
abbrev FixedArgumentDestroysUniqueness := @exercise_6_2_15_counterexample -- 403:3-10
abbrev UniquenessOfFirstOrderAffineFit := @exercise_6_2_15_corrected -- 403:3-10

end Trench.IntroductionToRealAnalysis.Chapter06
