import Lebl.BasicAnalysis2.Chapter09.Star
import Lebl.BasicAnalysis2.Chapter09.OpenRectangle

noncomputable section
namespace Lebl.BasicAnalysis2.Chapter09
open Set Real Chapter08 Lebl.BasicAnalysis1.Chapter05
open scoped Matrix

def ydx : Form 2 := fun p => ![p 1,0]

theorem example_9_3_1 :
    Trip ydx univ (plane 0 0) (plane 1 0) 0 ∧
    Trip ydx univ (plane 0 0) (plane 1 0) (1/6) ∧ ¬Independent ydx univ := by
  have graph {f d : ℝ → ℝ} (h : COne f d 0 1) (l : f 0 = 0) (r : f 1 = 0) :
      Trip ydx univ (plane 0 0) (plane 1 0) (area f 0 1) := by
    obtain ⟨k,v,_⟩ := example_9_2_4 zero_lt_one h
    refine ⟨_,_,_,k.pieces,fun _ _ => mem_univ _,by simp [l],by simp [r],?_⟩
    have e (t : ℝ) : pairing ydx (plane t (f t)) (plane 1 (d t)) = f t := by
      simp [pairing,ydx,Fin.sum_univ_two,plane]
    simpa only [e] using! (p077_l53 (L := pairing ydx) zero_le_one v
      (by simpa only [e] using h.cont)).2
  have A : Trip ydx univ (plane 0 0) (plane 1 0) 0 := by
    simpa [(example_5_1_11 (show (0:ℝ) ≤ 1 by norm_num) 0).2] using graph
      (f := fun _ => 0) (d := fun _ => 0)
      ⟨fun t _ => (hasDerivAt_const t _).hasDerivWithinAt,continuousOn_const⟩ rfl rfl
  have B : Trip ydx univ (plane 0 0) (plane 1 0) (1/6) := by
    have e : area (fun t => (1-t)*t) 0 1 = 1/6 := by
      rw [everywhere (F := fun t => t^2/2-t^3/3) (by fun_prop) ?_]
      · norm_num
      intro t
      convert! (((hasDerivAt_id' t).pow 2).div_const 2).sub
        (((hasDerivAt_id' t).pow 3).div_const 3) using 1
      norm_num; ring
    rw [← e]
    exact graph (d := fun t => -1*t+(1-t)*1)
      ⟨fun t _ => (((hasDerivAt_id' t).const_sub 1).mul (hasDerivAt_id' t)).hasDerivWithinAt,
        by fun_prop⟩ (by norm_num) (by norm_num)
  exact ⟨A,B,fun k => by have := k A B; norm_num at this⟩
abbrev StraightAndParabolic := example_9_3_1 -- 83:29-60 The horizontal segment and the parabolic graph have the same ends but costs zero and one sixth for y dx.

theorem exercise_9_3_1 : PotentialOn univ
    (fun z : E 2 => ![z 0*exp (z 0^2+z 1^2),z 1*exp (z 0^2+z 1^2)])
    (fun z => exp (z 0^2+z 1^2)/2) := by
  refine partialPotential isOpen_univ (fun i => by fin_cases i <;> simp <;> fun_prop) ?_
  intro z _ i
  have k (j : Fin 2) : HasDerivAt (fun t : ℝ => (z+t • axis i) j) (axis i j) 0 := by
    simpa only [one_smul,zero_smul,add_zero,Function.comp_def] using! (coord j).hasFDerivAt.comp_hasDerivAt 0
      (((hasDerivAt_id' (0:ℝ)).smul_const (axis i)).const_add z)
  unfold HasPartial definition_8_3_8 HasLineDerivAt
  convert! ((((k 0).pow 2).add ((k 1).pow 2)).exp.div_const 2) using 1
  fin_cases i <;> simp [axis,EuclideanSpace.single_apply] <;> ring
abbrev RadialExponentialPotential := exercise_9_3_1 -- 89:5-5 Half the exponential of squared radius has the required two partial derivatives.

theorem exercise_9_3_2 : ∃ (w f : E 2 → ℝ), PotentialOn univ
    (fun z : E 2 => ![exp (z 0*z 1),w z]) f := by
  let F := fun y x : ℝ => exp (x*y)
  let G := fun y x : ℝ => x*exp (x*y)
  obtain ⟨C,D,_⟩ := exercise_9_1_9 (f := F) (g := G) (r := fun _ => 0)
    contDiff_const (by unfold Function.uncurry F; fun_prop)
    (by unfold Function.uncurry G; fun_prop) (fun y x => by
      simpa [F,G,mul_comm] using ((hasDerivAt_id' y).const_mul x).exp)
  let f := fun z : E 2 => 0 + area (F (z 1)) 0 (z 0)
  have c : ContDiff ℝ 1 (fun z : E 2 => plane (z 1) (z 0)) := by
    rw [contDiff_piLp]; intro i; fin_cases i <;> simp [plane] <;> fun_prop
  refine ⟨fun z => part f z 1,f,(C.comp c).contDiffOn,?_⟩
  intro z _
  funext i; fin_cases i
  · have H : HasPartial f (exp (z 0*z 1)) z 0 := by
      simpa [HasPartial,definition_8_3_8,HasLineDerivAt,f,F,axis,Function.comp_def] using
        (D (z 1) (z 0)).comp_of_eq 0 ((hasDerivAt_id' 0).const_add (z 0)) (by simp)
    exact H.lineDeriv
  rfl
abbrev CompleteExponentialForm := exercise_9_3_2 -- 89:6-7 Integrate the specified coefficient horizontally from zero and take the other partial, avoiding division on the axis.

theorem p088_l08 (z : E 2) (hz : z ∈ punctured) :
    cross angular z 0 1 = (z 1^2-z 0^2)/(z 0^2+z 1^2)^2 ∧
    cross angular z 1 0 = (z 1^2-z 0^2)/(z 0^2+z 1^2)^2 := by
  have p := (radialPositive hz).ne'
  have k (i j : Fin 2) : HasDerivAt (fun t : ℝ => (z+t • axis i) j) (axis i j) 0 := by
    simpa only [one_smul,zero_smul,add_zero,Function.comp_def] using! (coord j).hasFDerivAt.comp_hasDerivAt 0
      (((hasDerivAt_id' (0:ℝ)).smul_const (axis i)).const_add z)
  have D (i : Fin 2) := ((k i 0).pow 2).add ((k i 1).pow 2)
  constructor
  · have d := ((k 1 1).neg.div (D 1) (by simpa using p)).deriv
    unfold cross part lineDeriv
    simp only [angular,Matrix.cons_val_zero]
    simp only [Pi.div_def,Pi.add_def,Pi.neg_def,Pi.pow_def] at d
    rw [d]
    simp [axis]; ring
  have d := ((k 0 0).div (D 0) (by simpa using p)).deriv
  unfold cross part lineDeriv
  simp only [angular,Matrix.cons_val_one,Matrix.head_cons,Matrix.tail_cons,Matrix.cons_val_zero]
  simp only [Pi.div_def,Pi.add_def,Pi.neg_def,Pi.pow_def] at d
  rw [d]
  simp [axis]; ring
abbrev AngularCrossDerivatives := p088_l08 -- 88:3-24 Differentiate each angular coefficient in the other coordinate to obtain the same rational expression.

theorem example_9_3_7 : ClosedForm angular punctured ∧ ¬∃ f, PotentialOn punctured angular f := by
  have o : IsOpen punctured := isClosed_singleton.isOpen_compl
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro i
    fin_cases i <;> simp [angular] <;>
      exact ContDiffOn.div (by fun_prop) (by fun_prop) fun _ h => (radialPositive h).ne'
  · intro z hz i j
    have H := (p088_l08 z hz).1.trans (p088_l08 z hz).2.symm
    fin_cases i <;> fin_cases j <;> first | rfl | exact H | exact H.symm
  rintro ⟨f,h⟩
  have j : Pieces circle 0 (2*π) := by simpa using (turnRegular one_ne_zero two_pi_pos).pieces
  have e := exercise_9_3_3 o h j fun t _ => by simpa using turnAvoids 1 t
  rw [example_9_2_11.1,show circle (2*π) = circle 0 by simp [circle],sub_self] at e
  exact two_pi_pos.ne' e
abbrev AngularObstruction := example_9_3_7 -- 88:3-30 The angular form is closed on the punctured plane but its nonzero period forbids a global potential.

theorem exercise_9_3_10_counterexample :
    let R := slitᶜ
    let γ := turn 2
    Pieces γ 0 (2*π) ∧ MapsTo γ (Icc 0 (2*π)) punctured ∧ ClosedPath γ 0 (2*π) ∧
    R ∩ Trace γ 0 (2*π) = {plane (-1) 0} ∧
    ¬∃ l : ℤ, |l| ≤ 1 ∧ Work angular γ 0 (2*π) = 2*π*l := by
  intro R γ
  refine ⟨(turnRegular two_ne_zero two_pi_pos).pieces,fun t _ => turnAvoids 2 t,?_,?_,?_⟩
  · simp [ClosedPath,p071_l37,γ,turn,circle,show 2*(2*π) = 2*π+2*π by ring,
      sin_add_two_pi,cos_add_two_pi]
  · rw [show Trace γ 0 (2*π) = Trace circle 0 (2*π) from example_9_2_13.1.symm]
    ext z
    simp only [R,slit,compl_compl,mem_inter_iff,mem_setOf,mem_singleton_iff]
    constructor
    · rintro ⟨⟨a,b⟩,t,ht,rfl⟩
      change cos t ≤ 0 at a
      change sin t = 0 at b
      have l : cos t = -1 := by nlinarith [sin_sq_add_cos_sq t]
      rw [circle,l,b]
    rintro rfl
    exact ⟨⟨by norm_num [plane],rfl⟩,π,⟨pi_pos.le,by linarith [pi_pos]⟩,by simp [circle]⟩
  rintro ⟨l,h,e⟩
  rw [show Work angular γ 0 (2*π) = 2*(2*π-0) from turnWork _ two_pi_pos.le _ (.inl rfl)] at e
  have H : (l:ℝ) ≤ 1 := by exact_mod_cast (le_trans (le_abs_self _) h)
  nlinarith [pi_pos]
abbrev DistinctCrossingsDoNotBoundTurns := exercise_9_3_10_counterexample -- 90:3-21 A double traversal has just one distinct point on the cut but winding two.

end Lebl.BasicAnalysis2.Chapter09
