import Trench.IntroductionToRealAnalysis.Chapter06.RootBranches
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

noncomputable section
namespace Trench.IntroductionToRealAnalysis.Chapter06
open Set Real Matrix Function Filter
open scoped Topology
open Chapter05 (E ray)
open Lebl.BasicAnalysis2.Chapter08 (coord axis normSquarePlane)

def planeRadius (x : E 2) := √(x 0^2+x 1^2)

lemma radiusRay (x v : E 2) (p : 0 < x 0^2+x 1^2) :
    HasDerivAt (fun t : ℝ => planeRadius (x+t • v))
      ((x 0*v 0+x 1*v 1)/planeRadius x) 0 := by
  have d := ray x v
  convert! (((d 0).pow 2).add ((d 1).pow 2)).sqrt (by simpa using p.ne') using 1
  all_goals simp [planeRadius,Pi.pow_def,Pi.add_def] <;> ring

private lemma normalized {x y r : ℝ} (hr : 0 < r) (hy : 0 < y) (e : r^2 = x^2+y^2) :
    x/r ≠ -1 ∧ x/r ≠ 1 ∧ √(1-(x/r)^2) = y/r := by
  refine ⟨fun h => ?_,fun h => ?_,?_⟩
  · have := (div_eq_iff hr.ne').mp h; nlinarith
  · have := (div_eq_iff hr.ne').mp h; nlinarith
  · rw [show 1-(x/r)^2 = (y/r)^2 by field_simp; nlinarith,sqrt_sq (div_pos hy hr).le]

def argRate (x v : E 2) := (x 0*v 1-x 1*v 0)/(x 0^2+x 1^2)

theorem exercise_6_3_15_a (x v : E 2) (hy : 0 < x 1) :
    HasLineDerivAt ℝ (fun z => arccos (z 0/planeRadius z)) (argRate x v) x v := by
  have p : 0 < x 0^2+x 1^2 := by positivity
  have q : 0 < planeRadius x := sqrt_pos.mpr p
  have e : planeRadius x ^ 2 = x 0^2+x 1^2 := sq_sqrt p.le
  obtain ⟨l,r,s⟩ := normalized q hy e
  have d := (ray x v 0).div (radiusRay x v p) (by simpa using q.ne')
  unfold HasLineDerivAt
  convert! (hasDerivAt_arccos (by simpa using l) (by simpa using r)).comp 0 d using 1
  all_goals try rfl
  simp [s,argRate,← e]; field_simp; linear_combination (v 0) * e

theorem exercise_6_3_15_b (x v : E 2) (hx : 0 < x 0) :
    HasLineDerivAt ℝ (fun z => arcsin (z 1/planeRadius z)) (argRate x v) x v := by
  have p : 0 < x 0^2+x 1^2 := by positivity
  have q : 0 < planeRadius x := sqrt_pos.mpr p
  have e : planeRadius x ^ 2 = x 0^2+x 1^2 := sq_sqrt p.le
  obtain ⟨l,r,s⟩ := normalized q hx (e.trans (add_comm _ _))
  have d := (ray x v 1).div (radiusRay x v p) (by simpa using q.ne')
  unfold HasLineDerivAt
  convert! (hasDerivAt_arcsin (by simpa using l) (by simpa using r)).comp 0 d using 1
  all_goals try rfl
  simp [s,argRate,← e]; field_simp; linear_combination -v 1 * e

theorem exercise_6_3_15_c (x v : E 2) (hx : x 0 ≠ 0) :
    HasLineDerivAt ℝ (fun z => arctan (z 1/z 0)) (argRate x v) x v := by
  have d := (ray x v 1).div (ray x v 0) (by simpa using hx)
  unfold HasLineDerivAt
  convert! (hasDerivAt_arctan _).comp 0 d using 1
  have p : 0 < x 0^2+x 1^2 := by positivity
  have q : 0 < 1+(x 1/x 0)^2 := by positivity
  all_goals try rfl
  simp [argRate]; field_simp <;> ring

theorem p426_l18 (r t : ℝ) (p : 0 < r) :
    let x := polar !₂[r,t]
    x 0/r = cos t ∧ x 1/r = sin t ∧ (cos t ≠ 0 → x 1/x 0 = tan t) ∧
    sin (arccos 0) ≠ -1 ∧ cos (arcsin 0) ≠ -1 ∧ cos (arctan 0) ≠ -1 ∧
    polar !₂[r,π/2] 0 = 0 := by
  intro x; simp [x,polar,p.ne',tan_eq_sin_div_cos] <;> norm_num
  intro t; field_simp

def p426_l37 (f : E 2 → E 2) (S : Set (E 2)) :=
  p395_l32 f S ∧ ∀ x ∈ S, D f x 0 0 = D f x 1 1 ∧ D f x 0 1 = -D f x 1 0

theorem exercise_6_3_17 {F : E 2 → E 2} {S : Set (E 2)}
    (r : p415_l05 F S) (h : p426_l37 F S) :
    ∃ G, LeftInvOn G F S ∧ p426_l37 G (F '' S) := by
  obtain ⟨U,s,r⟩ := r
  let G := invFunOn F U
  have l : LeftInvOn G F U := r.2.1.leftInvOn_invFunOn
  obtain ⟨t,e⟩ := theorem_6_3_3 r l
  refine ⟨G,fun _ m => l (s m),⟨F '' U,t.1,image_mono s,t.2.2.1⟩,?_⟩
  rintro _ ⟨x,m,rfl⟩
  have p := r.2.2.2 x (s m)
  obtain ⟨a,b⟩ := h.2 x m
  let M := D F x
  let d := M.det
  have w : M⁻¹ = !![M 1 1/d,-M 0 1/d;-M 1 0/d,M 0 0/d] := by
    apply Matrix.inv_eq_right_inv
    have k : d ≠ 0 := p
    have t : d = M 0 0*M 1 1-M 0 1*M 1 0 := det_fin_two _
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [mul_apply,Fin.sum_univ_two,one_apply] <;> field_simp <;> nlinarith
  rw [e x (s m),w]; simp [M,a,b]; ring

theorem p426_l49_counterexample (x : E 2) :
    D (act (1 : Mat 2 2)) x 0 0 ≠ D (act (1 : Mat 2 2)) x 0 1 := by
  simp [example_6_2_3,one_apply]

def logBranch (G : E 2 → E 2) (u : E 2) : E 2 := !₂[log ‖u‖,G u 1]

theorem example_6_3_9 {G : E 2 → E 2} {T : Set (E 2)} (h : ArgChart G T) :
    p419_l32 spiral (logBranch G) T ∧ ∀ z ∈ T,
    D (logBranch G) z = !![z 0/‖z‖^2,z 1/‖z‖^2;-z 1/‖z‖^2,z 0/‖z‖^2] := by
  obtain ⟨r,p⟩ := argProperties h
  have c : ContDiff ℝ 1 spiral := by
    rw [contDiff_piLp]; intro i; fin_cases i <;> simp [spiral] <;> fun_prop
  have d : ContDiffOn ℝ 1 (logBranch G) T := by
    intro z m
    have g := r.2.2.1.contDiffAt (r.1.mem_nhds m)
    have nz := norm_pos_iff.mp (p z m).2.2
    apply ContDiffAt.contDiffWithinAt
    rw [contDiffAt_piLp]; intro i; fin_cases i
    · exact ((contDiffAt_id.norm ℝ nz).log (norm_ne_zero_iff.mpr nz))
    · exact (coord 1).contDiff.contDiffAt.comp z g
  have l (z) (m : z ∈ T) : spiral (logBranch G z) = z := by
    obtain ⟨e,a,b⟩ := p z m
    refine Eq.trans ?_ e
    ext i; fin_cases i <;> simp [spiral,logBranch,polar,exp_log b,a]
  obtain ⟨w,e⟩ := rightBranch r.1 c d l
  refine ⟨w,fun z m => ?_⟩
  have t : D spiral (logBranch G z) = !![z 0,-z 1;z 1,z 0] := by
    rw [(exercise_6_2_12_b_corrected _).1,l z m]
  rw [e z m,t]; apply Matrix.inv_eq_right_inv
  have nz := (p z m).2.2
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [mul_apply,Fin.sum_univ_two,one_apply] <;> field_simp <;> nlinarith [normSquarePlane z]

theorem p422_l25 {G H : E 2 → E 2} {z : E 2} (g : spiral (G z) = z)
    (h : spiral (H z) = z) : ∃ k : ℤ, G z-H z = !₂[0,2*π*k] := by
  obtain ⟨a,k,b⟩ := (example_6_3_5 _ _).mp (g.trans h.symm)
  exact ⟨k,samePair (sub_eq_zero.mpr a) b⟩

theorem p422_l26 {G H : E 2 → E 2} {T : Set (E 2)}
    (g : p419_l32 spiral G T) (h : p419_l32 spiral H T) (c : IsPreconnected T) :
    ∃ k : ℤ, ∀ z ∈ T, G z-H z = !₂[0,2*π*k] := by
  have prop {K} (q : p419_l32 spiral K T) :
      ContinuousOn K T ∧ ∀ z ∈ T, spiral (K z) = z := by
    obtain ⟨S,r,rfl,l⟩ := q
    refine ⟨(theorem_6_3_3 r l).1.2.2.1.continuousOn,?_⟩
    rintro _ ⟨x,hx,rfl⟩; rw [l hx]
  obtain ⟨d,a⟩ := prop g
  obtain ⟨e,b⟩ := prop h
  have f (z) (m : z ∈ T) := (example_6_3_5 _ _).mp ((a z m).trans (b z m).symm)
  rcases T.eq_empty_or_nonempty with rfl | ⟨x,m⟩
  · exact ⟨0,by simp⟩
  obtain ⟨k,t⟩ := (f x m).2
  have w := ((coord 1).continuous.comp_continuousOn d).sub
    ((coord 1).continuous.comp_continuousOn e)
  exact ⟨k,fun z hz => samePair (sub_eq_zero.mpr (f z hz).1)
    ((constantTurn c w (fun y hy => (f y hy).2) hz m).trans t)⟩

theorem p419_l41 :
    ∃ T : Set (E 2), T.Nonempty ∧ ∃ G : ℤ → E 2 → E 2,
      (∀ j, p419_l32 spiral (G j) T) ∧ ∀ i j, EqOn (G i) (G j) T → i = j := by
  let T := {x : E 2 | ¬(0 ≤ x 0 ∧ x 1 = 0)}
  have m : (!₂[0,1] : E 2) ∈ T := by norm_num [T]
  obtain ⟨H,k,e⟩ := p420_l83_corrected (example_6_3_7 0 0).1 m
  exact ⟨T,⟨_,m⟩,fun i => logBranch (H i),fun j => (example_6_3_9 (e j).1).1,
    fun _ _ h => k (by simpa [logBranch] using congrArg (fun z : E 2 => z 1) (h m))⟩

abbrev InverseCosineOnUpperHalfPlane := @exercise_6_3_15_a -- 426:6-11
abbrev InverseSineOnRightHalfPlane := @exercise_6_3_15_b -- 426:12-15
abbrev InverseTangentAwayFromVertical := @exercise_6_3_15_c -- 426:16-17
abbrev ProjectionsLoseTheQuadrant := @p426_l18 -- 426:18-19
abbrev PlaneCauchyRiemannConditions := @p426_l37 -- 426:37-45
abbrev AnalyticRegularMapHasAnalyticInverse := @exercise_6_3_17 -- 426:37-49
abbrev SecondInverseCoordinateMustBeY := @p426_l49_counterexample -- 426:46-49
abbrev ExponentialPolarBranchAndDerivative := @example_6_3_9 -- 422:5-59
abbrev LogarithmBranchesDifferByTurns := @p422_l25 -- 422:25-32
abbrev OneTurnOffsetOnAConnectedLogDomain := @p422_l26 -- 422:25-32
abbrev InfinitelyManyLogarithmsOfOneSlitPlane := @p419_l41 -- 419:40-42

end Trench.IntroductionToRealAnalysis.Chapter06
