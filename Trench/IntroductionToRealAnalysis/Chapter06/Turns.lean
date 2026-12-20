import Trench.IntroductionToRealAnalysis.Chapter06.InverseTables
import Lebl.BasicAnalysis2.Chapter08.Polar

noncomputable section
namespace Trench.IntroductionToRealAnalysis.Chapter06
open Set Filter Function Real Matrix
open scoped Topology
open Chapter05 (E)
open Lebl.BasicAnalysis2.Chapter08 (sameAngle polarRepresentation polarLength normSquarePlane)

abbrev p407_l74 := @Lebl.BasicAnalysis2.Chapter08.exercise_8_5_8_d

abbrev p408_l03 := @polarLength

def sector (b : ℝ) := {x : E 2 | 0 < x 0 ∧ x 1 ∈ Ico b (b+2*π)}
def principal (b : ℝ) := invFunOn polar (sector b)

lemma samePair {x y : E 2} (a : x 0 = y 0) (b : x 1 = y 1) : x = y := by
  ext i; fin_cases i; exact a; exact b

lemma sameTurn {b x y : ℝ} (p : x ∈ Ico b (b+2*π)) (q : y ∈ Ico b (b+2*π))
    (e : (x : Angle) = y) : x = y := by
  obtain ⟨k,h⟩ := Angle.angle_eq_iff_two_pi_dvd_sub.mp e
  rcases lt_trichotomy k 0 with d|d|d
  · have hk : (k:ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
    nlinarith [pi_pos,p.1,q.2]
  · simp [d] at h; exact sub_eq_zero.mp h
  · have hk : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
    nlinarith [pi_pos,p.2,q.1]

theorem p408_l13 (b : ℝ) : BijOn polar (sector b) {0}ᶜ := by
  refine ⟨fun z hz => norm_ne_zero_iff.mp (by
    change ‖Lebl.BasicAnalysis2.Chapter08.polar z‖ ≠ 0
    rw [polarLength]; exact abs_ne_zero.mpr hz.1.ne'),?_,?_⟩
  · intro x hx y hy h
    obtain ⟨a,e⟩ := sameAngle hx.1 hy.1 h
    exact samePair a (sameTurn hx.2 hy.2 e)
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := polarRepresentation y hy
    let t := toIcoMod two_pi_pos b (x 1)
    have e : (t : Angle) = x 1 := Angle.coe_toIcoMod _ _
    have c : cos t = cos (x 1) := by simpa using congrArg Angle.cos e
    have s : sin t = sin (x 1) := by simpa using congrArg Angle.sin e
    exact ⟨!₂[x 0,t],⟨hx.1,toIcoMod_mem_Ico two_pi_pos b (x 1)⟩,samePair (congrArg (x 0*·) c)
      (congrArg (x 0*·) s)⟩

lemma principal_eval {b r t : ℝ} (p : 0 < r) (s : t ∈ Ico b (b+2*π)) :
    principal b (polar !₂[r,t]) = !₂[r,t] :=
  (p408_l13 b).injOn.leftInvOn_invFunOn (show !₂[r,t] ∈ sector b from ⟨p,s⟩)

lemma polar_val {b r t : ℝ} {u : E 2} (p : 0 < r) (s : t ∈ Ico b (b+2*π))
    (e : polar !₂[r,t] = u) : principal b u = !₂[r,t] := e ▸ principal_eval p s

theorem p409_l03 : principal 0 !₂[1,1] = !₂[√2,π/4] ∧
    principal π !₂[1,1] = !₂[√2,9*π/4] := by
  have a : 9*π/4 = π/4+2*π := by ring
  constructor <;> apply polar_val (by positivity) (by constructor <;> linarith [pi_pos]) <;>
    ext i <;> fin_cases i <;> norm_num [polar,a,Real.cos_pi_div_four,Real.sin_pi_div_four,
      ← mul_div_assoc,Real.mul_self_sqrt]

theorem exercise_6_3_4_a : principal (π/2) !₂[0,1] = !₂[1,π/2] := by
  apply polar_val one_pos (by constructor <;> linarith [pi_pos]); ext i; fin_cases i <;> simp [polar]
theorem exercise_6_3_4_b : principal (π/2) !₂[1,0] = !₂[1,2*π] := by
  apply polar_val one_pos (by constructor <;> linarith [pi_pos]); ext i; fin_cases i <;> simp [polar]
theorem exercise_6_3_4_c : principal (π/2) !₂[-1,0] = !₂[1,π] := by
  apply polar_val one_pos (by constructor <;> linarith [pi_pos]); ext i; fin_cases i <;> simp [polar]
theorem exercise_6_3_4_d : principal (π/2) !₂[2,2] = !₂[2*√2,9*π/4] := by
  apply polar_val (by positivity) (by constructor <;> linarith [pi_pos])
  rw [show 9*π/4 = π/4+2*π by ring]
  ext i; fin_cases i <;> simp [polar,Real.cos_pi_div_four,Real.sin_pi_div_four] <;>
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
theorem exercise_6_3_4_e : principal (π/2) !₂[-1,1] = !₂[√2,3*π/4] := by
  apply polar_val (by positivity) (by constructor <;> linarith [pi_pos])
  rw [show 3*π/4 = π-π/4 by ring]
  ext i; fin_cases i <;> simp [polar,Real.cos_pi_div_four,Real.sin_pi_div_four] <;>
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
theorem exercise_6_3_5_a : principal (-2*π) !₂[0,1] = !₂[1,-3*π/2] := by
  apply polar_val one_pos (by constructor <;> linarith [pi_pos])
  rw [show -3*π/2 = π/2-2*π by ring]; ext i; fin_cases i <;> simp [polar]
theorem exercise_6_3_5_b : principal (-2*π) !₂[1,0] = !₂[1,-2*π] := by
  apply polar_val one_pos (by constructor <;> linarith [pi_pos])
  ext i; fin_cases i <;> simp [polar,neg_mul]
theorem exercise_6_3_5_c : principal (-2*π) !₂[-1,0] = !₂[1,-π] := by
  apply polar_val one_pos (by constructor <;> linarith [pi_pos]); ext i; fin_cases i <;> simp [polar]
theorem exercise_6_3_5_d : principal (-2*π) !₂[2,2] = !₂[2*√2,-7*π/4] := by
  apply polar_val (by positivity) (by constructor <;> linarith [pi_pos])
  rw [show -7*π/4 = π/4-2*π by ring]
  ext i; fin_cases i <;> simp [polar,Real.cos_pi_div_four,Real.sin_pi_div_four] <;>
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
theorem exercise_6_3_5_e : principal (-2*π) !₂[-1,1] = !₂[√2,-5*π/4] := by
  apply polar_val (by positivity) (by constructor <;> linarith [pi_pos])
  rw [show -5*π/4 = π-π/4-2*π by ring]
  ext i; fin_cases i <;> simp [polar,Real.cos_pi_div_four,Real.sin_pi_div_four] <;>
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]

theorem p409_l26 (b r : ℝ) (p : 0 < r) : ¬ContinuousAt (principal b) (polar !₂[r,b]) := by
  let P (t : ℝ) : E 2 := !₂[r,t]
  have c : Continuous P := by
    apply (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp (f := fun t => ![r,t])
    apply continuous_pi
    intro i; fin_cases i <;> simp [P] <;> fun_prop
  have e : polar (P (b+2*π)) = polar (P b) := by ext i; fin_cases i <;> simp [P,polar]
  intro h
  have k : ContinuousAt (principal b) (polar (P (b+2*π))) := by rwa [e]
  have t : Tendsto (principal b ∘ polar ∘ P) (𝓝[<] (b+2*π)) (𝓝 (P b)) := by
    have pc : Continuous polar := (Lebl.BasicAnalysis2.Chapter08.exercise_8_5_8_a 1).continuous
    have d := k.comp (f := polar ∘ P) (x := b+2*π) (pc.comp c).continuousAt
    have v : principal b (polar (P b)) = P b :=
      principal_eval p ⟨le_rfl,by linarith [pi_pos]⟩
    simpa only [ContinuousWithinAt,Function.comp_apply,e,v] using
      (d.continuousWithinAt (s := Iio (b+2*π)))
  have w : Tendsto P (𝓝[<] (b+2*π)) (𝓝 (P b)) := by
    apply t.congr'
    filter_upwards [Ioo_mem_nhdsLT (show b < b+2*π by linarith [pi_pos])] with x hx
    exact principal_eval p ⟨hx.1.le,hx.2⟩
  have a := congrArg (fun x : E 2 => x 1) (tendsto_nhds_unique w c.continuousWithinAt)
  change b = b+2*π at a; linarith [pi_pos]

theorem example_6_3_5 (x y : E 2) :
    spiral x = spiral y ↔ x 0 = y 0 ∧ ∃ k : ℤ, x 1-y 1 = 2*π*k := by
  constructor
  · intro e
    obtain ⟨a,b⟩ := sameAngle (z := !₂[exp (x 0),x 1]) (w := !₂[exp (y 0),y 1])
      (exp_pos _) (exp_pos _) e
    exact ⟨Real.exp_injective a,Angle.angle_eq_iff_two_pi_dvd_sub.mp b⟩
  · rintro ⟨e,k,d⟩
    have t : x 1 = y 1 + k*(2*π) := by linarith
    ext i; fin_cases i <;> simp [spiral,e,t,sin_add_int_mul_two_pi,cos_add_int_mul_two_pi]

theorem exercise_6_3_8 {S : Set (E 2)}
    (h : ∀ x ∈ S, ∀ y ∈ S, x 0 = y 0 → ∀ k : ℤ, k ≠ 0 → x 1-y 1 ≠ 2*π*k) :
    InjOn spiral S := by
  intro x hx y hy e
  obtain ⟨a,k,d⟩ := (example_6_3_5 x y).mp e
  have z : k = 0 := Classical.byContradiction fun b => h x hx y hy a k b d
  exact samePair a (sub_eq_zero.mp (by simpa [z] using d))

theorem p413_l38 (b : ℝ) :
    let S := {x : E 2 | x 1 ∈ Ico b (b+2*π)}
    let g := fun w : E 2 => (!₂[log ‖w‖,principal b w 1] : E 2)
    BijOn spiral S {0}ᶜ ∧ LeftInvOn g spiral S ∧ RightInvOn g spiral {0}ᶜ := by
  intro S g
  have l : LeftInvOn g spiral S := by
    intro x hx
    have e : principal b (spiral x) = !₂[exp (x 0),x 1] := principal_eval (exp_pos _) hx
    have v : ‖spiral x‖ = exp (x 0) :=
      (polarLength !₂[exp (x 0),x 1]).trans (abs_of_pos (exp_pos _))
    exact samePair (by simp [g,v]) (by simp [g,e])
  have m : MapsTo spiral S {0}ᶜ := fun x _ => by
    rw [← Lebl.BasicAnalysis2.Chapter08.exercise_8_5_3_a]
    exact ⟨x,rfl⟩
  have u : SurjOn spiral S {0}ᶜ := by
    intro w hw
    obtain ⟨z,hz,rfl⟩ := (p408_l13 b).surjOn hw
    refine ⟨!₂[log (z 0),z 1],hz.2,?_⟩
    ext i; fin_cases i <;> simp [spiral,polar,exp_log hz.1]
  refine ⟨⟨m,l.injOn,u⟩,l,fun w hw => ?_⟩
  obtain ⟨x,hx,rfl⟩ := u hw; rw [l hx]

theorem p414_l63 : (∀ x, J spiral x = exp (2*x 0) ∧ J spiral x ≠ 0) ∧
    ¬Injective spiral ∧ ∀ x, p410_l03 spiral x := by
  have j (x) := (exercise_6_2_12_b_corrected x).2.1
  refine ⟨fun x => ⟨j x,by rw [j]; positivity⟩,?_,fun x => ?_⟩
  · intro i
    have e := i ((example_6_3_5 !₂[0,2*π] 0).mpr ⟨rfl,1,by simp⟩)
    have h := congrArg (fun x : E 2 => x 1) e; simp at h <;> linarith [pi_pos]
  · have c : ContDiff ℝ 1 spiral := by
      rw [contDiff_piLp]; intro i; fin_cases i <;> simp [spiral] <;> fun_prop
    obtain ⟨N,_,h,_,r,_⟩ := corollary_6_3_5 isOpen_univ (mem_univ x) c.contDiffOn
      (by rw [j]; positivity)
    exact ⟨N,r.1.mem_nhds h,r.2.1⟩

abbrev PolarRepresentationAndTurnMultiplicity := @p407_l74 -- 407:74-408:16
abbrev LengthOfPolarVector := @p408_l03 -- 408:3-16
abbrev ArbitraryHalfOpenTurn := @p408_l13 -- 408:13-55
abbrev DifferentInitialRays := @p409_l03 -- 409:3-25
abbrev QuarterTurnLowerEndpoint := @exercise_6_3_4_a -- 424:14-24
abbrev PositiveAxisAtFullTurn := @exercise_6_3_4_b -- 424:25-25
abbrev NegativeAxisAtHalfTurn := @exercise_6_3_4_c -- 424:26-26
abbrev FirstDiagonalAboveCut := @exercise_6_3_4_d -- 424:27-27
abbrev SecondDiagonalAboveCut := @exercise_6_3_4_e -- 424:28-28
abbrev NegativeTurnVertical := @exercise_6_3_5_a -- 424:29-30
abbrev NegativeTurnIncludedEndpoint := @exercise_6_3_5_b -- 424:29-30
abbrev NegativeTurnHorizontal := @exercise_6_3_5_c -- 424:29-30
abbrev FirstDiagonalBelowCut := @exercise_6_3_5_d -- 424:29-30
abbrev SecondDiagonalBelowCut := @exercise_6_3_5_e -- 424:29-30
abbrev JumpAtTheInitialRay := @p409_l26 -- 409:26-30
abbrev FullTurnFibersOfExponentialPolar := @example_6_3_5 -- 413:3-37
abbrev NoTwoFullTurnRepresentatives := @exercise_6_3_8 -- 424:57-67
abbrev ExponentialStripInverse := @p413_l38 -- 413:38-414:19
abbrev NonzeroJacobianWithoutInjectivity := @p414_l63 -- 414:63-82

end Trench.IntroductionToRealAnalysis.Chapter06
