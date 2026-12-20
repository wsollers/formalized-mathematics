import Lebl.TastyBitsOfSeveralComplexVariables.Chapter06.Germs
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter06
open Complex Metric Set Filter
open scoped Topology Real

theorem exercise_6_1_5_c :
    (∀ᶠ x in 𝓝 (1:ℂ), DifferentiableAt ℂ log x) ∧
    ∀ U ∈ 𝓝 (1:ℂ), ∀ f : ℂ → ℂ, f =ᶠ[𝓝 1] log →
      ∃ V g, IsOpen V ∧ IsConnected V ∧ (1:ℂ) ∈ V ∧
        DifferentiableOn ℂ g V ∧ g =ᶠ[𝓝 1] log ∧ ¬ EqOn f g (U ∩ V) := by
  have m := isOpen_slitPlane.mem_nhds one_mem_slitPlane
  refine ⟨(eventually_mem_set.mpr m).mono fun _ hx => differentiableAt_log hx,?_⟩
  intro U u f h
  let t (r : ℝ) : ℂ := -(r:ℂ) * I
  have lim : Tendsto (fun r => exp (t r)) (𝓝 (0:ℝ)) (𝓝 1) := by
    have c : Continuous (fun r => exp (t r)) := by unfold t; fun_prop
    simpa [t] using c.tendsto 0
  obtain ⟨r,rp,lt,hu,he⟩ := (Eventually.and (self_mem_nhdsWithin :
    ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r) (Eventually.filter_mono nhdsWithin_le_nhds (Eventually.and (gt_mem_nhds Real.pi_pos :
    ∀ᶠ r : ℝ in 𝓝 0, r < π) (lim.eventually ((eventually_mem_set.mpr u).and h))))).exists
  let a : ℂ := ((π-r/2 : ℝ) : ℂ) * I
  let S := ball a π
  let V := exp '' S
  let g := fun z => log (z * exp (-a)) + a
  have z : (0 : ℂ) ∈ S := by
    rw [mem_ball,dist_zero_left]
    unfold a
    rw [norm_mul,norm_I,mul_one,norm_real,Real.norm_eq_abs,abs_of_pos (show 0 < π-r/2 by linarith)]
    linarith
  have mid {x : ℂ} (hx : x ∈ S) : -π < (x-a).im ∧ (x-a).im < π :=
    abs_lt.mp ((abs_im_le_norm _).trans_lt (by simpa [S,mem_ball,dist_eq_norm_sub] using hx))
  have atExp {x} (hx : x ∈ S) : g (exp x) = x := by
    simp only [g,← exp_add,← sub_eq_add_neg,log_exp (mid hx).1 (mid hx).2.le,sub_add_cancel]
  have one : (1:ℂ) ∈ V := ⟨0,z,exp_zero⟩
  have c : IsConnected S := (convex_ball _ _).isConnected ⟨0,z⟩
  refine ⟨V,g,isOpenMap_exp _ isOpen_ball,c.image exp continuous_exp.continuousOn,one,?_,?_,?_⟩
  · rintro _ ⟨x,hx,rfl⟩
    have e : exp x * exp (-a) ∈ slitPlane := by
      rw [← exp_add,← sub_eq_add_neg]
      exact expOpenPartialHomeomorph.map_source (mid hx)
    exact ((differentiableAt_log e).comp (exp x) (f := fun z => z * exp (-a)) (differentiableAt_id.mul_const _)
      |>.add_const a).differentiableWithinAt
  · have l := (differentiableAt_log one_mem_slitPlane).continuousAt
    have l' : ∀ᶠ x in 𝓝 (1:ℂ), log x ∈ S :=
      l.eventually (isOpen_ball.eventually_mem (by simpa using z : log 1 ∈ S))
    filter_upwards [l',eventually_mem_set.mpr m] with x hx h'
    simpa only [exp_log (slitPlane_ne_zero h')] using atExp hx
  · let b := t r + 2 * π * I
    have hb : b ∈ S := by
      have e : b - a = ((π-r/2 : ℝ) : ℂ) * I := by unfold a b t; push_cast; ring
      rw [show S = ball a π from rfl,mem_ball,dist_eq_norm_sub,e,norm_mul,norm_I,mul_one,
        norm_real,Real.norm_eq_abs,abs_of_pos (by linarith)]
      linarith
    have eb : exp b = exp (t r) := by simp [b,exp_add,exp_two_pi_mul_I]
    have h1 : log (exp (t r)) = t r := log_exp (by simp [t]; linarith)
      (by simp [t]; linarith)
    intro e
    have ne := (e (show exp b ∈ U ∩ V from ⟨eb.symm ▸ hu,⟨b,hb,rfl⟩⟩)).trans (atExp hb)
    rw [eb,he,h1] at ne
    have y := congrArg Complex.im ne
    simp [b,t] at y
abbrev LogarithmBranchesDisagree := exercise_6_1_5_c

end Lebl.TastyBitsOfSeveralComplexVariables.Chapter06
