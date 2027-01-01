import Trench.IntroductionToRealAnalysis.Chapter06.Charts
import Trench.IntroductionToRealAnalysis.Chapter05.Partials
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle

noncomputable section
namespace Trench.IntroductionToRealAnalysis.Chapter06
open Set Function Real
open scoped ContDiff
open Chapter05 (E)
open Chapter05.Partials (normSquarePlane)

theorem polarSmooth (k : ℕ∞ω) : ContDiff ℝ k polar := by
  rw [contDiff_piLp]; intro i; fin_cases i <;> simp [polar] <;> fun_prop

theorem polarLength (z : E 2) : ‖polar z‖ = |z 0| := by
  rw [← abs_norm,← sq_eq_sq_iff_abs_eq_abs,normSquarePlane]
  change (z 0*cos (z 1))^2+(z 0*sin (z 1))^2 = _
  linear_combination z 0^2*cos_sq_add_sin_sq (z 1)

theorem sameAngle {z w : E 2} (hz : 0 < z 0) (hw : 0 < w 0) (h : polar z = polar w) :
    z 0 = w 0 ∧ (z 1 : Angle) = w 1 := by
  have r : z 0 = w 0 := by
    simpa [polarLength,abs_of_pos hz,abs_of_pos hw] using congrArg norm h
  have c : z 0*cos (z 1) = w 0*cos (w 1) := congrArg (fun x : E 2 => x 0) h
  have s : z 0*sin (z 1) = w 0*sin (w 1) := congrArg (fun x : E 2 => x 1) h
  rw [r] at c s
  exact ⟨r,Angle.cos_sin_inj (mul_left_cancel₀ hw.ne' c) (mul_left_cancel₀ hw.ne' s)⟩

theorem polarRepresentation (w : E 2) (hw : w ≠ 0) :
    ∃ z : E 2, (0 < z 0 ∧ z 1 ∈ Ico 0 (2*π)) ∧ polar z = w := by
  let c : ℂ := ⟨w 0,w 1⟩
  have n : c ≠ 0 := fun h => hw (by
    ext i; fin_cases i
    · exact congrArg Complex.re h
    · exact congrArg Complex.im h)
  let t := toIcoMod two_pi_pos 0 c.arg
  have e : (t : Angle) = c.arg := Angle.coe_toIcoMod _ _
  have a : cos t = cos c.arg := by simpa using congrArg Angle.cos e
  have b : sin t = sin c.arg := by simpa using congrArg Angle.sin e
  refine ⟨!₂[‖c‖,t],⟨norm_pos_iff.mpr n,by
    simpa using toIcoMod_mem_Ico two_pi_pos 0 c.arg⟩,?_⟩
  ext i; fin_cases i
  · change ‖c‖*cos t = w 0; rw [a]; exact Complex.norm_mul_cos_arg c
  · change ‖c‖*sin t = w 1; rw [b]; exact Complex.norm_mul_sin_arg c

theorem spiralRange : range spiral = {0}ᶜ := by
  ext w; constructor
  · rintro ⟨x,rfl⟩
    have h : ‖spiral x‖ = |exp (x 0)| := polarLength !₂[exp (x 0),x 1]
    exact norm_ne_zero_iff.mp (by rw [h]; positivity)
  · intro h
    obtain ⟨z,hz,rfl⟩ := polarRepresentation w h
    exact ⟨!₂[log (z 0),z 1],by ext i; fin_cases i <;> simp [spiral,polar,exp_log hz.1]⟩

theorem polarFibres : Surjective polar ∧ ∀ w, Set.Infinite {z | polar z = w} := by
  have all (w : E 2) : ∃ z, polar z = w := by
    by_cases h : w = 0
    · exact ⟨0,by rw [h]; ext i; fin_cases i <;> simp [polar]⟩
    · obtain ⟨z,_,e⟩ := polarRepresentation w h; exact ⟨z,e⟩
  refine ⟨all,fun w => ?_⟩
  obtain ⟨z,rfl⟩ := all w
  apply infinite_of_injective_forall_mem (f := fun k : ℕ => (!₂[z 0,z 1+k*(2*π)] : E 2))
  · intro j k h
    have e : z 1+j*(2*π) = z 1+k*(2*π) := congrArg (fun x : E 2 => x 1) h
    exact_mod_cast mul_right_cancel₀ two_pi_pos.ne' (add_left_cancel e)
  · intro k
    ext i; fin_cases i <;> simp [polar,cos_add_nat_mul_two_pi,sin_add_nat_mul_two_pi]

-- Squaring a complex number, written in real coordinates.
def complexSquare (z : E 2) : E 2 := !₂[z 0^2-z 1^2,2*z 0*z 1]

theorem squareNonzero {z : E 2} (h : z ≠ 0) : complexSquare z ≠ 0 := by
  intro e
  have a : z 0^2-z 1^2 = 0 := congrArg (fun x : E 2 => x 0) e
  have b : 2*z 0*z 1 = 0 := congrArg (fun x : E 2 => x 1) e
  apply h; apply norm_eq_zero.mp; apply pow_eq_zero_iff two_ne_zero |>.mp
  rw [normSquarePlane]
  apply pow_eq_zero_iff two_ne_zero |>.mp
  linear_combination (z 0^2-z 1^2)*a+2*z 0*z 1*b

theorem squareRoots {w : E 2} (h : w ≠ 0) :
    ∃ a : E 2, ∀ z, complexSquare z = w ↔ z = a ∨ z = -a := by
  obtain ⟨p,hp,rfl⟩ := polarRepresentation w h
  let a := polar !₂[√(p 0),p 1/2]
  have e : complexSquare a = polar p := by
    have s := sq_sqrt hp.1.le
    have c := cos_sq' (p 1/2)
    have u := cos_two_mul (p 1/2)
    have v := sin_two_mul (p 1/2)
    rw [show 2*(p 1/2) = p 1 by ring] at u v
    ext i; fin_cases i
    · change (√(p 0)*cos (p 1/2))^2-(√(p 0)*sin (p 1/2))^2 = p 0*cos (p 1)
      rw [u]; linear_combination (cos (p 1/2)^2-sin (p 1/2)^2)*s-p 0*c
    · change 2*(√(p 0)*cos (p 1/2))*(√(p 0)*sin (p 1/2)) = p 0*sin (p 1)
      rw [v]; linear_combination 2*cos (p 1/2)*sin (p 1/2)*s
  have even (z : E 2) : complexSquare (-z) = complexSquare z := by
    ext i; fin_cases i <;> simp [complexSquare]
  refine ⟨a,fun z => ⟨fun q => ?_,?_⟩⟩
  · rw [← e] at q
    have x : z 0^2-z 1^2 = a 0^2-a 1^2 := congrArg (fun x : E 2 => x 0) q
    have y : 2*z 0*z 1 = 2*a 0*a 1 := congrArg (fun x : E 2 => x 1) q
    have m : ‖z-a‖^2*‖z+a‖^2 = 0 := by
      simp only [normSquarePlane,PiLp.sub_apply,PiLp.add_apply]
      linear_combination (z 0^2-z 1^2-a 0^2+a 1^2)*x+(2*z 0*z 1-2*a 0*a 1)*y
    rcases mul_eq_zero.mp m with t|t
    · exact .inl (sub_eq_zero.mp (norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp t)))
    · exact .inr (eq_neg_of_add_eq_zero_left
        (norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp t)))
  · rintro (rfl|rfl)
    · exact e
    · exact (even a).trans e

end Trench.IntroductionToRealAnalysis.Chapter06
