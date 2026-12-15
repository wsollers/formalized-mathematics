import Zoerich.MathematicalAnalysis1.Chapter01.Relations
import Zoerich.MathematicalAnalysis1.Chapter05.StudyProblems

namespace Zoerich.MathematicalAnalysis1.AppendixC
noncomputable section
open Set Function

-- (C.1): use the finite domain and the value together, as in §5.4.
abbrev p590_l06 := @Chapter05.exercise_5_4_8
abbrev YoungDual := @p590_l06

abbrev problem_c_1_1_a := @Chapter05.exercise_5_4_8_a
abbrev ConvexityOfYoungDual := @problem_c_1_1_a

variable {I : Set ℝ} {f : ℝ → ℝ} {p : ℝ}

-- In a vertical section draw (x,u) on the curve and (x,v) on the line.
-- The signed gap need not attain its supremum.
theorem problem_c_1_1_b (hI : I.Nonempty) (hp : p ∈ (YoungDual I f).1) :
    IsLUB {d : ℝ | ∃ x ∈ I, ∃ u v : ℝ, (x,u) ∈ graph f ∧
      (x,v) ∈ graph (fun z => p*z) ∧ d = v-u} ((YoungDual I f).2 p) ∧
    IsLeast {d : ℝ | ∀ x ∈ I, p*x-d ≤ f x} ((YoungDual I f).2 p) := by
  have lub : IsLUB ((fun x => p*x-f x) '' I) ((YoungDual I f).2 p) :=
    isLUB_csSup (hI.image _) hp
  constructor
  · have e : {d : ℝ | ∃ x ∈ I, ∃ u v : ℝ, (x,u) ∈ graph f ∧
        (x,v) ∈ graph (fun z => p*z) ∧ d = v-u} = (fun x => p*x-f x) '' I := by
      ext d
      simp only [mem_setOf_eq, Chapter01.p043_l20, mem_image]
      constructor
      · rintro ⟨x,hx,_,_,rfl,rfl,rfl⟩
        exact ⟨x,hx,rfl⟩
      · rintro ⟨x,hx,rfl⟩
        exact ⟨x,hx,_,_,rfl,rfl,rfl⟩
    rw [e]
    exact lub
  · constructor
    · intro x hx
      have h : p*x-f x ≤ (YoungDual I f).2 p := lub.1 (mem_image_of_mem _ hx)
      linarith
    · intro d hd
      apply lub.2
      rintro _ ⟨x,hx,rfl⟩
      change p*x-f x ≤ d
      linarith [hd x hx]
abbrev LeastVerticalLineShift := @problem_c_1_1_b

private theorem nonpos_of_ray_bound {c M : ℝ} (h : ∀ x : ℝ, 0 ≤ x → c*x ≤ M) :
    c ≤ 0 := by
  by_contra! hc
  have z := h ((|M|+1)/c) (by positivity)
  rw [mul_div_cancel₀ _ hc.ne'] at z
  linarith [le_abs_self M]

theorem problem_c_1_1_c_abs (p : ℝ) :
    (p ∈ (YoungDual univ abs).1 ↔ |p| ≤ 1) ∧
    (|p| ≤ 1 → (YoungDual univ abs).2 p = 0) := by
  have finite (hp : |p| ≤ 1) :
      p ∈ (YoungDual univ abs).1 ∧ (YoungDual univ abs).2 p = 0 := by
    have h := Chapter05.exercise_5_4_8_d_corrected (f := abs) (p := p)
      (mem_univ (0:ℝ)) (by
        intro y _
        simpa [abs_mul] using (le_abs_self (p*y)).trans
          ((abs_mul p y).le.trans (mul_le_mul_of_nonneg_right hp (abs_nonneg y))))
    simpa using h
  refine ⟨⟨fun hp => ?_, fun h => (finite h).1⟩, fun h => (finite h).2⟩
  let M := (YoungDual univ abs).2 p
  have bound (x : ℝ) : x*p ≤ |x|+M := Chapter05.exercise_5_4_8_c (mem_univ x) hp
  have a : p-1 ≤ 0 := nonpos_of_ray_bound (M := M) (by
    intro x hx
    have h := bound x
    rw [abs_of_nonneg hx] at h
    linarith)
  have b : -p-1 ≤ 0 := nonpos_of_ray_bound (M := M) (by
    intro x hx
    have h := bound (-x)
    rw [abs_neg, abs_of_nonneg hx] at h
    linarith)
  exact abs_le.mpr ⟨by linarith, by linarith⟩
abbrev AbsoluteValueDual := @problem_c_1_1_c_abs

theorem problem_c_1_1_c_square (p : ℝ) :
    p ∈ (YoungDual univ (fun x => x^2)).1 ∧
    (YoungDual univ (fun x => x^2)).2 p = p^2/4 := by
  have h := Chapter05.exercise_5_4_8_d_corrected (f := fun x => x^2) (p := p)
    (mem_univ (p/2)) (by intro y _; nlinarith [sq_nonneg (y-p/2)])
  exact ⟨h.1,h.2.trans (by ring)⟩
abbrev SquareDual := @problem_c_1_1_c_square

-- (C.2), with the two products and the two summands in commuted order.
abbrev problem_c_1_1_d := @Chapter05.exercise_5_4_8_c
abbrev GeneralYoungInequality := @problem_c_1_1_d

end
end Zoerich.MathematicalAnalysis1.AppendixC
