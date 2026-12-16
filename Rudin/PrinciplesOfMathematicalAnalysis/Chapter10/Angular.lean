import Rudin.PrinciplesOfMathematicalAnalysis.Chapter10.Exact
import Mathlib.Analysis.Calculus.LineDeriv.Basic

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter10
open Filter Topology Set
noncomputable section

open MeasureTheory Function
local notation "R" n:max => Fin n → ℝ
variable {k n : ℕ}
local notation "vec" i:max => (Pi.single i (1 : ℝ))
local notation "Q" => example_10_4_simplex

local notation "S" => definition_10_26_simplex
local notation "J" => definition_10_11_jacobian
local notation "F" => definition_10_11_integral
variable {p : Fin (k+1) → R n}

variable {A : (Fin k → Fin n) → (R n) → ℝ}
local notation "V" => helper_vertices

local notation "face" => definition_10_30_face
local notation "d" => definition_10_18
local notation "Jm" => definition_10_14_sign
variable {f : (R (k+1)) → ℝ}

open Real

def example_10_36 (I : Fin 1 → Fin 2) (x : R 2) :=
  (if I 0 = 0 then -x 1 else x 0) / (x 0 ^ 2 + x 1 ^ 2)
noncomputable abbrev AngularForm := @example_10_36

local notation "η" => example_10_36
local notation "E" => ({0}ᶜ : Set (R 2))

theorem helper_radius_ne {x : R 2} (hx : x ∈ E) : x 0 ^ 2 + x 1 ^ 2 ≠ 0 := by
  intro e
  apply hx
  funext i
  fin_cases i <;> simp <;> nlinarith [sq_nonneg (x 0),sq_nonneg (x 1)]
noncomputable abbrev PlaneRadiusNonzero := @helper_radius_ne

theorem example_10_36_closed : definition_10_34_closed E η := by
  have c (I) : ContDiffOn ℝ 1 (η I) E := by
    unfold example_10_36
    apply ContDiffOn.div
    · split <;> fun_prop
    · fun_prop
    exact fun x hx => helper_radius_ne hx
  have o : IsOpen E := isClosed_singleton.isOpen_compl
  apply (remarks_10_35_a o c).mpr
  intro x hx i j
  have a (u v : Fin 2) : fderiv ℝ (η (fun _ => u)) x (vec v : R 2) =
      ((if u = 0 then -(vec v : R 2) 1 else (vec v : R 2) 0) * (x 0 ^ 2 + x 1 ^ 2) -
        (if u = 0 then -x 1 else x 0) * (2*x 0*(vec v : R 2) 0 + 2*x 1*(vec v : R 2) 1)) /
      (x 0 ^ 2 + x 1 ^ 2)^2 := by
    apply (((c (fun _ => u)).contDiffAt (o.mem_nhds hx)).differentiableAt one_ne_zero).hasFDerivAt.hasLineDerivAt
      (vec v : R 2) |>.unique
    have g (l : Fin 2) : HasDerivAt (fun t : ℝ => (x + t • (vec v : R 2)) l) ((vec v : R 2) l) 0 := by
      simpa using ((hasDerivAt_id' (0:ℝ)).mul_const ((vec v : R 2) l)).const_add (x l)
    have p : HasDerivAt (fun t : ℝ => if u = 0 then -(x + t • (vec v : R 2)) 1 else (x + t • (vec v : R 2)) 0)
        (if u = 0 then -(vec v : R 2) 1 else (vec v : R 2) 0) 0 := by
      split
      · exact (g 1).neg
      exact g 0
    simpa [HasLineDerivAt,example_10_36] using!
      p.div (((g 0).pow 2).add ((g 1).pow 2)) (by simpa using helper_radius_ne hx)
  rw [a,a]
  fin_cases i <;> fin_cases j <;> norm_num [Pi.single_apply] <;> ring
noncomputable abbrev AngularFormClosed := @example_10_36_closed

def example_10_36_circle (r t : ℝ) : R 2 := ![r*cos t,r*sin t]
noncomputable abbrev RadiusCircle := @example_10_36_circle
local notation "γ" => example_10_36_circle

theorem example_10_36_loop {r : ℝ} (hr : 0 < r) :
    ContDiff ℝ 2 (γ r) ∧ (∀ t, γ r t ∈ E) ∧ γ r 0 = γ r (2*π) := by
  refine ⟨contDiff_pi.mpr ?_,?_,by simp [example_10_36_circle]⟩
  · intro i; fin_cases i <;> simp [example_10_36_circle] <;> fun_prop
  intro t h
  have u : γ r t = 0 := h
  have a := congrFun u 0
  have b := congrFun u 1
  simp [example_10_36_circle,hr.ne'] at a b
  simpa [a,b] using sin_sq_add_cos_sq t
noncomputable abbrev CircleIsClosed := @example_10_36_loop

local notation "G" r:max => (fun u : R 1 => γ r (u 0))
local notation "D" => ((fun u : R 1 => u 0) ⁻¹' Icc (0:ℝ) (2*π))

theorem example_10_36_integral {r : ℝ} (hr : 0 < r) : F η D (G r) = 2*π := by
  have s := (example_10_36_loop hr).1
  rw [definition_10_11_line _ (by positivity) (fun t _ i =>
    (contDiff_pi.mp s i).differentiable (by simp) t)]
  trans ∫ _ : ℝ in (0:ℝ)..2*π, (1:ℝ)
  · apply intervalIntegral.integral_congr
    intro t _
    have a := ((hasDerivAt_cos t).const_mul r).deriv
    have b := ((hasDerivAt_sin t).const_mul r).deriv
    have u : (r*cos t)^2 + (r*sin t)^2 = r^2 := by nlinarith [congrArg (r^2 * ·) (sin_sq_add_cos_sq t)]
    simp [Fin.sum_univ_two,example_10_36,example_10_36_circle,u,a,b]
    field_simp
    nlinarith [sin_sq_add_cos_sq t]
  simp
noncomputable abbrev CircleAngularIntegral := @example_10_36_integral

theorem example_10_36_nonexact : ¬definition_10_34 E η := by
  intro e
  obtain ⟨o,c,_⟩ := example_10_36_closed
  obtain ⟨u,v,p⟩ := example_10_36_loop zero_lt_one
  have h := remarks_10_35_loop (a := 0) (b := 2*π) (by positivity)
    (fun I => (c I).continuousOn) e (fun t _ => v t)
    (fun _ _ => u.contDiffAt.of_le (by decide)) p
  rw [example_10_36_integral zero_lt_one] at h
  exact (by positivity : 0 < 2*π).ne' h
noncomputable abbrev AngularFormNonexact := @example_10_36_nonexact

theorem example_10_36_nonboundary {r : ℝ} (hr : 0 < r)
    {C : List (ℤˣ × ((R 2) → R 2))} (h : definition_10_30_chain E C) :
    ¬∀ A : (Fin 1 → Fin 2) → (R 2) → ℝ, (∀ I, ContinuousOn (A I) E) →
      F A D (G r) = definition_10_30_integral (definition_10_30_total C) A := by
  intro b
  have e := b η fun I => (example_10_36_closed.2.1 I).continuousOn
  rw [example_10_36_integral hr,remarks_10_35_c h example_10_36_closed] at e
  exact (by positivity : 0 < 2*π).ne' e
noncomputable abbrev CircleDoesNotBound := @example_10_36_nonboundary

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter10
