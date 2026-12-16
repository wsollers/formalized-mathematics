import Rudin.PrinciplesOfMathematicalAnalysis.Chapter10.Exact
import Rudin.PrinciplesOfMathematicalAnalysis.Chapter10.SphereSurface
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt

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
local notation "E" => ({0}ᶜ : Set (R 3))

def helper_radius (x : R 3) := x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2
noncomputable abbrev RadiusSquared := @helper_radius

theorem helper_radius_pos {x : R 3} (hx : x ∈ E) : 0 < helper_radius x := by
  unfold helper_radius
  by_contra! h
  apply hx
  funext i
  fin_cases i <;> simp <;> nlinarith [sq_nonneg (x 0),sq_nonneg (x 1),sq_nonneg (x 2)]
noncomputable abbrev PuncturedRadiusPositive := @helper_radius_pos

def helper_flux (j : Fin 3) (x : R 3) :=
  x j / (helper_radius x * √(helper_radius x))
noncomputable abbrev RadialFluxCoefficient := @helper_flux

theorem helper_flux_c1 (j : Fin 3) : ContDiffOn ℝ 1 (helper_flux j) E := by
  have c : ContDiff ℝ 1 helper_radius := by unfold helper_radius; fun_prop
  apply ContDiffOn.div (by fun_prop) (c.contDiffOn.mul (c.contDiffOn.sqrt
    (fun x hx => (helper_radius_pos hx).ne')))
  exact fun _ hx => (mul_pos (helper_radius_pos hx) (Real.sqrt_pos.mpr (helper_radius_pos hx))).ne'
noncomputable abbrev SmoothFlux := @helper_flux_c1

theorem helper_flux_partial {x : R 3} (hx : x ∈ E) (j : Fin 3) :
    fderiv ℝ (helper_flux j) x (vec j) =
      (helper_radius x - 3 * x j ^ 2) / (helper_radius x ^ 2 * √(helper_radius x)) := by
  have h := helper_radius_pos hx
  have p := Real.sqrt_pos.mpr h
  have c := ((helper_flux_c1 j).contDiffAt (isClosed_singleton.isOpen_compl.mem_nhds hx)).differentiableAt one_ne_zero
  apply (c.hasFDerivAt.hasLineDerivAt (vec j)).unique
  let y : ℝ → R 3 := fun t => x + t • (vec j)
  have g (l : Fin 3) : HasDerivAt (fun t => y t l) ((vec j : R 3) l) 0 := by
    simpa [y] using ((hasDerivAt_id' (0:ℝ)).mul_const ((vec j : R 3) l)).const_add (x l)
  have u : y 0 = x := by simp [y]
  have r : HasDerivAt (fun t => helper_radius (y t)) (2*x j) 0 := by
    have z := (((g 0).pow 2).add ((g 1).pow 2)).add ((g 2).pow 2)
    fin_cases j <;> simpa [helper_radius,u,Pi.single_apply] using! z
  have z := (g j).div (r.mul (r.sqrt (by rw [u]; exact h.ne'))) (by simp only [Pi.mul_apply,u]; exact (mul_pos h p).ne')
  simp only [Pi.mul_apply,u,Pi.single_eq_same] at z
  unfold HasLineDerivAt
  convert! z using 1
  field_simp
  ring_nf
  simp only [Real.sq_sqrt h.le]
  ring
noncomputable abbrev RadialFluxDerivative := @helper_flux_partial

local notation "rad" => helper_flux

def example_10_37 (I : Fin 2 → Fin 3) :=
  if I = ![1,2] then rad 0 else if I = ![2,0] then rad 1 else if I = ![0,1] then rad 2 else 0
noncomputable abbrev SolidAngleForm := @example_10_37

local notation "ζ" => example_10_37

theorem helper_cycle_sum {M : Type} [AddCommMonoid M] (g : (Fin 2 → Fin 3) → ((R 3) → ℝ) → M)
    (h : ∀ I, g I 0 = 0) :
    (∑ I, g I (ζ I)) = g ![1,2] (rad 0) + g ![2,0] (rad 1) + g ![0,1] (rad 2) := by
  have e (I : Fin 2 → Fin 3) : g I (ζ I) =
      (if I = ![1,2] then g I (rad 0) else 0) +
      (if I = ![2,0] then g I (rad 1) else 0) +
      (if I = ![0,1] then g I (rad 2) else 0) := by
    unfold example_10_37
    split_ifs <;> first | subst I; simp_all | simp_all
  simp [e,Finset.sum_add_distrib]
noncomputable abbrev SolidAngleTerms := @helper_cycle_sum

theorem example_10_37_closed : definition_10_34_closed E ζ := by
  have c (I) : ContDiffOn ℝ 1 (ζ I) E := by
    unfold example_10_37
    split_ifs <;> first | apply helper_flux_c1 | exact contDiffOn_const
  refine ⟨isClosed_singleton.isOpen_compl,c,definition_10_13_zero.mpr ?_⟩
  intro D Φ _ m u
  apply setIntegral_eq_zero_of_forall_eq_zero
  intro y hy
  have p := (u y hy).differentiableAt one_ne_zero
  let g (I : Fin 2 → Fin 3) (f : (R 3) → ℝ) :=
    ∑ i : Fin 3, fderiv ℝ f (Φ y) (vec i) * J (Fin.cons i I) Φ y
  have eq : (∑ I, d ζ I (Φ y) * J I Φ y) = ∑ I, g I (ζ I) := by
    rw [← Equiv.sum_comp (Fin.consEquiv (n := 2) (fun _ => Fin 3)), Fintype.sum_prod_type,Finset.sum_comm]
    simp [g,Fin.consEquiv,definition_10_18,Function.comp_def]
  rw [eq,helper_cycle_sum g (by simp [g])]
  have t (a b l : Fin 3) (h : a ≠ b) (q : a ≠ l) (v : b ≠ l) :
      g ![b,l] (rad a) = fderiv ℝ (rad a) (Φ y) (vec a) * J ![a,b,l] Φ y := by
    unfold g
    rw [Finset.sum_eq_single a]
    · rfl
    · intro j _ e
      have r : ¬Injective (Fin.cons j ![b,l] : Fin 3 → Fin 3) := by
        intro inj
        obtain ⟨i,f⟩ := Finite.injective_iff_surjective.mp inj a
        fin_cases i
        · exact e f
        · exact h.symm f
        exact q.symm f
      rw [definition_10_13_repeated _ r p,mul_zero]
    simp
  have cyc (a b l : Fin 3) : J ![a,b,l] Φ y = J ![b,l,a] Φ y := by
    rw [definition_10_11_matrix _ p,definition_10_11_matrix _ p,Matrix.det_fin_three,Matrix.det_fin_three]
    simp
    ring
  rw [t 0 1 2 (by decide) (by decide) (by decide),t 1 2 0 (by decide) (by decide) (by decide),
    t 2 0 1 (by decide) (by decide) (by decide),cyc 1 2 0,cyc 2 0 1,
    ← add_mul,← add_mul]
  simp only [helper_flux_partial (m hy),← add_div]
  unfold helper_radius
  ring
noncomputable abbrev SolidAngleClosed := @example_10_37_closed

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter10
