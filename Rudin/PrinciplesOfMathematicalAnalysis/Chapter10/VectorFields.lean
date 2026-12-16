import Rudin.PrinciplesOfMathematicalAnalysis.Chapter10.ExactTransport

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter10
open Filter Topology Set
noncomputable section

open Function MeasureTheory
local notation "R" n:max => Fin n → ℝ
local notation "vec" i:max => (Pi.single i (1 : ℝ))
local notation "d" => definition_10_18
local notation "eqf" => definition_10_13
local notation "valf" => helper_value
variable {E : Set (R 3)} {F G : (R 3) → R 3} {u : (R 3) → ℝ}

def definition_10_42 (E : Set (R 3)) (F : (R 3) → R 3) := IsOpen E ∧ ContinuousOn F E
noncomputable abbrev VectorField := @definition_10_42

def definition_10_42_line (F : (R 3) → R 3) (I : Fin 1 → Fin 3) (x : R 3) := F x (I 0)
noncomputable abbrev CirculationForm := @definition_10_42_line
local notation "lf" => definition_10_42_line

def definition_10_42_flux (F : (R 3) → R 3) (I : Fin 2 → Fin 3) (x : R 3) :=
  if I = ![1,2] then F x 0 else if I = ![2,0] then F x 1 else if I = ![0,1] then F x 2 else 0
noncomputable abbrev FluxForm := @definition_10_42_flux
local notation "ff" => definition_10_42_flux

def definition_10_42_grad (u : (R 3) → ℝ) (x : R 3) (i : Fin 3) :=
  fderiv ℝ u x (vec i)
noncomputable abbrev FieldGradient := @definition_10_42_grad

def definition_10_42_curl (F : (R 3) → R 3) (x : R 3) : R 3 :=
  let a := fun i j : Fin 3 => fderiv ℝ (fun y => F y i) x (vec j)
  ![a 2 1 - a 1 2,a 0 2 - a 2 0,a 1 0 - a 0 1]
noncomputable abbrev FieldCurl := @definition_10_42_curl

def definition_10_42_div (F : (R 3) → R 3) (x : R 3) :=
  ∑ i, fderiv ℝ (fun y => F y i) x (vec i)
noncomputable abbrev FieldDivergence := @definition_10_42_div

local notation "grad" => definition_10_42_grad
local notation "curl" => definition_10_42_curl
local notation "divg" => definition_10_42_div
variable {B : (Fin 2 → Fin 3) → (R 3) → ℝ}

theorem definition_10_42_line_rep {A : (Fin 1 → Fin 3) → (R 3) → ℝ}
    (o : IsOpen E) (h : ∀ I, ContinuousOn (A I) E) :
    ∃ F, definition_10_42 E F ∧ A = lf F := by
  refine ⟨fun x i => A (fun _ => i) x,⟨o,continuousOn_pi.mpr fun i => h _⟩,?_⟩
  funext I x
  have e : (fun _ : Fin 1 => I 0) = I := by funext j; rw [Subsingleton.elim j 0]
  simp [definition_10_42_line,e]
noncomputable abbrev OneFormField := @definition_10_42_line_rep

def helper_axial (B : (Fin 2 → Fin 3) → (R 3) → ℝ) (x : R 3) : R 3 :=
  ![B ![1,2] x - B ![2,1] x,B ![2,0] x - B ![0,2] x,B ![0,1] x - B ![1,0] x]
noncomputable abbrev AxialComponents := @helper_axial

theorem helper_axial_eval (x : R 3) (W : Fin 2 → R 3) :
    valf B x W =
      helper_axial B x 0 * helper_minor ![1,2] W +
      helper_axial B x 1 * helper_minor ![2,0] W +
      helper_axial B x 2 * helper_minor ![0,1] W := by
  unfold helper_value
  rw [← Equiv.sum_comp (finTwoArrowEquiv (Fin 3)).symm,Fintype.sum_prod_type]
  change (∑ i : Fin 3, ∑ j : Fin 3, B ![i,j] x * helper_minor ![i,j] W) = _
  simp [Fin.sum_univ_three,helper_axial,helper_minor,Matrix.det_fin_two]
  ring
noncomputable abbrev EvaluateTwoForm := @helper_axial_eval

theorem helper_axial_flux (F : (R 3) → R 3) : helper_axial (ff F) = F := by
  funext x i
  fin_cases i <;> simp +decide [helper_axial,definition_10_42_flux]
noncomputable abbrev RecoverFluxComponents := @helper_axial_flux

theorem helper_flux_rep : eqf E B (ff (helper_axial B)) := by
  apply helper_value_eq
  intro x hx W
  rw [helper_axial_eval,helper_axial_eval (B := ff _),helper_axial_flux]
noncomputable abbrev TwoFormReconstruction := @helper_flux_rep

theorem definition_10_42_flux_rep (o : IsOpen E) (h : ∀ I, ContinuousOn (B I) E) :
    ∃ F, definition_10_42 E F ∧ eqf E B (ff F) := by
  refine ⟨helper_axial B,⟨o,continuousOn_pi.mpr ?_⟩,helper_flux_rep⟩
  intro i
  fin_cases i <;> simp [helper_axial] <;> exact (h _).sub (h _)
noncomputable abbrev TwoFormField := @definition_10_42_flux_rep

theorem definition_10_42_grad_field (o : IsOpen E) (h : ContDiffOn ℝ 1 u E) :
    definition_10_42 E (grad u) :=
  ⟨o,continuousOn_pi.mpr fun i => (h.continuousOn_fderiv_of_isOpen o le_rfl).clm_apply continuousOn_const⟩
noncomputable abbrev GradientVectorField := @definition_10_42_grad_field

theorem helper_field_smooth {l : WithTop ℕ∞} (h : ContDiffOn ℝ l F E) (I) :
    ContDiffOn ℝ l (lf F I) E := contDiffOn_pi.mp h _
noncomputable abbrev CirculationSmooth := @helper_field_smooth

theorem helper_field_flux {l : WithTop ℕ∞} (h : ContDiffOn ℝ l F E) (I) :
    ContDiffOn ℝ l (ff F I) E := by
  unfold definition_10_42_flux
  split_ifs <;> first | exact contDiffOn_pi.mp h _ | exact contDiffOn_const
noncomputable abbrev FluxSmooth := @helper_field_flux

theorem theorem_10_43_curl_form (F : (R 3) → R 3) :
    eqf E (d (lf F)) (ff (curl F)) := by
  have e : helper_axial (d (lf F)) = curl F := by
    funext x
    simp only [helper_axial,helper_partial_pair,definition_10_42_curl]
    rfl
  rw [← e]
  exact helper_flux_rep
noncomputable abbrev CurlAsDifferential := @theorem_10_43_curl_form

theorem helper_eq_values {k n : ℕ} {E : Set (R n)} {A B : (Fin k → Fin n) → (R n) → ℝ}
    (o : IsOpen E) (a : ∀ I, ContinuousOn (A I) E) (b : ∀ I, ContinuousOn (B I) E)
    (e : eqf E A B) {x : R n} (hx : x ∈ E) (W : Fin k → R n) :
    valf A x W = valf B x W := by
  have z : eqf E (A - B) 0 := by
    rw [definition_10_13_zero]
    intro D Φ h u p
    simp only [definition_10_11_integral,Pi.sub_apply,sub_mul,Finset.sum_sub_distrib]
    rw [integral_sub (helper_form_integrable h u p a) (helper_form_integrable h u p b)]
    exact sub_eq_zero.mpr (e _ _ h u p)
  have q := helper_value_zero o (fun I => (a I).sub (b I)) z hx W
  simpa [helper_value,sub_mul,Finset.sum_sub_distrib,sub_eq_zero] using q
noncomputable abbrev EqualFormValues := @helper_eq_values

theorem helper_flux_unique (o : IsOpen E) (a : ContinuousOn F E) (b : ContinuousOn G E)
    (e : eqf E (ff F) (ff G)) : EqOn F G E := by
  have t {H : (R 3) → R 3} (c : ContinuousOn H E) (I) : ContinuousOn (ff H I) E := by
    unfold definition_10_42_flux
    split_ifs <;> first | exact continuousOn_pi.mp c _ | exact continuousOn_const
  intro x hx
  have q (i j : Fin 3) := helper_eq_values o (t a) (t b) e hx ![(vec i : R 3),vec j]
  simp only [helper_axial_eval,helper_axial_flux] at q
  funext i
  fin_cases i
  · simpa [helper_minor,Matrix.det_fin_two,Pi.single_apply] using q 1 2
  · simpa [helper_minor,Matrix.det_fin_two,Pi.single_apply] using q 2 0
  simpa [helper_minor,Matrix.det_fin_two,Pi.single_apply] using q 0 1
noncomputable abbrev FluxUniqueness := @helper_flux_unique

theorem helper_curl_cont (o : IsOpen E) (c : ContDiffOn ℝ 1 F E) : ContinuousOn (curl F) E := by
  have b (i j : Fin 3) : ContinuousOn (fun x => fderiv ℝ (fun y => F y i) x (vec j)) E :=
    ((contDiffOn_pi.mp c i).continuousOn_fderiv_of_isOpen o le_rfl).clm_apply continuousOn_const
  apply continuousOn_pi.mpr
  intro i
  fin_cases i <;> simp [definition_10_42_curl] <;> exact (b _ _).sub (b _ _)
noncomputable abbrev ContinuousCurl := @helper_curl_cont

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter10
