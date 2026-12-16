import Rudin.PrinciplesOfMathematicalAnalysis.Chapter10.BoxIntegral

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter10
open Filter Topology Set
noncomputable section

open MeasureTheory Function
local notation "R" n:max => Fin n → ℝ
local notation "v" i:max => (Pi.single i (1:ℝ))
local notation "I" => Icc (0:ℝ) 1
variable {E : Set (R 3)} {p : Fin 3} {b : ℝ} {f : (R 3) → ℝ}

local notation "B" => helper_reset
local notation "J" => helper_box_integral

local notation "D" => definition_10_42_div
local notation "K" => definition_10_42_curl
local notation "F" => definition_10_42_flux
local notation "L" => definition_10_42_line
variable {G : (R 3) → R 3} {c : ℝ}

def exercise_10_27_field (G : (R 3) → R 3) (b c : ℝ) (x : R 3) : R 3 :=
  ![J 2 c (fun y => G y 1) x - J 1 b (fun y => G y 2) (B 2 c x),
    -J 2 c (fun y => G y 0) x,0]
noncomputable abbrev TwoCoordinatePrimitive := @exercise_10_27_field
local notation "A" => exercise_10_27_field

theorem helper_div_slice (o : IsOpen E) (w : Convex ℝ E) (m : MapsTo (B 2 c) E E)
    (a : ContDiffOn ℝ 1 G E) (h : EqOn (D G) 0 E) {x} (hx : x ∈ E) :
    J 2 c (fun z => fderiv ℝ (fun y => G y 0) z (v 0)) x +
    J 2 c (fun z => fderiv ℝ (fun y => G y 1) z (v 1)) x =
    -(G x 2 - G (B 2 c x) 2) := by
  have u := helper_slice_maps w m hx
  let R' := fun (i : Fin 3) (s : ℝ) => fderiv ℝ (fun y => G y i) (B 2 s x) (v i)
  have l (i : Fin 3) : IntervalIntegrable (R' i) volume c (x 2) :=
    ((((contDiffOn_pi.mp a i).continuousOn_fderiv_of_isOpen o le_rfl).clm_apply
      (continuousOn_const (c := (v i : R 3)))).comp (helper_slice_cont 2 x).continuousOn u).intervalIntegrable
  rw [← helper_box_ftc o (contDiffOn_pi.mp a 2) u]
  unfold helper_box_integral
  rw [← intervalIntegral.integral_add (l 0) (l 1),← intervalIntegral.integral_neg]
  apply intervalIntegral.integral_congr
  intro t ht
  have e := h (u ht)
  simp only [definition_10_42_div,Fin.sum_univ_three,Pi.zero_apply] at e
  dsimp [R']
  linarith
noncomputable abbrev IntegratedDivergence := @helper_div_slice

theorem exercise_10_27 (o : IsOpen E) (w : Convex ℝ E)
    (l : MapsTo (B 1 b) E E) (m : MapsTo (B 2 c) E E)
    (a : ContDiffOn ℝ 1 G E) (h : definition_10_13 E (definition_10_18 (F G)) 0) :
    ContDiffOn ℝ 1 (A G b c) E ∧
    definition_10_13 E (F G) (definition_10_18 (L (A G b c))) := by
  let g := fun i : Fin 3 => fun y => G y i
  have d := fun i => helper_box_horizontal o w m (contDiffOn_pi.mp a i)
  have t := (helper_box_horizontal o w l (contDiffOn_pi.mp a 2)).1
  have r := helper_box_reset 2 c
  have q : ContDiffOn ℝ 1 (J 1 b (g 2) ∘ B 2 c) E := t.comp r.1.contDiffOn m
  have s : ContDiffOn ℝ 1 (A G b c) E := by
    apply contDiffOn_pi.mpr
    intro i
    fin_cases i
    · exact (d 1).1.sub q
    · exact (d 0).1.neg
    exact contDiffOn_const
  refine ⟨s,(theorem_10_43_field_curl o a.continuousOn s).mp ?_⟩
  intro x hx
  have j := helper_div_slice o w m a ((theorem_10_43_div_form o a).mpr h) hx
  have u := ((t.contDiffAt (o.mem_nhds (m hx))).differentiableAt one_ne_zero).hasFDerivAt.comp
    x (r.1.differentiable one_ne_zero x).hasFDerivAt
  have y := (((d 1).1.contDiffAt (o.mem_nhds hx)).differentiableAt one_ne_zero).hasFDerivAt.sub u
  have z := (((d 0).1.contDiffAt (o.mem_nhds hx)).differentiableAt one_ne_zero).hasFDerivAt.neg
  have e : (fun x => A G b c x 0) = J 2 c (g 1) - J 1 b (g 2) ∘ B 2 c := rfl
  have i : (fun x => A G b c x 1) = -J 2 c (g 0) := rfl
  have yy : fderiv ℝ (fun x => A G b c x 0) x = _ := y.fderiv
  have zz : fderiv ℝ (fun x => A G b c x 1) x = _ := z.fderiv
  have k : (fun x => A G b c x 2) = fun _ => 0 := rfl
  funext idx
  unfold definition_10_42_curl
  dsimp only
  rw [yy,zz,k]
  fin_cases idx <;> simp [r.2, helper_box_upper o w m (contDiffOn_pi.mp a 0) hx,
    helper_box_upper o w m (contDiffOn_pi.mp a 1) hx,
    helper_box_upper o w l (contDiffOn_pi.mp a 2) (m hx),
    (d 0).2 x hx 0 (by decide), (d 1).2 x hx 1 (by decide)] <;> linarith
noncomputable abbrev BoxFluxPrimitive := @exercise_10_27

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter10
