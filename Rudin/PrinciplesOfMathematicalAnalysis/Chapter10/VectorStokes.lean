import Rudin.PrinciplesOfMathematicalAnalysis.Chapter10.VectorIntegral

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


local notation "lf" => definition_10_42_line
local notation "ff" => definition_10_42_flux
local notation "grad" => definition_10_42_grad
local notation "curl" => definition_10_42_curl
local notation "divg" => definition_10_42_div
local notation "M" => helper_minor

open scoped Matrix
local notation "N" => definition_10_46
local notation "len" => helper_length
local notation "J" => definition_10_11_jacobian
local notation "IntF" => definition_10_11_integral
local notation "Q" => example_10_4_simplex
variable {γ : ℝ → R 3} {Φ : (R 2) → R 3} {D : Set (R 2)}


local notation "Cint" => definition_10_30_integral
local notation "bd" => definition_10_30_total
local notation "posbd" => definition_10_31_union

def helper_circulation (F : (R 3) → R 3) (C : List (ℤˣ × ((R 1) → R 3))) :=
  (C.map fun z => ((z.1 : ℤ) : ℝ) * ∫ x in Q 1,
    (F (z.2 x) ⬝ᵥ definition_10_48_unit (fderiv ℝ z.2 x (vec 0))) * len (fderiv ℝ z.2 x (vec 0))).sum
noncomputable abbrev ChainCirculation := @helper_circulation

def helper_flux_integral (F : (R 3) → R 3) (C : List (ℤˣ × ((R 2) → R 3))) :=
  (C.map fun z => ((z.1 : ℤ) : ℝ) * ∫ x in Q 2,
    (F (z.2 x) ⬝ᵥ definition_10_49_normal z.2 x) * len (N z.2 x)).sum
noncomputable abbrev ChainFlux := @helper_flux_integral

theorem theorem_10_50_chain {C : List (ℤˣ × ((R 1) → R 3))}
    (h : definition_10_30_chain E C) (F : (R 3) → R 3) :
    Cint C (lf F) = helper_circulation F C := by
  unfold definition_10_30_integral helper_circulation
  congr 1
  refine List.map_congr_left fun z hz => ?_
  congr 1
  apply setIntegral_congr_fun example_10_4_closed.measurableSet
  intro x hx
  dsimp only
  rw [← helper_direction_dot]
  refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin 3)) _ _ fun I => ?_
  rw [definition_10_11_matrix _ (((h z hz).2.2 x hx).differentiableAt (by simp)),Matrix.det_fin_one]
  rfl
noncomputable abbrev ChainTangentialIntegral := @theorem_10_50_chain

theorem helper_flux_eq {C : List (ℤˣ × ((R 2) → R 3))}
    (h : definition_10_30_chain E C) (F : (R 3) → R 3) :
    Cint C (ff F) = helper_flux_integral F C := by
  unfold definition_10_30_integral helper_flux_integral
  congr 1
  refine List.map_congr_left fun z hz => ?_
  exact congrArg (((z.1 : ℤ) : ℝ) * ·)
    (definition_10_49_integral F example_10_4_closed.measurableSet
      (fun x hx => ((h z hz).2.2 x hx).differentiableAt (by simp)))
noncomputable abbrev NormalChainFormula := @helper_flux_eq

theorem theorem_10_50 {C : List (ℤˣ × ((R 2) → R 3))} (o : IsOpen E)
    (h : definition_10_30_chain E C) (c : ContDiffOn ℝ 1 F E) :
    helper_flux_integral (curl F) C = helper_circulation F (bd C) := by
  rw [← helper_flux_eq h,← theorem_10_50_chain (helper_boundary_chain h),
    ← theorem_10_33 h (helper_field_smooth c),helper_equal_integrals h (theorem_10_43_curl_form F)]
noncomputable abbrev VectorStokes := @theorem_10_50

theorem helper_positive_boundary {k : ℕ} {V : Set (R (k+1))}
    {t : List ((R (k+1)) → R (k+1))} (h : helper_decomposition V t) :
    definition_10_30_chain V (posbd t) := by
  intro z hz
  obtain ⟨T,u,m⟩ := List.mem_flatMap.mp hz
  have e := definition_10_30_compat T (helper_vertices (k+1))
  rw [definition_10_26_identity,comp_id] at e
  exact definition_10_30_regular (h.1 T u).1 z (by rw [e]; exact m)
noncomputable abbrev PositiveBoundaryRegularity := @helper_positive_boundary

theorem theorem_10_51_density (F : (R 3) → R 3) (x : R 3) :
    (∑ I, d (ff F) I x * J I id x) = divg F x := by
  simp only [definition_10_11_matrix _ differentiableAt_id,fderiv_id,ContinuousLinearMap.id_apply]
  have b := helper_divergence_eval F x (fun i => vec i)
  rw [show M id (fun i : Fin 3 => (vec i : R 3)) = 1 by
    simp [helper_minor,Matrix.det_fin_three,Pi.single_apply],mul_one] at b
  exact b
noncomputable abbrev DivergenceVolumeDensity := @theorem_10_51_density

theorem theorem_10_51 (o : IsOpen E) (c : ContDiffOn ℝ 1 F E)
    {t : List ((R 3) → R 3)} (h : helper_decomposition E t) :
    (∫ x in helper_region t, divg F x) = helper_flux_integral F (posbd t) := by
  rw [← helper_flux_eq (helper_positive_boundary h)]
  symm
  refine helper_region_stokes h o (helper_field_flux c) ?_ (fun x _ => theorem_10_51_density F x)
  unfold definition_10_42_div
  apply continuousOn_finsetSum
  exact fun i _ => ((contDiffOn_pi.mp c i).continuousOn_fderiv_of_isOpen o le_rfl).clm_apply
    continuousOn_const
noncomputable abbrev DivergenceTheorem := @theorem_10_51

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter10
