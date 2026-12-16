import Rudin.PrinciplesOfMathematicalAnalysis.Chapter10.Divergence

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

theorem theorem_10_43_field_curl (o : IsOpen E) (f : ContinuousOn F E)
    (c : ContDiffOn ℝ 1 G E) :
    EqOn F (curl G) E ↔ eqf E (ff F) (d (lf G)) := by
  constructor
  · intro e D Φ h m p
    rw [theorem_10_43_curl_form G D Φ h m p]
    apply setIntegral_congr_fun (definition_10_10_compact h).measurableSet
    intro x hx
    simp only [definition_10_42_flux,e (m hx)]
  intro e
  apply helper_flux_unique o f (helper_curl_cont o c)
  intro D Φ h m p
  exact (e _ _ h m p).trans (theorem_10_43_curl_form G _ _ h m p)
noncomputable abbrev FieldCurlCriterion := @theorem_10_43_field_curl

theorem theorem_10_43_closed (o : IsOpen E) (c : ContDiffOn ℝ 1 G E) :
    EqOn (curl G) 0 E ↔ eqf E (d (lf G)) 0 := by
  have b := theorem_10_43_field_curl (F := 0) o continuousOn_const c
  rw [show ff 0 = 0 by funext I x; simp [definition_10_42_flux]] at b
  exact ⟨fun h D Φ w m p => (b.mp h.symm _ _ w m p).symm,
    fun h => (b.mpr (fun D Φ w m p => (h _ _ w m p).symm)).symm⟩
noncomputable abbrev CurlCriterion := @theorem_10_43_closed

theorem theorem_10_43_gradient (o : IsOpen E) (f : ContinuousOn F E) (h : ContDiffOn ℝ 1 u E) :
    EqOn F (grad u) E ↔ eqf E (lf F) (definition_10_18_df u) := by
  constructor
  · intro e D Φ q m p
    apply setIntegral_congr_fun (definition_10_10_compact q).measurableSet
    intro x hx
    simp only [definition_10_42_line,e (m hx),definition_10_42_grad,definition_10_18_df]
  intro e x hx
  funext i
  have b (I) : ContinuousOn (definition_10_18_df u I) E :=
    (h.continuousOn_fderiv_of_isOpen o le_rfl).clm_apply continuousOn_const
  exact helper_one_coeff o (fun I => continuousOn_pi.mp f _) b e (fun _ => i) hx
noncomputable abbrev FieldGradientCriterion := @theorem_10_43_gradient

theorem helper_gradient_smooth (o : IsOpen E) (h : ContDiffOn ℝ 2 u E) :
    ContDiffOn ℝ 1 (grad u) E := by
  intro x hx
  exact (contDiffAt_pi.mpr fun i =>
    ((h.contDiffAt (o.mem_nhds hx)).fderiv_right (m := 1) le_rfl).clm_apply
      contDiffAt_const).contDiffWithinAt
noncomputable abbrev SmoothGradient := @helper_gradient_smooth

theorem theorem_10_43_a (o : IsOpen E) (h : ContDiffOn ℝ 2 u E) :
    EqOn (curl (grad u)) 0 E := by
  rw [theorem_10_43_closed o (helper_gradient_smooth o h)]
  exact theorem_10_20_b (A := fun _ : Fin 0 → Fin 3 => u) o (fun _ => h)
noncomputable abbrev CurlGradientZero := @theorem_10_43_a

theorem helper_curl_smooth (o : IsOpen E) (h : ContDiffOn ℝ 2 G E) :
    ContDiffOn ℝ 1 (curl G) E := by
  have b (i j : Fin 3) : ContDiffOn ℝ 1 (fun x => fderiv ℝ (fun y => G y i) x (vec j)) E :=
    fun x hx => (((contDiffAt_pi.mp (h.contDiffAt (o.mem_nhds hx)) i).fderiv_right
      (m := 1) le_rfl).clm_apply contDiffAt_const).contDiffWithinAt
  apply contDiffOn_pi.mpr
  intro i
  fin_cases i <;> simp [definition_10_42_curl] <;> exact (b _ _).sub (b _ _)
noncomputable abbrev SmoothCurl := @helper_curl_smooth

theorem theorem_10_43_b (o : IsOpen E) (h : ContDiffOn ℝ 2 G E) :
    EqOn (divg (curl G)) 0 E := by
  have b := helper_curl_smooth o h
  rw [theorem_10_43_div_form o b]
  have e : definition_10_34 E (ff (curl G)) :=
    ⟨o,lf G,helper_field_smooth (h.of_le (by decide)),
     (theorem_10_43_field_curl o b.continuousOn (h.of_le (by decide))).mp (fun _ _ => rfl)⟩
  exact (definition_10_34_implication e (helper_field_flux b)).2.2
noncomputable abbrev DivergenceCurlZero := @theorem_10_43_b

variable {V : Set (R 3)} {T S : (R 3) → R 3}

theorem helper_potential_regular (o : IsOpen E) (c : ContDiffOn ℝ 1 F E)
    (h : ContDiffOn ℝ 1 u E) (e : EqOn F (grad u) E) : ContDiffOn ℝ 2 u E := by
  let L (i : Fin 3) : (R 3) →L[ℝ] ℝ := ContinuousLinearMap.proj i
  have a : ContDiffOn ℝ 1 (fun x => ∑ i, F x i • L i) E := by
    intro x hx
    apply ContDiffAt.contDiffWithinAt
    apply ContDiffAt.sum
    exact fun i _ => (contDiffAt_pi.mp (c.contDiffAt (o.mem_nhds hx)) i).smul contDiffAt_const
  refine (contDiffOn_succ_iff_fderiv_of_isOpen (n := 1) o).mpr
    ⟨h.differentiableOn one_ne_zero,by simp,a.congr ?_⟩
  intro x hx
  rw [e hx]
  ext w
  have b : ∑ i, w i • (vec i : R 3) = w := by
    funext j
    simp [Finset.sum_apply,Pi.single_apply]
  conv_lhs => rw [← b]
  simp [L,definition_10_42_grad,map_sum,mul_comm]
noncomputable abbrev PotentialGainsDerivative := @helper_potential_regular

theorem theorem_10_43_a_converse (o : IsOpen E) (v : IsOpen V) (w : Convex ℝ V)
    (t : MapsTo T V E) (s : MapsTo S E V)
    (a : ContDiffOn ℝ 2 T V) (b : ContDiffOn ℝ 2 S E) (r : RightInvOn S T E)
    (c : ContDiffOn ℝ 1 F E) (z : EqOn (curl F) 0 E) :
    ∃ u, ContDiffOn ℝ 2 u E ∧ EqOn F (grad u) E := by
  have h : definition_10_34_closed E (lf F) :=
    ⟨o,helper_field_smooth c,(theorem_10_43_closed o c).mp z⟩
  have e := theorem_10_40_convex v w t s a b r h
  obtain ⟨u,j,q⟩ := (remarks_10_35_primitive o (fun I => (h.2.1 I).continuousOn)).mp e
  have l : EqOn F (grad u) E := fun x hx => funext fun i => (q x hx i).symm
  exact ⟨u,helper_potential_regular o c j l,l⟩
noncomputable abbrev CurlFreePotential := @theorem_10_43_a_converse

theorem theorem_10_43_b_c1 (o : IsOpen E) (v : IsOpen V) (w : Convex ℝ V)
    (t : MapsTo T V E) (s : MapsTo S E V)
    (a : ContDiffOn ℝ 2 T V) (b : ContDiffOn ℝ 2 S E) (r : RightInvOn S T E)
    (c : ContDiffOn ℝ 1 F E) (z : EqOn (divg F) 0 E) :
    ∃ G, ContDiffOn ℝ 1 G E ∧ EqOn F (curl G) E := by
  have h : definition_10_34_closed E (ff F) :=
    ⟨o,helper_field_flux c,(theorem_10_43_div_form o c).mp z⟩
  obtain ⟨_,A,j,q⟩ := theorem_10_40_convex v w t s a b r h
  obtain ⟨G,_,rfl⟩ := definition_10_42_line_rep o (fun I => (j I).continuousOn)
  have l : ContDiffOn ℝ 1 G E := contDiffOn_pi.mpr fun i => j (fun _ => i)
  exact ⟨G,l,(theorem_10_43_field_curl o c.continuousOn l).mpr q⟩
noncomputable abbrev DivergenceFreeC1Potential := @theorem_10_43_b_c1

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter10
