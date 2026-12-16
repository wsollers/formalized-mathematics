import Rudin.PrinciplesOfMathematicalAnalysis.Chapter10.SphereFlux
import Mathlib.MeasureTheory.Integral.DivergenceTheorem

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
local notation "ζ" => example_10_37
local notation "Z" => example_10_32
local notation "D" => Icc (0 : R 2) ![π,2*π]


local notation "pb" => definition_10_21
local notation "b₀" => (![π,2*π] : R 2)
variable {A₁ : (Fin 1 → Fin 3) → (R 3) → ℝ}

theorem helper_period_integral (r : Fin 2) (g : (R 2) → ℝ) (c : ContDiff ℝ 1 g)
    (e : ∀ x : R 1, g (r.insertNth (b₀ r) x) = g (r.insertNth 0 x)) :
    (∫ x in D, fderiv ℝ g x (vec r)) = 0 := by
  let f : Fin 2 → (R 2) → ℝ := fun i => if i = r then g else 0
  have h (i) : ContDiff ℝ 1 (f i) := by
    unfold f; split
    · exact c
    exact contDiff_const
  have p : (0 : R 2) ≤ b₀ := by
    intro i; fin_cases i <;> simp <;> positivity
  have s : Continuous (fun x => ∑ i, fderiv ℝ (f i) x (vec i)) :=
    continuous_finsetSum _ fun i _ =>
      ((h i).continuous_fderiv one_ne_zero).clm_apply continuous_const
  have a := integral_divergence_of_hasFDerivAt_off_countable' (n := 1) 0 b₀ p f
    (fun i => fderiv ℝ (f i)) ∅ countable_empty (fun i => (h i).continuous.continuousOn)
    (fun x _ i => ((h i).differentiable one_ne_zero x).hasFDerivAt)
    (s.continuousOn.integrableOn_compact isCompact_Icc)
  have u (x : R 2) : (∑ i, fderiv ℝ (f i) x (vec i)) = fderiv ℝ g x (vec r) := by
    rw [Finset.sum_eq_single r]
    · simp [f]
    · intro j _ ne; simp [f,ne]
    simp
  simp_rw [u] at a
  rw [a]
  apply Finset.sum_eq_zero
  intro i _
  by_cases q : i = r
  · subst i; simp [f,e]
  simp [f,q]
noncomputable abbrev OppositeFacesCancel := @helper_period_integral

theorem helper_sphere_maps : MapsTo Z univ E := by
  intro x _ h
  have q : Z x = 0 := h
  have a := helper_sphere_radius x
  simp [q,helper_radius] at a
noncomputable abbrev SphereAvoidsOrigin := @helper_sphere_maps

theorem helper_sphere_pullback (i : Fin 2) (x : R 2) :
    pb Z A₁ (fun _ => i) x =
      ∑ j : Fin 3, A₁ (fun _ => j) (Z x) * fderiv ℝ Z x (vec i) j := by
  unfold definition_10_21
  refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin 3)) _ _ fun I => ?_
  have e : (fun _ : Fin 1 => I 0) = I := by funext j; rw [Subsingleton.elim j 0]
  let q : (R 3) →L[ℝ] ℝ := ContinuousLinearMap.proj (I 0)
  have a : fderiv ℝ (fun y => Z y (I 0)) x = q.comp (fderiv ℝ Z x) :=
    (q.hasFDerivAt.comp x (helper_sphere_smooth.differentiable (by simp) x).hasFDerivAt).fderiv
  simp only [Fin.prod_univ_one,definition_10_18_df,a]
  change _ = A₁ (fun _ => I 0) _ * _
  rw [e]
  rfl
noncomputable abbrev SpherePullbackTangent := @helper_sphere_pullback

theorem helper_sphere_exact_zero (a : ∀ I, ContDiffOn ℝ 1 (A₁ I) E) : F (d A₁) D Z = 0 := by
  have o : IsOpen E := isClosed_singleton.isOpen_compl
  have z := helper_sphere_maps
  have p : (0 : R 2) ≤ b₀ := by intro i; fin_cases i <;> simp <;> positivity
  have t := theorem_10_22_c isOpen_univ o z helper_sphere_smooth.contDiffOn a
    D id (.inl ⟨_,_,p,rfl⟩) (mapsTo_univ _ _) (fun _ _ => contDiffAt_id)
  have u : F (d A₁) D Z = F (pb Z (d A₁)) D id :=
    theorem_10_25 (fun _ _ => differentiableAt_id)
      (fun x _ => helper_sphere_smooth.differentiable (by simp) x) measurableSet_Icc _
  rw [u,← t]
  let B := pb Z A₁
  have c (I) : ContDiff ℝ 1 (B I) := by
    apply contDiff_iff_contDiffAt.mpr
    intro x
    have h := helper_sphere_smooth.contDiffAt (x := x)
    unfold B definition_10_21 definition_10_18_df
    apply ContDiffAt.sum
    intro L _
    apply ContDiffAt.mul (((a L).contDiffAt (o.mem_nhds (z (mem_univ x)))).comp x (h.of_le (by decide)))
    apply contDiffAt_prod
    intro i _
    exact ((contDiffAt_pi.mp h (L i)).fderiv_right (m := 1) le_rfl).clm_apply contDiffAt_const
  have m (i j : Fin 2) : IntegrableOn (fun x => fderiv ℝ (B (fun _ => i)) x (vec j)) D :=
    (((c _).continuous_fderiv one_ne_zero).clm_apply continuous_const).continuousOn.integrableOn_compact isCompact_Icc
  have q (x : R 2) : (∑ I, d B I (id x) * J I id x) =
      fderiv ℝ (B (fun _ => 1)) x (vec 0) - fderiv ℝ (B (fun _ => 0)) x (vec 1) := by
    rw [← Equiv.sum_comp (finTwoArrowEquiv (Fin 2)).symm,Fintype.sum_prod_type]
    change (∑ i : Fin 2, ∑ j : Fin 2, d B ![i,j] x * J ![i,j] id x) = _
    simp [Fin.sum_univ_two,helper_partial_pair,definition_10_11_matrix _ differentiableAt_id,
      Matrix.det_fin_two,Pi.single_apply,sub_eq_add_neg]
  change F (d B) D id = 0
  unfold definition_10_11_integral
  simp_rw [q]
  rw [integral_sub (m 1 0) (m 0 1)]
  have r : ∀ i j : Fin 2, i ≠ j →
      (∫ x in D, fderiv ℝ (B (fun _ => i)) x (vec j)) = 0 := by
    intro i j ne
    apply helper_period_integral _ _ (c _)
    intro x
    unfold B
    rw [helper_sphere_pullback,helper_sphere_pullback]
    have h : (0 : Fin 2).insertNth (π:ℝ) x = ![π,x 0] := by funext l; fin_cases l <;> rfl
    have w : (0 : Fin 2).insertNth (0:ℝ) x = ![0,x 0] := by funext l; fin_cases l <;> rfl
    have b : (1 : Fin 2).insertNth (2*π) x = ![x 0,2*π] := by funext l; fin_cases l <;> rfl
    have l : (1 : Fin 2).insertNth (0:ℝ) x = ![x 0,0] := by funext l; fin_cases l <;> rfl
    fin_cases i <;> fin_cases j <;> first | exact (ne rfl).elim |
      simp [h,w,b,l,(helper_sphere_partials _).1,(helper_sphere_partials _).2,
        example_10_32,Fin.sum_univ_three]
  rw [r 1 0 one_ne_zero,r 0 1 zero_ne_one,sub_self]
noncomputable abbrev ExactSphereIntegralZero := @helper_sphere_exact_zero

theorem example_10_37_nonexact : ¬definition_10_34 E ζ := by
  rintro ⟨_,A,a,e⟩
  have p : (0 : R 2) ≤ b₀ := by intro i; fin_cases i <;> simp <;> positivity
  have h := e D Z (.inl ⟨_,_,p,rfl⟩) (fun x _ => helper_sphere_maps (mem_univ x))
    (fun _ _ => helper_sphere_smooth.contDiffAt.of_le (by decide))
  rw [example_10_37_integral,helper_sphere_exact_zero a] at h
  exact (by positivity : 0 < 4*π).ne' h
noncomputable abbrev SolidAngleNonexact := @example_10_37_nonexact

theorem example_10_37_nonboundary {C : List (ℤˣ × ((R 3) → R 3))}
    (h : definition_10_30_chain E C) :
    ¬∀ A : (Fin 2 → Fin 3) → (R 3) → ℝ, (∀ I, ContinuousOn (A I) E) →
      F A D Z = definition_10_30_integral (definition_10_30_total C) A := by
  intro b
  have e := b ζ fun I => (example_10_37_closed.2.1 I).continuousOn
  rw [example_10_37_integral,remarks_10_35_c h example_10_37_closed] at e
  exact (by positivity : 0 < 4*π).ne' e
noncomputable abbrev SphereDoesNotBound := @example_10_37_nonboundary

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter10
