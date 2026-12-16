import Rudin.PrinciplesOfMathematicalAnalysis.Chapter10.Detection
import Rudin.PrinciplesOfMathematicalAnalysis.Chapter10.Closed
import Rudin.PrinciplesOfMathematicalAnalysis.Chapter10.TestSurface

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

local notation "Cint" => definition_10_30_integral
local notation "bd" => definition_10_30_total
local notation "chain" => definition_10_30_chain
local notation "eqf" => definition_10_13
variable {E : Set (R n)} {C : List (ℤˣ × ((R (k+1)) → R n))}
variable {B : (Fin (k+1) → Fin n) → (R n) → ℝ}


theorem helper_density_zero (o : IsOpen E) (a : ∀ I, ContinuousOn (A I) E)
    (h : ∀ Φ : (R k) → R n, definition_10_30 E Φ → F A (Q k) Φ = 0) :
    eqf E A 0 := by
  rw [definition_10_13_zero]
  intro D Φ _ m p
  apply setIntegral_eq_zero_of_forall_eq_zero
  intro x hx
  have v := helper_density_detect o a h (fderiv ℝ Φ x) (m hx)
  unfold helper_density at v
  have r (I : Fin k → Fin n) : J I Φ x = J I (fderiv ℝ Φ x) 0 := by
    rw [definition_10_11_matrix _ ((p x hx).differentiableAt one_ne_zero),
      definition_10_11_matrix _ (fderiv ℝ Φ x).hasFDerivAt.differentiableAt,
      (fderiv ℝ Φ x).hasFDerivAt.fderiv]
  simpa only [← r] using v
noncomputable abbrev SmoothSimplexTests := @helper_density_zero

theorem definition_10_34_implication (e : definition_10_34 E B)
    (c : ∀ I, ContDiffOn ℝ 1 (B I) E) : definition_10_34_closed E B := by
  obtain ⟨o,A,a,h⟩ := e
  refine ⟨o,c,helper_density_zero o (definition_10_18_continuous o c) ?_⟩
  intro Φ s
  let D : List (ℤˣ × ((R (k+2)) → R n)) := [(1,Φ)]
  have b : chain E D := by
    intro z hz
    simp [D] at hz
    subst z
    exact s
  have u := theorem_10_33 b c
  rw [remarks_10_35_b (helper_boundary_chain b) a h,
    remarks_10_35_boundary b (fun I => (a I).continuousOn)] at u
  simpa [D,definition_10_30_integral] using u
noncomputable abbrev ExactIsClosed := @definition_10_34_implication
variable {ω : (Fin 1 → Fin n) → (R n) → ℝ}

theorem helper_partial_pair (i j : Fin n) (x : R n) :
    d ω ![i,j] x = fderiv ℝ (ω (fun _ => j)) x (vec i) := by
  have u : ![i,j] ∘ Fin.succ = fun _ : Fin 1 => j := by
    funext y; fin_cases y; rfl
  rw [definition_10_18,u]
  rfl
noncomputable abbrev TwoIndexCoefficient := @helper_partial_pair

theorem helper_coordinate_pair (i j : Fin n) (x : R n)
    (h : ∀ L : (R 2) →L[ℝ] (R n), helper_density (d ω) L x = 0) :
    d ω ![i,j] x = d ω ![j,i] x := by
  let L : (R 2) →L[ℝ] (R n) :=
    (ContinuousLinearMap.proj 0).smulRight (vec i) +
    (ContinuousLinearMap.proj 1).smulRight (vec j)
  have a := h L
  have p (r s : Fin n) : J ![r,s] L 0 =
      (if r = i then 1 else 0) * (if s = j then 1 else 0) -
      (if r = j then 1 else 0) * (if s = i then 1 else 0) := by
    rw [definition_10_11_matrix _ L.hasFDerivAt.differentiableAt,L.hasFDerivAt.fderiv,Matrix.det_fin_two]
    simp [L,Pi.single_apply]
  unfold helper_density at a
  rw [← Equiv.sum_comp (finTwoArrowEquiv (Fin n)).symm,Fintype.sum_prod_type] at a
  change (∑ r, ∑ s, d ω ![r,s] x * J ![r,s] L 0) = 0 at a
  simp [p,mul_sub,Finset.sum_sub_distrib] at a
  exact sub_eq_zero.mp a
noncomputable abbrev RecoverAntisymmetricPart := @helper_coordinate_pair

theorem remarks_10_35_a (o : IsOpen E) (c : ∀ I, ContDiffOn ℝ 1 (ω I) E) :
    definition_10_34_closed E ω ↔ ∀ x ∈ E, ∀ i j : Fin n,
      fderiv ℝ (ω (fun _ => i)) x (vec j) = fderiv ℝ (ω (fun _ => j)) x (vec i) := by
  constructor
  · intro h x hx i j
    rw [← helper_partial_pair,← helper_partial_pair]
    apply helper_coordinate_pair
    intro L
    apply helper_density_detect o (definition_10_18_continuous o c) _ L hx
    intro Φ z
    exact definition_10_13_zero.mp h.2.2 _ _ (.inr rfl) z.2.1
      (fun y hy => (z.2.2 y hy).of_le (by decide))
  intro h
  refine ⟨o,c,definition_10_13_zero.mpr ?_⟩
  intro D Φ _ m u
  apply setIntegral_eq_zero_of_forall_eq_zero
  intro y hy
  have p := (u y hy).differentiableAt one_ne_zero
  have e (i j : Fin n) : J ![i,j] Φ y = -J ![j,i] Φ y := by
    have a : ![i,j] = ![j,i] ∘ Equiv.swap (0 : Fin 2) 1 := by
      funext l; fin_cases l <;> rfl
    rw [a,definition_10_13_permute _ _ p]
    simp [Equiv.Perm.sign_swap zero_ne_one]
  rw [← Equiv.sum_comp (finTwoArrowEquiv (Fin n)).symm,Fintype.sum_prod_type]
  let g (i j : Fin n) := d ω ![i,j] (Φ y) * J ![i,j] Φ y
  have a : (∑ i, ∑ j, g i j) = -(∑ i, ∑ j, g i j) := by
    conv_lhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold g
    rw [helper_partial_pair,helper_partial_pair,h _ (m hy) i j,e j i,mul_neg]
  change (∑ i, ∑ j, g i j) = 0
  linarith
noncomputable abbrev ClosedOneForm := @remarks_10_35_a

theorem helper_one_coeff (o : IsOpen E) (c : ∀ I, ContinuousOn (ω I) E)
    {η : (Fin 1 → Fin n) → (R n) → ℝ} (b : ∀ I, ContinuousOn (η I) E)
    (e : eqf E ω η) (I : Fin 1 → Fin n) {x : R n} (m : x ∈ E) : ω I x = η I x := by
  have q (L : Fin 1 → Fin n) : StrictMono L := by
    intro i j h
    exact False.elim ((ne_of_lt h) (Subsingleton.elim _ _))
  have z : eqf E (ω - η) 0 := by
    rw [definition_10_13_zero]
    intro D Φ h u p
    simp only [definition_10_11_integral,Pi.sub_apply,sub_mul,Finset.sum_sub_distrib]
    rw [integral_sub (helper_form_integrable h u p c) (helper_form_integrable h u p b)]
    exact sub_eq_zero.mpr (e _ _ h u p)
  exact sub_eq_zero.mp (theorem_10_15 o (fun i => (c i).sub (b i))
    (fun L t => (t (q L)).elim) z (q I) m)
noncomputable abbrev OneFormCoefficients := @helper_one_coeff

theorem remarks_10_35_primitive (o : IsOpen E) (c : ∀ I, ContinuousOn (ω I) E) :
    definition_10_34 E ω ↔ ∃ g : (R n) → ℝ, ContDiffOn ℝ 1 g E ∧
      ∀ x ∈ E, ∀ i : Fin n, fderiv ℝ g x (vec i) = ω (fun _ => i) x := by
  constructor
  · rintro ⟨_,A,a,h⟩
    refine ⟨A Fin.elim0,a _,fun x hx i => ?_⟩
    have b := (helper_one_coeff o c (definition_10_18_continuous o a) h (fun _ => i) hx).symm
    unfold definition_10_18 at b
    rwa [Subsingleton.elim ((fun _ : Fin 1 => i) ∘ Fin.succ) (Fin.elim0 : Fin 0 → Fin n)] at b
  rintro ⟨g,b,m⟩
  refine ⟨o,fun _ => g,fun _ => b,?_⟩
  intro D Φ h u _
  apply setIntegral_congr_fun (definition_10_10_compact h).measurableSet
  intro x hx
  refine Finset.sum_congr rfl fun I _ => ?_
  have l : (fun _ : Fin 1 => I 0) = I := by funext j; rw [Subsingleton.elim j 0]
  simp only [definition_10_18,m _ (u hx),l]
noncomputable abbrev OneFormPotential := @remarks_10_35_primitive

theorem remarks_10_35_loop {γ : ℝ → R n} {a b : ℝ} (ab : a ≤ b)
    (c : ∀ I, ContinuousOn (ω I) E) (e : definition_10_34 E ω) (v : MapsTo γ (Icc a b) E)
    (h : ∀ t ∈ Icc a b, ContDiffAt ℝ 1 γ t) (p : γ a = γ b) :
    F ω ((fun u : R 1 => u 0) ⁻¹' Icc a b) (fun u => γ (u 0)) = 0 := by
  obtain ⟨g,w,r⟩ := (remarks_10_35_primitive e.1 c).mp e
  have j (t) (ht : t ∈ Icc a b) := w.contDiffAt (e.1.mem_nhds (v ht))
  have m (t) (ht : t ∈ Icc a b) := (j t ht).comp t (h t ht)
  rw [definition_10_11_line _ ab (fun t ht i =>
    (contDiffAt_pi.mp (h t ht) i).differentiableAt one_ne_zero)]
  trans ∫ t in a..b, deriv (g ∘ γ) t
  · apply intervalIntegral.integral_congr
    rw [uIcc_of_le ab]
    intro t ht
    simp only [← r _ (v ht)]
    exact example_10_19_chain ((j t ht).differentiableAt one_ne_zero)
      ((h t ht).differentiableAt one_ne_zero)
  trans (g ∘ γ) b - (g ∘ γ) a
  · apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    · rw [uIcc_of_le ab]
      exact fun t ht => ((m t ht).differentiableAt one_ne_zero).hasDerivAt
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le ab]
    exact fun t ht => ((m t ht).derivWithin (m := 0) (by simp)).continuousAt.continuousWithinAt
  simp [p]
noncomputable abbrev PotentialOnLoop := @remarks_10_35_loop

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter10
