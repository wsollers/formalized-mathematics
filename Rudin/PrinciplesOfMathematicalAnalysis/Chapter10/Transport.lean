import Rudin.PrinciplesOfMathematicalAnalysis.Chapter10.PullbackComposition

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter10
open Filter Topology Set
noncomputable section

open MeasureTheory Function
local notation "R" n:max => Fin n → ℝ
variable {k n : ℕ} {D : Set (R k)} {E : Set (R n)} {Φ : (R k) → R n}
variable {A B : (Fin k → Fin n) → (R n) → ℝ}
local notation "J" => definition_10_11_jacobian
local notation "F" => definition_10_11_integral

variable {m p q : ℕ} {T : (R n) → R m}
variable {a b : (Fin k → Fin m) → (R m) → ℝ}
local notation "df" => definition_10_18_df
local notation "wedge" => definition_10_17

local notation "d" => definition_10_18
local notation "pb" => definition_10_21
local notation "e" i:max => (Pi.single i (1 : ℝ))
variable {x : R n}

variable {r : ℕ} {S : (R m) → R r}

theorem theorem_10_24_identity (L : Fin k → Fin k) (u : R k) :
    J L id u = (definition_10_14_sign L : ℝ) := by
  have h : DifferentiableAt ℝ (id : (R k) → R k) u := differentiableAt_id
  by_cases b : Injective L
  · let σ := Equiv.ofBijective L (Finite.injective_iff_bijective.mp b)
    have one : J (id : Fin k → Fin k) id u = 1 := by
      change (fderiv ℝ (id : (R k) → R k) u).det = 1
      rw [fderiv_id]
      exact LinearMap.det_id
    have a := definition_10_14_positive (id : Fin k → Fin k) strictMono_id
    have m := Chapter09.helper_sign_perm (fun i : Fin k => (i.val : ℤ)) σ
    change definition_10_14_sign L = _ * definition_10_14_sign (id : Fin k → Fin k) at m
    rw [a,mul_one] at m
    rw [m]
    simpa only [one,mul_one,Function.id_comp] using!
      definition_10_13_permute (id : Fin k → Fin k) σ h
  have z : definition_10_14_sign L = 0 := by
    apply Chapter09.definition_9_33_zero
    exact fun f => b fun _ _ a => f (by simp [a])
  simp [definition_10_13_repeated L b h,z]
noncomputable abbrev IdentitySurfaceSignature := @theorem_10_24_identity

theorem theorem_10_24_minor (I : Fin k → Fin n) {u : R k}
    (h : DifferentiableAt ℝ Φ u) :
    J I Φ u = ∑ L : Fin k → Fin k,
      (∏ i, df (fun y => Φ y (I i)) (fun _ => L i) u) * J L id u := by
  rw [definition_10_11_matrix _ h,Chapter09.definition_9_33_det]
  apply Finset.sum_congr rfl
  intro L _
  rw [theorem_10_24_identity,mul_comm]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  let p : (R n) →L[ℝ] ℝ := ContinuousLinearMap.proj (I i)
  have a : fderiv ℝ (fun y => Φ y (I i)) u = p.comp (fderiv ℝ Φ u) :=
    (p.hasFDerivAt.comp u h.hasFDerivAt).fderiv
  rw [definition_10_18_df,a]; rfl
noncomputable abbrev PulledCoordinateVolume := @theorem_10_24_minor

theorem theorem_10_24 (h : ∀ u ∈ D, DifferentiableAt ℝ Φ u) (s : MeasurableSet D)
    (A : (Fin k → Fin n) → (R n) → ℝ) :
    F A D Φ = F (pb Φ A) D id := by
  apply setIntegral_congr_fun s
  intro u hu
  simp only [definition_10_21,id_eq,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro I _
  rw [theorem_10_24_minor I (h u hu),Finset.mul_sum]
  simp only [mul_assoc]
noncomputable abbrev IntegralOnIdentitySurface := @theorem_10_24

theorem theorem_10_25 (h : ∀ u ∈ D, DifferentiableAt ℝ Φ u)
    (c : ∀ u ∈ D, DifferentiableAt ℝ T (Φ u)) (s : MeasurableSet D)
    (a : (Fin k → Fin m) → (R m) → ℝ) :
    F a D (T ∘ Φ) = F (pb T a) D Φ := by
  rw [theorem_10_24 (fun u hu => (c u hu).comp u (h u hu)) s,
    theorem_10_24 h s]
  apply setIntegral_congr_fun s
  intro u hu
  simp only [id_eq,theorem_10_23 (c u hu) (h u hu)]
noncomputable abbrev TransformSurfaceIntegral := @theorem_10_25

theorem theorem_10_22_closed (o : IsOpen E) (c : ContDiffOn ℝ 2 T E) (I : Fin k → Fin m) :
    definition_10_13 E (d (pb T (definition_10_13_term I 1))) 0 := by
  have a (L : Fin k → Fin m) :
      ContDiffOn ℝ 1 (definition_10_13_term I 1 L) univ := by
    unfold definition_10_13_term
    by_cases g : L = I <;> simp [g] <;> exact contDiff_const.contDiffOn
  have z : d (definition_10_13_term I 1) = 0 := by
    funext L x
    unfold definition_10_18
    unfold definition_10_13_term
    by_cases g : L ∘ Fin.succ = I <;> simp [g]
  have w := theorem_10_22_c o isOpen_univ (mapsTo_univ T E) c a
  rw [z,show pb T (0 : (Fin (k+1) → Fin m) → (R m) → ℝ) = 0 by
    funext L x; simp [definition_10_21]] at w
  exact w
noncomputable abbrev PulledCoordinateClosed := @theorem_10_22_closed

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter10
