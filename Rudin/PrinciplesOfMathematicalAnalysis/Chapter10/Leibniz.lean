import Rudin.PrinciplesOfMathematicalAnalysis.Chapter10.Rotation

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter10
open Filter Topology Set
noncomputable section

open MeasureTheory Function
local notation "R" n:max => Fin n → ℝ
variable {k n : ℕ} {D : Set (R k)} {E : Set (R n)} {Φ : (R k) → R n}
variable {A B : (Fin k → Fin n) → (R n) → ℝ}
local notation "J" => definition_10_11_jacobian
local notation "F" => definition_10_11_integral

variable {p q r : ℕ} {U : Fin p → Fin n} {V : Fin q → Fin n} {W : Fin r → Fin n}
local notation "sig" => definition_10_14_sign
local notation "ap" => Fin.append

local notation "d" => definition_10_18
local notation "wedge" => definition_10_17
variable {a : (Fin p → Fin n) → (R n) → ℝ} {b : (Fin q → Fin n) → (R n) → ℝ}

set_option maxHeartbeats 1200000 in
theorem theorem_10_20_product {x : R n} (c : ∀ I, DifferentiableAt ℝ (a I) x)
    (g : ∀ I, DifferentiableAt ℝ (b I) x) (L : Fin (p+q+1) → Fin n) :
    d (wedge a b) L x =
    wedge (d a) b (L ∘ Fin.cast (by omega : p+1+q = p+q+1)) x +
    wedge a (d b) (L ∘ helper_rotate p q) x := by
  obtain ⟨_,l,m,r'⟩ := theorem_10_20_rotate p q
  have s : (L ∘ helper_rotate p q) ∘ Fin.castAdd (q+1) = (L ∘ Fin.succ) ∘ Fin.castAdd q :=
    funext fun i => congrArg L (l i)
  have t : ((L ∘ helper_rotate p q) ∘ Fin.natAdd p) ∘ Fin.succ =
      (L ∘ Fin.succ) ∘ Fin.natAdd p := funext fun i => congrArg L (r' i)
  have w : ((L ∘ helper_rotate p q) ∘ Fin.natAdd p) (0 : Fin (q+1)) = L 0 := by
    exact congrArg L m
  have u : (L ∘ Fin.cast (by omega : p+1+q = p+q+1)) ∘ Fin.natAdd (p+1) =
      (L ∘ Fin.succ) ∘ Fin.natAdd p := by
    funext i
    apply congrArg L; apply Fin.ext; simp; omega
  simp only [definition_10_18,definition_10_17,s,t,w,u]
  let A := a ((L ∘ Fin.succ) ∘ Fin.castAdd q)
  let B := b ((L ∘ Fin.succ) ∘ Fin.natAdd p)
  have f : HasFDerivAt (fun y => A y * B y)
      (A x • fderiv ℝ B x + B x • fderiv ℝ A x) x :=
    (c _).hasFDerivAt.mul (g _).hasFDerivAt
  rw [show wedge a b (L ∘ Fin.succ) = (fun y => A y * B y) from rfl,f.fderiv]
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul]
  rw [add_comm,mul_comm (B x)]
  rfl
noncomputable abbrev DifferentiatedCoefficients := @theorem_10_20_product

theorem theorem_10_20_a (o : IsOpen E) (c : ∀ I, ContDiffOn ℝ 1 (a I) E)
    (g : ∀ I, ContDiffOn ℝ 1 (b I) E) :
    definition_10_13 E (d (wedge a b))
      (fun L x => wedge (d a) b (L ∘ Fin.cast (by omega : p+1+q = p+q+1)) x +
        (-1:ℝ)^p * wedge a (d b) L x) := by
  intro D Φ h m z
  apply setIntegral_congr_fun (definition_10_10_compact h).measurableSet
  intro u hu
  let σ := helper_rotate p q
  let τ : Equiv.Perm (Fin (p+q+1) → Fin n) := Equiv.arrowCongr σ.symm (Equiv.refl _)
  have t := theorem_10_20_product (a := a) (b := b)
    (fun I => ((c I).contDiffAt (o.mem_nhds (m hu))).differentiableAt one_ne_zero)
    (fun I => ((g I).contDiffAt (o.mem_nhds (m hu))).differentiableAt one_ne_zero)
  simp only [t,add_mul,Finset.sum_add_distrib]
  congr 1
  let G (L : Fin (p+q+1) → Fin n) := (-1:ℝ)^p * wedge a (d b) L (Φ u) * J L Φ u
  refine Eq.trans ?_ (Equiv.sum_comp τ G)
  apply Finset.sum_congr rfl
  intro L _
  have y : τ L = L ∘ σ := rfl
  unfold G
  rw [y,definition_10_13_permute _ _ ((z u hu).differentiableAt one_ne_zero)]
  have v : (Equiv.Perm.sign σ : ℤ) = (-1:ℤ)^p := (theorem_10_20_rotate p q).1
  rw [v]
  push_cast
  have j : (-1:ℝ)^p * (-1:ℝ)^p = 1 := by rw [← mul_pow]; simp
  unfold σ
  linear_combination -wedge a (d b) (L ∘ helper_rotate p q) (Φ u) * J L Φ u * j
noncomputable abbrev GradedLeibnizRule := @theorem_10_20_a

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter10
