import Rudin.PrinciplesOfMathematicalAnalysis.Chapter10.PullbackHessian
import Rudin.PrinciplesOfMathematicalAnalysis.Chapter10.PullbackProduct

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

theorem helper_pullback_leading (T : (R n) → R m) (a : (Fin k → Fin m) → (R m) → ℝ)
    (x : R n) (L : Fin (k+1) → Fin n) :
    pb T (d a) L x = ∑ I : Fin k → Fin m,
      pb T (df (a I)) (fun _ => L 0) x *
        ∏ i, df (fun y => T y (I i)) (fun _ => L i.succ) x := by
  unfold definition_10_21
  simp only [Fin.prod_univ_one,Finset.sum_mul]
  rw [← Fintype.sum_prod_type']
  symm
  let h : ((Fin k → Fin m) × (Fin 1 → Fin m)) ≃ (Fin (k+1) → Fin m) :=
    { toFun := fun z => Fin.cons (z.2 0) z.1
      invFun := fun L => (L ∘ Fin.succ,fun _ => L 0)
      left_inv := by
        rintro ⟨I,K⟩
        apply Prod.ext
        · funext i; simp
        funext i; rw [Subsingleton.elim i 0]; rfl
      right_inv := by
        intro K
        funext i
        refine Fin.cases ?_ (fun j => ?_) i <;> simp }
  apply Fintype.sum_equiv h
  rintro ⟨I,K⟩
  simp [h,definition_10_18,definition_10_18_df,Fin.prod_univ_succ,Function.comp_def,mul_assoc]
noncomputable abbrev PullbackLeadingTerms := @helper_pullback_leading

theorem helper_pullback_expansion (c : ContDiffAt ℝ 2 T x)
    (b : ∀ I, DifferentiableAt ℝ (a I) (T x)) (L : Fin (k+1) → Fin n) :
    d (pb T a) L x = pb T (d a) L x +
      ∑ I, a I (T x) * ∑ i, helper_second T I L i x := by
  let g (I : Fin k → Fin m) (i : Fin k) :=
    df (fun y => T y (I i)) (fun _ => L i.succ)
  have w (I i) : DifferentiableAt ℝ (g I i) x := by
    have t := ((contDiffAt_pi.mp c (I i)).fderiv_right
      (m := 1) le_rfl).differentiableAt one_ne_zero
    exact t.clm_apply (differentiableAt_const _)
  have t := c.differentiableAt (by simp)
  let G (I) := fun y => ∏ i, g I i y
  have u (I) : DifferentiableAt ℝ (G I) x := (HasFDerivAt.finsetProd (u := Finset.univ) (g := g I) (fun i _ => (w I i).hasFDerivAt)).differentiableAt
  let H (I) := fun y => a I (T y) * G I y
  have v (I) : DifferentiableAt ℝ (H I) x := ((b I).comp x t).mul (u I)
  rw [helper_pullback_leading,← Finset.sum_add_distrib]
  change fderiv ℝ (fun y => ∑ I, H I y) x (e (L 0)) = _
  rw [fderiv_fun_sum (fun I _ => v I),ContinuousLinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro I _
  have D : fderiv ℝ (H I) x = a I (T x) • fderiv ℝ (G I) x +
      G I x • fderiv ℝ (a I ∘ T) x :=
    (((b I).comp x t).hasFDerivAt.mul (u I).hasFDerivAt).fderiv
  rw [D,← theorem_10_22_df (b I) t]
  have P := fderiv_finsetProd (u := Finset.univ) (fun i _ => w I i)
  change fderiv ℝ (G I) x = _ at P
  rw [P]
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul,
    ContinuousLinearMap.sum_apply]
  rw [add_comm,mul_comm (G I x)]
  rfl
noncomputable abbrev PullbackProductExpansion := @helper_pullback_expansion

theorem theorem_10_22_c {V : Set (R m)} (o : IsOpen E) (v : IsOpen V)
    (t : MapsTo T E V) (c : ContDiffOn ℝ 2 T E) (b : ∀ I, ContDiffOn ℝ 1 (a I) V) :
    definition_10_13 E (d (pb T a)) (pb T (d a)) := by
  intro D Φ h u p
  apply setIntegral_congr_fun (definition_10_10_compact h).measurableSet
  intro y hy
  have C := c.contDiffAt (o.mem_nhds (u hy))
  have B (I) := ((b I).contDiffAt (v.mem_nhds (t (u hy)))).differentiableAt one_ne_zero
  simp only [helper_pullback_expansion C B,add_mul,Finset.sum_add_distrib]
  rw [add_eq_left]
  simp only [Finset.sum_mul,mul_assoc]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro I _
  rw [← Finset.mul_sum,Finset.sum_comm]
  simp [helper_second_cancels C I ((p y hy).differentiableAt one_ne_zero)]
noncomputable abbrev PullbackExteriorDerivative := @theorem_10_22_c

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter10
