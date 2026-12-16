import Rudin.PrinciplesOfMathematicalAnalysis.Chapter10.Closed
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter10
open Filter Topology Set
noncomputable section

open MeasureTheory Function
local notation "R" n:max => Fin n → ℝ
variable {n k : ℕ} {E : Set (R n)}
local notation "Cint" => definition_10_30_integral
local notation "d" => definition_10_18

theorem helper_chain_add {C : List (ℤˣ × ((R k) → R n))}
    {A B : (Fin k → Fin n) → (R n) → ℝ} (s : definition_10_30_chain E C)
    (a : ∀ I, ContinuousOn (A I) E) (b : ∀ I, ContinuousOn (B I) E) :
    Cint C (A+B) = Cint C A + Cint C B := by
  induction C with
  | nil => simp [definition_10_30_integral]
  | cons z C ih =>
    have p := s z (by simp)
    have q := ih (fun w h => s w (by simp [h]))
    simp only [definition_10_30_integral,List.map_cons,List.sum_cons] at q ⊢
    rw [q,definition_10_13_add (.inr rfl) p.2.1
      (fun x hx => (p.2.2 x hx).of_le (by decide)) a b]
    ring
noncomputable abbrev ChainIntegralAddition := @helper_chain_add

theorem exercise_10_20 {C : List (ℤˣ × ((R (k+1)) → R n))}
    {A : (Fin k → Fin n) → (R n) → ℝ} {f : (R n) → ℝ}
    (o : IsOpen E) (s : definition_10_30_chain E C)
    (c : ContDiffOn ℝ 1 f E) (a : ∀ I, ContDiffOn ℝ 1 (A I) E) :
    Cint C (fun I x => f x * d A I x) =
      Cint (definition_10_30_total C) (fun I x => f x * A I x) -
      Cint C (fun I x => fderiv ℝ f x (Pi.single (I 0) 1) * A (I ∘ Fin.succ) x) := by
  let B := fun (I : Fin (k+1) → Fin n) x => f x * d A I x
  let H := fun (I : Fin (k+1) → Fin n) x =>
    fderiv ℝ f x (Pi.single (I 0) 1) * A (I ∘ Fin.succ) x
  have p (I) : ContinuousOn (B I) E :=
    c.continuousOn.mul (definition_10_18_continuous o a I)
  have q (I) : ContinuousOn (H I) E :=
    ((c.continuousOn_fderiv_of_isOpen o le_rfl).clm_apply continuousOn_const).mul (a _).continuousOn
  rw [eq_sub_iff_add_eq,← helper_chain_add s p q,
    ← theorem_10_33 s (fun I => c.mul (a I))]
  apply helper_equal_integrals s
  intro D Φ h m _
  apply setIntegral_congr_fun (definition_10_10_compact h).measurableSet
  intro u hu
  apply Finset.sum_congr rfl
  intro I _
  have t := o.mem_nhds (m hu)
  have w := ((c.contDiffAt t).differentiableAt one_ne_zero).hasFDerivAt.mul
    (((a (I ∘ Fin.succ)).contDiffAt t).differentiableAt one_ne_zero).hasFDerivAt
  have y := w.fderiv
  simp only [Pi.add_apply,B,H,definition_10_18]
  rw [show (fun x => f x * A (I ∘ Fin.succ) x) = f * A (I ∘ Fin.succ) from rfl,y]
  simp [mul_comm]
noncomputable abbrev FormsIntegrationByParts := @exercise_10_20

theorem exercise_10_20_interval {a b : ℝ} {f g : ℝ → ℝ}
    (c : ContDiff ℝ 1 f) (d' : ContDiff ℝ 1 g) :
    (∫ t in a..b, f t * deriv g t) = f b * g b - f a * g a -
      ∫ t in a..b, deriv f t * g t := by
  exact intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    c.continuous.continuousOn d'.continuous.continuousOn
    (fun t _ => (c.differentiable one_ne_zero t).hasDerivAt)
    (fun t _ => (d'.differentiable one_ne_zero t).hasDerivAt)
    ((c.continuous_deriv le_rfl).intervalIntegrable _ _)
    ((d'.continuous_deriv le_rfl).intervalIntegrable _ _)
noncomputable abbrev IntervalIntegrationByParts := @exercise_10_20_interval

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter10
