import Rudin.PrinciplesOfMathematicalAnalysis.Chapter10.Stokes
import Rudin.PrinciplesOfMathematicalAnalysis.Chapter07.RealStone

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

open Chapter07
variable (K : Set (R n))

theorem helper_smooth_dense [CompactSpace K] :
    Dense {g : C(↥K,ℝ) | ∃ f : (R n) → ℝ, ContDiff ℝ 1 f ∧ ∀ x : K, f x = g x} := by
  let B : NonUnitalSubalgebra ℝ C(↥K,ℝ) := {
    carrier := {g | ∃ f : (R n) → ℝ, ContDiff ℝ 1 f ∧ ∀ x : K, f x = g x}
    zero_mem' := ⟨fun _ => 0,contDiff_const,fun _ => rfl⟩
    add_mem' := by
      rintro g h ⟨f,c,b⟩ ⟨p,q,s⟩
      exact ⟨fun x => f x + p x,c.add q,fun x => by simp [b,s]⟩
    mul_mem' := by
      rintro g h ⟨f,c,b⟩ ⟨p,q,s⟩
      exact ⟨fun x => f x * p x,c.mul q,fun x => by simp [b,s]⟩
    smul_mem' := by
      rintro a g ⟨f,c,b⟩
      exact ⟨fun x => a * f x,contDiff_const.mul c,fun x => by simp [b]⟩ }
  have s : SeparatesPoints (B : Set C(↥K,ℝ)) := by
    intro x y h
    obtain ⟨i,t⟩ := Function.ne_iff.mp (show x.val ≠ y.val from fun e => h (Subtype.ext e))
    exact ⟨⟨fun z => z.val i,(continuous_apply i).comp continuous_subtype_val⟩,⟨fun z => z i,by fun_prop,fun _ => rfl⟩,t⟩
  have v : VanishesNowhere (B : Set C(↥K,ℝ)) :=
    fun _ => ⟨1,⟨fun _ => 1,contDiff_const,fun _ => rfl⟩,one_ne_zero⟩
  exact fun g => theorem_7_32 B s v g
noncomputable abbrev DenseSmoothRestrictions := @helper_smooth_dense

open scoped Classical in
def helper_extend_coeff (B : (Fin k → Fin n) → C(↥K,ℝ)) (I : Fin k → Fin n) (x : R n) :=
  if h : x ∈ K then B I ⟨x,h⟩ else 0
noncomputable abbrev ExtendCoefficients := @helper_extend_coeff

local notation "extc" => helper_extend_coeff
variable {K}

theorem helper_extend_cont (B : (Fin k → Fin n) → C(↥K,ℝ)) (I : Fin k → Fin n) :
    ContinuousOn (extc K B I) K := by
  rw [continuousOn_iff_continuous_restrict]
  convert (B I).continuous using 1
  funext x
  simp [Set.restrict,helper_extend_coeff,x.property]
noncomputable abbrev ContinuousRestriction := @helper_extend_cont

theorem helper_surface_cont [CompactSpace K] {Φ : (R k) → R n}
    (m : MapsTo Φ (Q k) K) (p : ∀ x ∈ Q k, ContDiffAt ℝ 1 Φ x) :
    Continuous (fun B : (Fin k → Fin n) → C(↥K,ℝ) => F (extc K B) (Q k) Φ) := by
  rw [continuous_iff_continuousAt]
  intro A
  unfold definition_10_11_integral
  apply continuousAt_of_dominated (bound := fun x => ∑ I, (‖A‖+1) * ‖J I Φ x‖)
  · exact Eventually.of_forall fun B =>
      (helper_form_integrable (.inr rfl) m p (helper_extend_cont B)).aestronglyMeasurable
  · filter_upwards [Metric.ball_mem_nhds A zero_lt_one] with B h
    filter_upwards [ae_restrict_mem example_10_4_closed.measurableSet] with x hx
    apply (norm_sum_le _ _).trans
    refine Finset.sum_le_sum fun I _ => ?_
    rw [norm_mul,helper_extend_coeff,dif_pos (m hx)]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    apply ((B I).norm_coe_le_norm _).trans
    apply (norm_le_pi_norm B I).trans
    have u : ‖B - A‖ < 1 := by simpa [Metric.mem_ball,dist_eq_norm] using h
    linarith [norm_sub_norm_le B A]
  · apply ContinuousOn.integrableOn_compact example_10_4_compact
    apply continuousOn_finsetSum
    intro I _
    apply continuousOn_const.mul
    intro x hx
    have g : ContDiffAt ℝ 1 (fun u i => Φ u (I i)) x :=
      contDiffAt_pi.mpr fun i => contDiffAt_pi.mp (p x hx) _
    exact (ContinuousLinearMap.continuous_det.continuousAt.comp
      (g.continuousAt_fderiv one_ne_zero)).norm.continuousWithinAt
  filter_upwards [ae_restrict_mem example_10_4_closed.measurableSet] with x hx
  simp only [helper_extend_coeff,dif_pos (m hx)]
  apply Continuous.continuousAt
  apply continuous_finsetSum
  intro I _
  exact ((continuous_eval_const _).comp (continuous_apply I)).mul continuous_const
noncomputable abbrev SurfaceIntegralContinuous := @helper_surface_cont

local notation "Cint" => definition_10_30_integral
variable {C : List (ℤˣ × ((R k) → R n))}

theorem helper_chain_cont [CompactSpace K]
    (h : ∀ z ∈ C, MapsTo z.2 (Q k) K ∧ ∀ x ∈ Q k, ContDiffAt ℝ 1 z.2 x) :
    Continuous (fun B : (Fin k → Fin n) → C(↥K,ℝ) => Cint C (extc K B)) := by
  induction C with
  | nil => simp [definition_10_30_integral,continuous_const]
  | cons z C ih =>
    simp only [definition_10_30_integral,List.map_cons,List.sum_cons]
    obtain ⟨m,p⟩ := h z (by simp)
    exact (continuous_const.mul (helper_surface_cont m p)).add
      (ih (fun y hy => h y (List.mem_cons_of_mem _ hy)))
noncomputable abbrev ChainIntegralContinuous := @helper_chain_cont

theorem helper_chain_congr {B : (Fin k → Fin n) → (R n) → ℝ}
    (h : ∀ z ∈ C, MapsTo z.2 (Q k) K) (e : ∀ I, EqOn (A I) (B I) K) :
    Cint C A = Cint C B := by
  unfold definition_10_30_integral
  congr 1
  refine List.map_congr_left fun z hz => ?_
  congr 1
  apply setIntegral_congr_fun example_10_4_closed.measurableSet
  intro x hx
  exact Finset.sum_congr rfl fun I _ => congrArg (· * J I z.2 x) (e I (h z hz hx))
noncomputable abbrev ChainIntegralCongruence := @helper_chain_congr

theorem helper_chain_dense [CompactSpace K] {D : List (ℤˣ × ((R k) → R n))}
    (c : ∀ z ∈ C, MapsTo z.2 (Q k) K ∧ ∀ x ∈ Q k, ContDiffAt ℝ 1 z.2 x)
    (d' : ∀ z ∈ D, MapsTo z.2 (Q k) K ∧ ∀ x ∈ Q k, ContDiffAt ℝ 1 z.2 x)
    (s : ∀ B : (Fin k → Fin n) → (R n) → ℝ, (∀ I, ContDiff ℝ 1 (B I)) → Cint C B = Cint D B)
    (a : ∀ I, ContinuousOn (A I) K) : Cint C A = Cint D A := by
  let Y := {g : C(↥K,ℝ) | ∃ f : (R n) → ℝ, ContDiff ℝ 1 f ∧ ∀ x : K, f x = g x}
  let X := Set.pi (univ : Set (Fin k → Fin n)) (fun _ => Y)
  have h : Dense X := dense_pi _ (fun _ _ => helper_smooth_dense K)
  have e (B : (Fin k → Fin n) → C(↥K,ℝ)) (b : B ∈ X) :
      Cint C (extc K B) = Cint D (extc K B) := by
    choose f u v using (fun I => show ∃ f : (R n) → ℝ, ContDiff ℝ 1 f ∧ ∀ x : K, f x = B I x
      from b I (mem_univ I))
    have r (I) : EqOn (extc K B I) (f I) K := by
      intro x hx
      rw [helper_extend_coeff,dif_pos hx]
      exact (v I ⟨x,hx⟩).symm
    rw [helper_chain_congr (fun z hz => (c z hz).1) r,
      helper_chain_congr (fun z hz => (d' z hz).1) r,s f u]
  let B : (Fin k → Fin n) → C(↥K,ℝ) := fun I => ⟨_,continuousOn_iff_continuous_restrict.mp (a I)⟩
  have r (I) : EqOn (A I) (extc K B I) K := by
    intro x hx
    rw [helper_extend_coeff,dif_pos hx]
    rfl
  rw [helper_chain_congr (fun z hz => (c z hz).1) r,helper_chain_congr (fun z hz => (d' z hz).1) r]
  exact closure_minimal (fun g hg => e g hg)
    (isClosed_eq (helper_chain_cont c) (helper_chain_cont d')) (h B)
noncomputable abbrev SmoothTestsDetermineChains := @helper_chain_dense

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter10
