import Rudin.PrinciplesOfMathematicalAnalysis.Chapter10.SmoothChains
import Rudin.PrinciplesOfMathematicalAnalysis.Chapter10.Differential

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

def helper_insert (r : Fin (k+1)) (v : R k) (t : ℝ) : R (k+1) :=
  r.insertNth t v
noncomputable abbrev SliceInsertion := @helper_insert

local notation "ins" => helper_insert

theorem helper_insert_mem (r : Fin (k+1)) (v : R k) (t : ℝ) :
    ins r v t ∈ Q (k+1) ↔ v ∈ Q k ∧ t ∈ Icc 0 (1-∑ i, v i) := by
  have b : ∑ i, ins r v t i = t + ∑ i, v i := by
    rw [Fin.sum_univ_succAbove _ r]; simp [helper_insert]
  constructor
  · rintro ⟨h,m⟩
    have a : 0 ≤ t := by simpa [helper_insert] using (show 0 ≤ ins r v t r from h r)
    rw [b] at m
    exact ⟨⟨fun i => by simpa [helper_insert] using
      (show 0 ≤ ins r v t (r.succAbove i) from h _),by linarith⟩,a,by linarith⟩
  rintro ⟨⟨h,_⟩,a,m⟩
  refine ⟨?_,by rw [b]; linarith⟩
  intro i
  refine r.succAboveCases ?_ (fun j => ?_) i
  · simpa [helper_insert] using a
  simpa [helper_insert] using h j
noncomputable abbrev SimplexSliceCriterion := @helper_insert_mem

theorem helper_insert_deriv (r : Fin (k+1)) (v : R k) (t : ℝ) :
    HasDerivAt (ins r v) (vec r) t := by
  apply hasDerivAt_pi.mpr
  intro i
  refine r.succAboveCases ?_ (fun j => ?_) i
  · simpa [helper_insert] using (hasDerivAt_id' t)
  simpa [helper_insert,Pi.single_apply,Fin.succAbove_ne] using hasDerivAt_const t (v j)
noncomputable abbrev SliceVelocity := @helper_insert_deriv

theorem helper_integral_slices (r : Fin (k+1)) (h : IntegrableOn f (Q (k+1))) :
    (∫ x in Q (k+1), f x) =
    ∫ v in Q k, ∫ t in Icc 0 (1-∑ i, v i), f (ins r v t) := by
  have m := (example_10_4_closed (n := k+1)).measurableSet
  have g := (integrable_indicator_iff m).mpr h
  have b := (volume_preserving_piFinSuccAbove (fun _ => ℝ) r).symm
  have u := (b.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).mpr g
  rw [← integral_indicator m,← b.integral_comp']
  refine (integral_prod_symm _ u).trans ?_
  rw [
    ← integral_indicator example_10_4_closed.measurableSet]
  congr 1
  funext v
  change (∫ t, (Q (k+1)).indicator f (ins r v t)) = _
  by_cases a : v ∈ Q k
  · rw [indicator_of_mem a,← integral_indicator measurableSet_Icc]
    simp [Set.indicator,helper_insert_mem,a]
  simp [Set.indicator,helper_insert_mem,a]
noncomputable abbrev SimplexFubini := @helper_integral_slices

theorem theorem_10_33_ftc (r : Fin (k+1)) (h : ∀ x ∈ Q (k+1), ContDiffAt ℝ 1 f x) :
    (∫ x in Q (k+1), fderiv ℝ f x (vec r)) =
    ∫ v in Q k, f (ins r v (1-∑ i, v i)) - f (ins r v 0) := by
  have c : ContinuousOn (fun x => fderiv ℝ f x (vec r)) (Q (k+1)) :=
    fun x hx => ((h x hx).continuousAt_fderiv one_ne_zero).clm_apply
      continuousAt_const |>.continuousWithinAt
  rw [helper_integral_slices r (c.integrableOn_compact example_10_4_compact)]
  apply setIntegral_congr_fun example_10_4_closed.measurableSet
  intro v hv
  have a : 0 ≤ 1-∑ i, v i := sub_nonneg.mpr hv.2
  have b : MapsTo (ins r v) (Icc 0 (1-∑ i, v i)) (Q (k+1)) :=
    fun t ht => (helper_insert_mem r v t).mpr ⟨hv,ht⟩
  dsimp only
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le a]
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := f ∘ ins r v)
  · rw [uIcc_of_le a]
    exact fun t ht => ((h _ (b ht)).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt t
      (helper_insert_deriv r v t)
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le a]
  exact c.comp (fun t _ => (helper_insert_deriv r v t).continuousAt.continuousWithinAt) b
noncomputable abbrev SimplexFundamentalTheorem := @theorem_10_33_ftc

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter10
