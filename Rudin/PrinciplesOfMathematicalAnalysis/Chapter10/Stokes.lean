import Rudin.PrinciplesOfMathematicalAnalysis.Chapter10.StokesFaces
import Rudin.PrinciplesOfMathematicalAnalysis.Chapter10.PullbackDerivative
import Rudin.PrinciplesOfMathematicalAnalysis.Chapter10.Transport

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

local notation "pb" => definition_10_21
local notation "bd" => definition_10_30_boundary
local notation "Cint" => definition_10_30_integral
variable {W : Set (R n)} {T : (R (k+1)) → R n}

theorem helper_pullback_c1 (s : definition_10_30 W T) (a : ∀ I, ContDiffOn ℝ 1 (A I) W)
    (L : Fin k → Fin (k+1)) (x : R (k+1)) (hx : x ∈ Q (k+1)) :
    ContDiffAt ℝ 1 (pb T A L) x := by
  have h := s.2.2 x hx
  unfold definition_10_21 definition_10_18_df
  apply ContDiffAt.sum
  intro I _
  apply ContDiffAt.mul (((a I).contDiffAt (s.1.mem_nhds (s.2.1 hx))).comp x (h.of_le (by decide)))
  apply contDiffAt_prod
  intro i _
  exact ((contDiffAt_pi.mp h (I i)).fderiv_right (m := 1) le_rfl).clm_apply contDiffAt_const
noncomputable abbrev SmoothPulledCoefficients := @helper_pullback_c1

theorem theorem_10_33_simplex (s : definition_10_30 W T) (a : ∀ I, ContDiffOn ℝ 1 (A I) W) :
    F (d A) (Q (k+1)) T = Cint (bd T) A := by
  let E := {x | T x ∈ W ∧ ContDiffAt ℝ 2 T x}
  have o : IsOpen E := by
    apply isOpen_iff_mem_nhds.mpr
    rintro x ⟨u,v⟩
    exact inter_mem (v.continuousAt (s.1.mem_nhds u)) (v.eventually (by simp))
  have m : MapsTo T E W := fun _ h => h.1
  have c : ContDiffOn ℝ 2 T E := fun _ h => h.2.contDiffWithinAt
  have b : MapsTo id (Q (k+1)) E := fun _ h => ⟨s.2.1 h,s.2.2 _ h⟩
  have t (x) (hx : x ∈ Q (k+1)) := (s.2.2 x hx).differentiableAt (by simp)
  calc
    _ = F (pb T (d A)) (Q (k+1)) id :=
      theorem_10_25 (fun _ _ => differentiableAt_id) t example_10_4_closed.measurableSet _
    _ = F (d (pb T A)) (Q (k+1)) id :=
      (theorem_10_22_c o s.1 m c a _ _ (.inr rfl) b (fun _ _ => contDiffAt_id)).symm
    _ = _ := by
      rw [theorem_10_33_standard _ (helper_pullback_c1 s a)]
      unfold definition_10_30_integral definition_10_30_boundary
      rw [List.map_ofFn,List.sum_ofFn]
      refine Finset.sum_congr rfl fun j _ => ?_
      have e : (((-1:ℤˣ)^j.val : ℤˣ) : ℤ) = (-1:ℤ)^j.val := rfl
      simp only [comp_apply,e,
        Int.cast_pow,Int.cast_neg,Int.cast_one]
      congr 1
      symm
      apply theorem_10_25 _ _ example_10_4_closed.measurableSet
      · unfold definition_10_30_face definition_10_26_simplex
        intro x _
        fun_prop
      exact fun x hx => t _ (definition_10_30_maps j hx)
noncomputable abbrev SmoothSimplexStokes := @theorem_10_33_simplex

theorem theorem_10_33 {C : List (ℤˣ × ((R (k+1)) → R n))}
    (s : definition_10_30_chain W C) (a : ∀ I, ContDiffOn ℝ 1 (A I) W) :
    Cint C (d A) = Cint (definition_10_30_total C) A := by
  induction C with
  | nil => simp [definition_10_30_integral,definition_10_30_total]
  | cons z C ih =>
    have h := theorem_10_33_simplex (s z (by simp)) a
    have u := ih (fun y hy => s y (List.mem_cons_of_mem _ hy))
    unfold definition_10_30_integral definition_10_30_total at *
    simp only [List.map_cons,List.sum_cons,List.flatMap_cons,List.map_append,List.sum_append,h,u]
    congr 1
    rw [List.map_map,← List.sum_map_mul_left]
    congr 2
    funext w
    simp [mul_assoc]
noncomputable abbrev StokesTheorem := @theorem_10_33

theorem theorem_10_33_interval (g : ℝ → ℝ) (h : ∀ x ∈ Icc (0:ℝ) 1, ContDiffAt ℝ 1 g x) :
    (∫ x in (0:ℝ)..1, deriv g x) = g 1 - g 0 := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
  · rw [uIcc_of_le zero_le_one]
    exact fun x hx => ((h x hx).differentiableAt one_ne_zero).hasDerivAt
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le zero_le_one]
  exact fun x hx => (((h x hx).continuousAt_fderiv one_ne_zero).clm_apply
    (continuousAt_const (y := (1:ℝ)))).continuousWithinAt
noncomputable abbrev IntervalStokes := @theorem_10_33_interval

theorem theorem_10_33_projection (r : Fin (k+1)) (v : R k) :
    J r.succAbove (face r.succ) v = 1 ∧
    J r.succAbove (S (theorem_10_33_upper r)) v = 1 := by
  rw [theorem_10_33_top_minor _ r (fun i => Fin.succAbove_ne r i)]
  suffices J r.succAbove (face r.succ) v = 1 from ⟨this,this⟩
  have e : (fun x i => face r.succ x (r.succAbove i)) = id := by
    funext x i
    simp [theorem_10_33_lower_map,helper_insert]
  rw [definition_10_11_jacobian,e,fderiv_id]
  exact LinearMap.det_id
noncomputable abbrev UnitProjectionMinors := @theorem_10_33_projection

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter10
