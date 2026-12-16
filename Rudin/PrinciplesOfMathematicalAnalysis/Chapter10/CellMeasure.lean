import Rudin.PrinciplesOfMathematicalAnalysis.Chapter10.Cells
import Mathlib.MeasureTheory.Integral.Pi

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter10
open Filter Topology Set
noncomputable section

open MeasureTheory Function
local notation "R" n:max => Fin n → ℝ
variable {n : ℕ} {a b x : R n} {f g : (R n) → ℝ}

local notation "S" => definition_10_1_slice
local notation "J" => definition_10_1_iterated
open Finset

theorem helper_shift_indices {a b : R (n+1)} (l : List (Fin n)) (f : (R (n+1)) → ℝ)
    (t : ℝ) (x : R n) :
    J a b (l.map Fin.succ) f (Fin.cons t x) =
      J (Fin.tail a) (Fin.tail b) l (fun z => f (Fin.cons t z)) x := by
  induction l generalizing x with
  | nil => rfl
  | cons i l ih =>
    change (∫ s in Set.Icc (a i.succ) (b i.succ), J a b (l.map Fin.succ) f
      (update (Fin.cons t x) i.succ s)) = _
    apply setIntegral_congr_fun measurableSet_Icc
    intro s _
    have h : update (Fin.cons t x : R (n+1)) i.succ s = (Fin.cons t (update x i s) : R (n+1)) := by
      funext j
      cases j using Fin.cases with
      | zero => rw [update_of_ne (Ne.symm (Fin.succ_ne_zero i))]; rfl
      | succ j =>
        by_cases e : j = i
        · subst j; simp
        simp [e]
    exact (congrArg (J a b (l.map Fin.succ) f) h).trans (ih _)
noncomputable abbrev ShiftRemainingCoordinates := @helper_shift_indices

theorem helper_pi_integral {μ : Fin n → Measure ℝ} [∀ i, IsFiniteMeasure (μ i)]
    (H : Integrable f (Measure.pi μ)) (x : R n)
    (h : ∀ i, μ i = volume.restrict (Set.Icc (a i) (b i))) :
    (∫ z, f z ∂Measure.pi μ) = J a b (List.finRange n) f x := by
  induction n with
  | zero =>
    rw [show f = fun _ => f x from funext fun z => congrArg f (Subsingleton.elim z x)]
    simp [definition_10_1_iterated,measureReal_def]
  | succ n ih =>
    have split := (measurePreserving_piFinSuccAbove μ 0).symm
    have I := (split.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).mpr H
    simp only [Function.comp_def] at I
    rw [← split.integral_comp', integral_prod _ I]
    simp only [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, Fin.insertNth_zero,
      Equiv.coe_fn_mk,Fin.zero_succAbove,cast_eq,Function.comp_def] at I ⊢
    rw [List.finRange_succ]
    change _ = ∫ t, J a b ((List.finRange n).map Fin.succ) f (update x 0 t)
      ∂volume.restrict (Set.Icc (a 0) (b 0))
    rw [← h 0]
    apply integral_congr_ae
    filter_upwards [I.prod_right_ae] with t ht
    have eq : update x 0 t = Fin.cons t (Fin.tail x) := by
      funext i; cases i using Fin.cases <;> simp [Fin.tail]
    rw [eq,helper_shift_indices]
    exact ih ht _ (fun i => h i.succ)
noncomputable abbrev FiniteProductIntegration := @helper_pi_integral

theorem definition_10_3_cell (H : IntegrableOn f (Set.Icc a b)) (x : R n) :
    (∫ z in Set.Icc a b, f z) = J a b (List.finRange n) f x := by
  let μ := fun i => volume.restrict (Set.Icc (a i) (b i))
  have e : volume.restrict (Set.Icc a b) = Measure.pi μ := by
    rw [show Set.Icc a b = Set.univ.pi (fun i => Set.Icc (a i) (b i)) by
      ext y; simp, volume_pi, Measure.restrict_pi_pi]
  rw [IntegrableOn,e] at H
  rw [e]
  exact helper_pi_integral H x (fun i => rfl)
noncomputable abbrev CellMeasureAgreement := @definition_10_3_cell

theorem definition_10_3 {α : Type*} [Zero α] (f : (R n) → α) :
    tsupport f = closure {x | f x ≠ 0} := rfl
noncomputable abbrev ClosedSupport := @definition_10_3

theorem definition_10_3_integral (C : Continuous f) (H : tsupport f ⊆ Set.Icc a b) :
    (∫ x, f x) = definition_10_1_integral a b f := by
  have e : ∀ x, x ∉ Set.Icc a b → f x = 0 :=
    fun x hx => Classical.byContradiction fun h => hx (H (subset_closure (show x ∈ support f from h)))
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero e]
  exact definition_10_3_cell (C.continuousOn.integrableOn_compact isCompact_Icc) _
noncomputable abbrev IntegralOverContainingCell := @definition_10_3_integral

theorem definition_10_3_independent {c d : R n} (C : Continuous f)
    (H : tsupport f ⊆ Set.Icc a b) (K : tsupport f ⊆ Set.Icc c d) :
    definition_10_1_integral a b f = definition_10_1_integral c d f :=
  (definition_10_3_integral C H).symm.trans (definition_10_3_integral C K)
noncomputable abbrev SupportCellIndependence := @definition_10_3_independent

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter10
