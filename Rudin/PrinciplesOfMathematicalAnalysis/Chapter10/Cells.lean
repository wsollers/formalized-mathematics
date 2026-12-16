import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Instances.Real.Lemmas

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter10
open Filter Topology Set
noncomputable section

open MeasureTheory Function
local notation "R" n:max => Fin n → ℝ
variable {n : ℕ} {a b x : R n} {f g : (R n) → ℝ}

theorem definition_10_1 (a b x : R n) : x ∈ Icc a b ↔ ∀ i, x i ∈ Icc (a i) (b i) :=
  ⟨fun h i => ⟨h.1 i,h.2 i⟩,fun h => ⟨fun i => (h i).1,fun i => (h i).2⟩⟩
noncomputable abbrev CoordinateCell := @definition_10_1

def definition_10_1_slice (a b : R n) (i : Fin n) (f : (R n) → ℝ) (x : R n) :=
  ∫ t in Icc (a i) (b i), f (update x i t)
noncomputable abbrev SliceIntegral := @definition_10_1_slice
local notation "S" => definition_10_1_slice

theorem helper_update_cell (hx : x ∈ Icc a b) {i : Fin n} {t : ℝ}
    (ht : t ∈ Icc (a i) (b i)) : update x i t ∈ Icc a b := by
  apply (definition_10_1 _ _ _).mpr
  intro j
  by_cases h : j = i
  · subst j
    simpa using ht
  simpa [update_of_ne h] using (definition_10_1 _ _ _).mp hx j
noncomputable abbrev ReplaceCellCoordinate := @helper_update_cell

theorem definition_10_1_integrable (C : ContinuousOn f (Icc a b)) (hx : x ∈ Icc a b)
    (i : Fin n) : IntegrableOn (fun t => f (update x i t)) (Icc (a i) (b i)) := by
  have h : ContinuousOn (fun t => f (update x i t)) (Icc (a i) (b i)) :=
    C.comp (show Continuous (fun t : ℝ => update x i t) by fun_prop).continuousOn
      (fun _ ht => helper_update_cell hx ht)
  exact h.integrableOn_compact isCompact_Icc
noncomputable abbrev IntegrableSlice := @definition_10_1_integrable

theorem definition_10_1_continuous (C : ContinuousOn f (Icc a b)) (i : Fin n) :
    ContinuousOn (S a b i f) (Icc a b) := by
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn C
  apply continuousOn_of_dominated (μ := volume.restrict (Icc (a i) (b i)))
    (F := fun x t => f (update x i t)) (bound := fun _ => M)
  · exact fun x hx => (definition_10_1_integrable C hx i).aestronglyMeasurable
  · intro x hx
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact hM _ (helper_update_cell hx ht)
  · exact continuousOn_const.integrableOn_compact isCompact_Icc
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  exact C.comp (continuous_id.update i continuous_const).continuousOn
    (fun _ hx => helper_update_cell hx ht)
noncomputable abbrev ContinuityOfSlice := @definition_10_1_continuous

def definition_10_1_iterated (a b : R n) (l : List (Fin n)) (f : (R n) → ℝ) :=
  l.foldr (S a b) f
noncomputable abbrev SuccessiveIntegration := @definition_10_1_iterated
local notation "J" => definition_10_1_iterated

def definition_10_1_integral (a b : R n) (f : (R n) → ℝ) :=
  J a b (List.finRange n) f a
noncomputable abbrev CellIntegral := @definition_10_1_integral

theorem definition_10_1_stages (C : ContinuousOn f (Icc a b)) (l : List (Fin n)) :
    ContinuousOn (J a b l f) (Icc a b) := by
  induction l with
  | nil => exact C
  | cons i l ih => exact definition_10_1_continuous ih i
noncomputable abbrev ContinuousIntermediateIntegrals := @definition_10_1_stages

theorem definition_10_1_remaining (l : List (Fin n)) {y : R n}
    (h : ∀ i, i ∉ l → x i = y i) : J a b l f x = J a b l f y := by
  induction l generalizing x y with
  | nil => exact congrArg f (funext fun i => h i (by simp))
  | cons i l ih =>
    apply setIntegral_congr_fun measurableSet_Icc
    intro t _
    apply ih
    intro j hj
    by_cases e : j = i
    · subst j; simp
    simp [update_of_ne e,h j (by simp [e,hj])]
noncomputable abbrev DependenceOnRemainingCoordinates := @definition_10_1_remaining

theorem helper_slice_congr (h : EqOn f g (Icc a b)) (i : Fin n) :
    EqOn (S a b i f) (S a b i g) (Icc a b) :=
  fun _ hx => setIntegral_congr_fun measurableSet_Icc fun _ ht => h (helper_update_cell hx ht)
noncomputable abbrev SliceCongruence := @helper_slice_congr

theorem theorem_10_2_swap (C : ContinuousOn f (Icc a b)) (i j : Fin n) :
    EqOn (S a b i (S a b j f)) (S a b j (S a b i f)) (Icc a b) := by
  by_cases h : i = j
  · subst i; exact fun _ _ => rfl
  intro x hx
  let A := Icc (a i) (b i)
  let B := Icc (a j) (b j)
  let F := fun u v : ℝ => f (update (update x i u) j v)
  have K : ContinuousOn (uncurry F) (A ×ˢ B) := by
    have L : Continuous (fun p : ℝ × ℝ => update (update x i p.1) j p.2) := by fun_prop
    exact C.comp L.continuousOn (fun p hp =>
      helper_update_cell (helper_update_cell hx hp.1) hp.2)
  have I : Integrable (uncurry F) ((volume.restrict A).prod (volume.restrict B)) := by
    rw [Measure.prod_restrict]
    exact K.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  unfold definition_10_1_slice
  simpa only [F,A,B,update_comm h] using integral_integral_swap I
noncomputable abbrev SwapAdjacentIntegrals := @theorem_10_2_swap

theorem theorem_10_2 (C : ContinuousOn f (Icc a b)) {l r : List (Fin n)} (p : l.Perm r) :
    EqOn (J a b l f) (J a b r f) (Icc a b) := by
  induction p with
  | nil => exact fun _ _ => rfl
  | cons i _ ih => exact helper_slice_congr ih i
  | swap i j l => exact theorem_10_2_swap (definition_10_1_stages C l) j i
  | trans _ _ ih jh => exact ih.trans jh
noncomputable abbrev OrderIndependentIntegrals := @theorem_10_2

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter10
