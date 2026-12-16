import Rudin.PrinciplesOfMathematicalAnalysis.Chapter10.Cells

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter10
open Filter Topology Set
noncomputable section

open MeasureTheory Function
local notation "R" n:max => Fin n → ℝ
variable {n : ℕ} {a b x : R n} {f g : (R n) → ℝ}

local notation "S" => definition_10_1_slice
local notation "J" => definition_10_1_iterated
open Finset

theorem theorem_10_2_product (a b : R n) (h : Fin n → ℝ → ℝ)
    (l : List (Fin n)) (hl : l.Nodup) (x : R n) :
    J a b l (fun z => ∏ i, h i (z i)) x =
      ∏ i, if i ∈ l then ∫ t in Icc (a i) (b i), h i t else h i (x i) := by
  induction l generalizing x with
  | nil => simp [definition_10_1_iterated]
  | cons i l ih =>
    obtain ⟨hi,hd⟩ := List.nodup_cons.mp hl
    let p := fun j => if j ∈ l then ∫ t in Icc (a j) (b j), h j t else h j (x j)
    let c := ∏ j ∈ univ.erase i, p j
    have H (u : ℝ) : J a b l (fun z => ∏ j, h j (z j)) (update x i u) = h i u * c := by
      rw [ih hd,← mul_prod_erase _ _ (mem_univ i)]
      simp only [if_neg hi,update_self]
      congr 1
      apply prod_congr rfl
      intro j hj
      simp only [p,update_of_ne (mem_erase.mp hj).1]
    change (∫ u in Icc (a i) (b i), J a b l _ (update x i u)) = _
    simp_rw [H]
    rw [integral_mul_const,← mul_prod_erase _ _ (mem_univ i)]
    simp only [List.mem_cons, true_or, if_true]
    congr 1
    apply prod_congr rfl
    intro j hj
    simp [p,(mem_erase.mp hj).1]
noncomputable abbrev ProductCellIntegral := @theorem_10_2_product

theorem theorem_10_2_factors (a b : R n) (h : Fin n → ℝ → ℝ)
    (l : List (Fin n)) (hl : l.Perm (List.finRange n)) (x : R n) :
    J a b l (fun z => ∏ i, h i (z i)) x =
      ∏ i, ∫ t in Icc (a i) (b i), h i t := by
  rw [theorem_10_2_product a b h l (hl.nodup_iff.mpr (List.nodup_finRange n))]
  exact prod_congr rfl fun i _ => if_pos (hl.mem_iff.mpr (List.mem_finRange i))
noncomputable abbrev SeparatedFactors := @theorem_10_2_factors

def theorem_10_2_volume (a b : R n) := ∏ i, (b i - a i)
noncomputable abbrev CellVolume := @theorem_10_2_volume

theorem helper_integral_bound (l : List (Fin n)) (hab : a ≤ b) {M : ℝ}
    (h : ∀ y ∈ Icc a b, ‖f y‖ ≤ M) (hx : x ∈ Icc a b) :
    ‖J a b l f x‖ ≤ M * (l.map (fun i => b i - a i)).prod := by
  induction l generalizing x with
  | nil => simpa [definition_10_1_iterated] using h x hx
  | cons i l ih =>
    have k := norm_setIntegral_le_of_norm_le_const (μ := volume)
      (f := fun t => J a b l f (update x i t))
      (isCompact_Icc.measure_lt_top (μ := volume) (K := Set.Icc (a i) (b i)))
      (fun _ ht => ih (helper_update_cell hx ht))
    rw [Real.volume_real_Icc_of_le (hab i),mul_assoc,mul_comm _ (b i - a i)] at k
    simpa only [List.map_cons,List.prod_cons] using! k
noncomputable abbrev PartialVolumeBound := @helper_integral_bound

theorem theorem_10_2_bound (hab : a ≤ b) {M : ℝ} (h : ∀ y ∈ Icc a b, ‖f y‖ ≤ M)
    (l : List (Fin n)) (hl : l.Perm (List.finRange n)) (hx : x ∈ Icc a b) :
    ‖J a b l f x‖ ≤ M * theorem_10_2_volume a b := by
  have H := helper_integral_bound l hab h hx
  rw [(hl.map _).prod_eq] at H
  rw [← List.ofFn_eq_map,Fin.prod_ofFn] at H
  exact H
noncomputable abbrev CellVolumeBound := @theorem_10_2_bound

theorem theorem_10_2_sub (C : ContinuousOn f (Set.Icc a b)) (D : ContinuousOn g (Set.Icc a b))
    (l : List (Fin n)) (hx : x ∈ Set.Icc a b) : J a b l (f-g) x = J a b l f x - J a b l g x := by
  induction l generalizing x with
  | nil => rfl
  | cons i l ih =>
    have H := definition_10_1_integrable (definition_10_1_stages C l) hx i
    have K := definition_10_1_integrable (definition_10_1_stages D l) hx i
    change S a b i (J a b l (f-g)) x = S a b i (J a b l f) x - S a b i (J a b l g) x
    unfold definition_10_1_slice
    rw [← integral_sub H K]
    exact setIntegral_congr_fun measurableSet_Icc fun t ht => ih (helper_update_cell hx ht)
noncomputable abbrev CellIntegralDifference := @theorem_10_2_sub

theorem theorem_10_2_estimate (C : ContinuousOn f (Set.Icc a b)) (D : ContinuousOn g (Set.Icc a b))
    (hab : a ≤ b) {ε M : ℝ} (h : ∀ y ∈ Set.Icc a b, ‖f y - g y‖ ≤ M)
    (e : M * theorem_10_2_volume a b < ε)
    {l r : List (Fin n)} (hl : l.Perm (List.finRange n)) (hr : r.Perm (List.finRange n))
    (E : J a b l g a = J a b r g a) :
    ‖J a b l f a - J a b r f a‖ < 2 * ε := by
  have bound (t : List (Fin n)) (ht : t.Perm (List.finRange n)) :
      ‖J a b t f a - J a b t g a‖ < ε := by
    rw [← theorem_10_2_sub C D t (Set.left_mem_Icc.mpr hab)]
    exact (theorem_10_2_bound (f := f-g) hab h t ht (Set.left_mem_Icc.mpr hab)).trans_lt e
  have H := norm_sub_le (J a b l f a - J a b l g a) (J a b r f a - J a b r g a)
  have k := bound l hl
  rw [E,sub_sub_sub_cancel_right] at H
  rw [E] at k
  linarith [bound r hr]
noncomputable abbrev TwoOrderEstimate := @theorem_10_2_estimate

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter10
