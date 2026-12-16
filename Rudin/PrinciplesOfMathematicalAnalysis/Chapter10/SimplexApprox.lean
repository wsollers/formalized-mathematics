import Rudin.PrinciplesOfMathematicalAnalysis.Chapter10.Cutoff

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter10
open Filter Topology Set
noncomputable section

open MeasureTheory Function
local notation "R" n:max => Fin n → ℝ
variable {n : ℕ} {a b x : R n} {f g : (R n) → ℝ}

local notation "S" => definition_10_1_slice
local notation "J" => definition_10_1_iterated
open Finset

local notation "Q" n:max => example_10_4_simplex n
local notation "I" n:max => Set.Icc (0:R n) 1

local notation "W" => example_10_4_weight
local notation "Z" f:max => Set.indicator (example_10_4_simplex _) f
variable {M δ : ℝ}

theorem helper_simplex_slice (C : ContinuousOn f (Q n)) (i : Fin n) (x : R n) :
    IntegrableOn (fun t => (Z f) (update x i t)) (Set.Icc (0:ℝ) 1) := by
  let u := fun t : ℝ => update x i t
  have d : Continuous u := by unfold u; fun_prop
  have K : IsCompact (Set.Icc (0:ℝ) 1 ∩ u ⁻¹' Q n) :=
    isCompact_Icc.inter_right (example_10_4_closed.preimage d)
  have L : ContinuousOn (f ∘ u) (Set.Icc (0:ℝ) 1 ∩ u ⁻¹' Q n) :=
    C.comp d.continuousOn (fun _ h => h.2)
  have H : Integrable (Set.indicator (u ⁻¹' Q n) (f ∘ u))
      (volume.restrict (Set.Icc (0:ℝ) 1)) := by
    rw [integrable_indicator_iff (example_10_4_closed.preimage d).measurableSet,
      IntegrableOn,Measure.restrict_restrict (example_10_4_closed.preimage d).measurableSet,
      Set.inter_comm]
    exact L.integrableOn_compact K
  have eq : (fun t => (Z f) (update x i t)) = Set.indicator (u ⁻¹' Q n) (f ∘ u) := by
    funext t
    by_cases h : u t ∈ Q n <;> simp [u] at h ⊢ <;> simp [h]
  rw [eq]
  exact H
noncomputable abbrev IntegrabilityOfSimplexSlices := @helper_simplex_slice

theorem helper_cutoff_error (B : ∀ y ∈ Q n, ‖f y‖ ≤ M) (m : 0 ≤ M) (x : R n) :
    ‖W δ f x - (Z f) x‖ ≤ M := by
  by_cases q : x ∈ Q n
  · have h : example_10_4_cutoff δ (∑ i, x i) ∈ Set.Icc (0:ℝ) 1 :=
      ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩
    rw [example_10_4_weight,Set.indicator_of_mem q,← sub_one_mul,norm_mul,Real.norm_eq_abs]
    apply le_trans _ (B x q)
    exact mul_le_of_le_one_left (norm_nonneg _) (abs_le.mpr ⟨by linarith [h.1],by linarith [h.2]⟩)
  simpa [example_10_4_weight,q] using m
noncomputable abbrev BoundedCutoffError := @helper_cutoff_error

theorem example_10_4_bound (C : ContinuousOn f (Q n)) (B : ∀ y ∈ Q n, ‖f y‖ ≤ M)
    (m : 0 ≤ M) (hδ : 0 < δ) (i : Fin n) (hx : x ∈ I n) :
    ‖S 0 1 i (W δ f) x - S 0 1 i (Z f) x‖ ≤ δ*M := by
  let a := 1-δ-∑ j ∈ Finset.univ.erase i, x j
  let b := 1-∑ j ∈ Finset.univ.erase i, x j
  let μ := volume.restrict (Set.Icc (0:ℝ) 1)
  let d := fun t : ℝ => W δ f (update x i t) - (Z f) (update x i t)
  have e : ∀ t, t ∉ Set.Ioc a b → d t = 0 :=
    fun t ht => sub_eq_zero.mpr (Classical.byContradiction fun ne =>
      ht (example_10_4_strip hδ i x t ne))
  unfold definition_10_1_slice
  rw [← integral_sub (definition_10_1_integrable (example_10_4_continuous C δ) hx i)
    (helper_simplex_slice C i x)]
  change ‖∫ t, d t ∂μ‖ ≤ δ*M
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero e, mul_comm δ]
  apply (norm_setIntegral_le_of_norm_le_const (measure_lt_top μ _)
    (fun t _ => helper_cutoff_error B m (update x i t))).trans
  apply mul_le_mul_of_nonneg_left _ m
  have k : μ.real (Set.Ioc a b) ≤ volume.real (Set.Ioc a b) :=
    ENNReal.toReal_mono (ne_of_lt ((measure_mono Set.Ioc_subset_Icc_self).trans_lt
      isCompact_Icc.measure_lt_top)) (Measure.restrict_le_self _)
  rw [Real.volume_real_Ioc_of_le (by unfold a b; linarith : a ≤ b)] at k
  exact k.trans (by unfold a b; linarith)
noncomputable abbrev SimplexSliceError := @example_10_4_bound

theorem example_10_4_limit (C : ContinuousOn f (Q n)) (i : Fin n) :
    ContinuousOn (S 0 1 i (Z f)) (I n) := by
  obtain ⟨M,hM⟩ := example_10_4_compact.exists_bound_of_continuousOn C
  have H : TendstoUniformlyOn (fun δ => S 0 1 i (W δ f)) (S 0 1 i (Z f))
      (𝓝[>] (0:ℝ)) (I n) := by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    have L : Tendsto (fun t : ℝ => t*max M 0) (𝓝[>] 0) (𝓝 0) := by
      simpa using ((continuous_id.tendsto (0:ℝ)).mul_const (max M 0)).mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi 0))
    filter_upwards [self_mem_nhdsWithin,L.eventually (gt_mem_nhds hε)] with δ hδ hd
    intro x hx
    rw [dist_comm,dist_eq_norm]
    exact (example_10_4_bound C (fun y hy => (hM y hy).trans (le_max_left _ _))
      (le_max_right _ _) hδ i hx).trans_lt hd
  exact H.continuousOn (Eventually.of_forall fun δ =>
    definition_10_1_continuous (example_10_4_continuous C δ) i).frequently
noncomputable abbrev SimplexSliceContinuity := @example_10_4_limit

theorem helper_slice_tail (C : ContinuousOn f (Q n)) {l : List (Fin n)} (hl : l ≠ []) :
    ContinuousOn (J 0 1 l (Z f)) (I n) := by
  induction l with
  | nil => contradiction
  | cons i l ih =>
    by_cases h : l = []
    · subst l; exact example_10_4_limit C i
    exact definition_10_1_continuous (ih h) _
noncomputable abbrev ContinuityAfterFirstIntegration := @helper_slice_tail

theorem example_10_4_error (C : ContinuousOn f (Q n)) (B : ∀ y ∈ Q n, ‖f y‖ ≤ M)
    (m : 0 ≤ M) (hδ : 0 < δ) {l : List (Fin n)} (hl : l ≠ []) (hx : x ∈ I n) :
    ‖J 0 1 l (W δ f) x - J 0 1 l (Z f) x‖ ≤ δ*M := by
  induction l generalizing x with
  | nil => contradiction
  | cons i l ih =>
    by_cases h : l = []
    · subst l; exact example_10_4_bound C B m hδ i hx
    change ‖S 0 1 i (J 0 1 l (W δ f)) x - S 0 1 i (J 0 1 l (Z f)) x‖ ≤ _
    have U := definition_10_1_stages (example_10_4_continuous C δ) l
    have V := helper_slice_tail C h
    unfold definition_10_1_slice
    rw [← integral_sub (definition_10_1_integrable U hx i) (definition_10_1_integrable V hx i)]
    have H := norm_setIntegral_le_of_norm_le_const (μ := volume)
      (f := fun t => J 0 1 l (W δ f) (update x i t) - J 0 1 l (Z f) (update x i t))
      (isCompact_Icc.measure_lt_top (K := Set.Icc (0:ℝ) 1)) (fun t ht => ih h (helper_update_cell hx ht))
    simpa [Real.volume_real_Icc] using! H
noncomputable abbrev FullSimplexError := @example_10_4_error

theorem example_10_4_order (C : ContinuousOn f (Q n)) {l r : List (Fin n)}
    (p : l.Perm r) (hx : x ∈ I n) : J 0 1 l (Z f) x = J 0 1 r (Z f) x := by
  by_cases hl : l = []
  · subst l; rw [List.Perm.nil_eq p]
  have hr : r ≠ [] := by rintro rfl; exact hl (List.Perm.nil_eq p.symm).symm
  obtain ⟨M,hM⟩ := example_10_4_compact.exists_bound_of_continuousOn C
  have L (t : List (Fin n)) (ht : t ≠ []) :
      Tendsto (fun δ => J 0 1 t (W δ f) x) (𝓝[>] 0) (𝓝 (J 0 1 t (Z f) x)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
      _ (show Tendsto (fun δ : ℝ => δ*max M 0) (𝓝[>] 0) (𝓝 0) by
        simpa using ((continuous_id.tendsto (0:ℝ)).mul_const (max M 0)).mono_left
          (nhdsWithin_le_nhds (s := Set.Ioi 0)))
    filter_upwards [self_mem_nhdsWithin] with δ hd
    exact example_10_4_error C (fun y hy => (hM y hy).trans (le_max_left _ _))
      (le_max_right _ _) hd ht hx
  exact tendsto_nhds_unique ((L l hl).congr (fun δ =>
    theorem_10_2 (example_10_4_continuous C δ) p hx)) (L r hr)
noncomputable abbrev SimplexIntegralIndependence := @example_10_4_order

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter10
