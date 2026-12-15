import Zorich.MathematicalAnalysis1.Chapter06.Substitution

namespace Zorich.MathematicalAnalysis1.Chapter06
noncomputable section
open Set Filter Topology MeasureTheory
variable {a b c d : ℝ} {f φ v : ℝ → ℝ}

private lemma on_rational_windows (g : ℝ → ℝ) :
    ∀ᵐ t ∂volume, ∀ l r : ℚ, Proper g l r → t ∈ Ioo (l:ℝ) r → ContinuousAt g t := by
  refine ae_all_iff.mpr fun l => ae_all_iff.mpr fun r => ?_
  by_cases p : Proper g l r
  · filter_upwards [spread_reg p] with t ht _ h
    exact (ht ⟨h.1,h.2.le⟩).continuousAt (Icc_mem_nhds h.1 h.2)
  exact ae_of_all _ fun _ h => (p h).elim

private lemma regular_window (D : Chapter05.definition_5_7_1 (Icc c d) φ v)
    (V : ContinuousOn v (Icc c d)) {t : ℝ} (ht : t ∈ Ioo c d) (n : v t ≠ 0) :
    ∃ l r : ℚ, t ∈ Ioo (l:ℝ) r ∧ Icc (l:ℝ) r ⊆ Icc c d ∧
      (StrictMonoOn φ (Icc (l:ℝ) r) ∨ StrictAntiOn φ (Icc (l:ℝ) r)) := by
  have N := Icc_mem_nhds ht.1 ht.2
  have h := (V t (Ioo_subset_Icc_self ht)).continuousAt N
  have E : ∀ᶠ u in 𝓝 t, u ∈ Icc c d ∧ 0 < v t * v u :=
    (show ∀ᶠ u in 𝓝 t, u ∈ Icc c d from N).and
      ((h.const_mul (v t)).eventually (lt_mem_nhds (mul_self_pos.mpr n)))
  obtain ⟨δ,hδ,H⟩ := Metric.mem_nhds_iff.mp E
  obtain ⟨l,hl,L⟩ := exists_rat_btwn (show t-δ < t by linarith)
  obtain ⟨r,R,hr⟩ := exists_rat_btwn (show t < t+δ by linarith)
  have K (x : ℝ) (hx : x ∈ Icc (l:ℝ) r) : x ∈ Icc c d ∧ 0 < v t * v x := by
    apply H
    rw [Metric.mem_ball,Real.dist_eq,abs_lt]
    constructor <;> linarith [hx.1,hx.2]
  have C : ContinuousOn φ (Icc (l:ℝ) r) := fun x hx =>
    ((D x (K x hx).1).mono (fun {u} hu => (K u hu).1)).continuousWithinAt
  have P (x) (hx : x ∈ interior (Icc (l:ℝ) r)) : 0 < v t * deriv φ x := by
    have m := K x (interior_subset hx)
    have n' := mem_interior_iff_mem_nhds.mp hx
    rw [((D x m.1).hasDerivAt (mem_of_superset n' fun {u} hu => (K u hu).1)).deriv]
    exact m.2
  refine ⟨l,r,⟨L,R⟩,fun {x} hx => (K x hx).1,?_⟩
  rcases lt_or_gt_of_ne n with h'|h'
  · exact Or.inr (strictAntiOn_of_deriv_neg (convex_Icc _ _) C fun x hx =>
      lt_of_not_ge fun k => (P x hx).not_ge (mul_nonpos_of_nonpos_of_nonneg h'.le k))
  exact Or.inl (strictMonoOn_of_deriv_pos (convex_Icc _ _) C fun x hx =>
    lt_of_not_ge fun k => (P x hx).not_ge (mul_nonpos_of_nonneg_of_nonpos h'.le k))

-- 395:21-23 exercise FoldedSubstitution | Use countably many strict charts off the critical set. Where v vanishes, both accumulated quantities have zero derivative.
theorem exercise_6_3_11 (cd : c < d) (D : Chapter05.definition_5_7_1 (Icc c d) φ v)
    (V : ContinuousOn v (Icc c d)) (M : MapsTo φ (Icc c d) (Icc a b)) (P : Proper f a b) :
    Proper (fun t => f (φ t)*v t) c d ∧
      (∫ x in φ c..φ d, f x) = ∫ t in c..d, f (φ t)*v t := by
  let g (t : ℝ) := f (φ t)*v t
  let F := p380_l77 f a
  let G := p380_l77 g c
  have C : ContinuousOn φ (Icc c d) := fun x hx => (D x hx).continuousWithinAt
  obtain ⟨B,hB⟩ := proposition_6_1_1 P
  have B0 := (abs_nonneg _).trans (hB _ (M (left_mem_Icc.mpr cd.le)))
  have patch {l r : ℝ} (s : Icc l r ⊆ Icc c d) (lr : l < r)
      (m : StrictMonoOn φ (Icc l r) ∨ StrictAntiOn φ (Icc l r)) :
      Proper g l r ∧ (∫ x in φ l..φ r, f x) = ∫ t in l..r, g t := by
    have L := left_mem_Icc.mpr lr.le
    have R := right_mem_Icc.mpr lr.le
    have u : φ l ≠ φ r := m.elim (fun h => (h L R lr).ne) (fun h => (h L R lr).ne')
    have j := M (s L)
    have k := M (s R)
    exact theorem_6_3_3 lr (fun t ht => (D t (s ht)).mono s) (V.mono s) m
      (proposition_6_1_4_d P (le_min j.1 k.1) (max_le j.2 k.2) (min_lt_max.mpr u))
  have critical (t) (ht : t ∈ Icc c d) (z : v t = 0) :
      ContinuousWithinAt g (Icc c d) t := by
    change Tendsto g _ (𝓝 (g t))
    have H := ((V t ht).tendsto.abs.const_mul B)
    rw [show g t = 0 by simp [g,z]]
    apply squeeze_zero_norm' _ (show Tendsto (fun x => B*|v x|) _ (𝓝 0) by simpa [z] using H)
    filter_upwards [self_mem_nhdsWithin] with u hu
    simp only [Real.norm_eq_abs,g,abs_mul]
    exact mul_le_mul_of_nonneg_right (hB _ (M hu)) (abs_nonneg _)
  have Q : Proper g c d := by
    obtain ⟨K,hK⟩ := isCompact_Icc.exists_bound_of_continuousOn V
    apply (theorem_6_1 cd).mpr
    refine ⟨⟨B*K,fun t ht => ?_⟩,?_⟩
    · simp only [g,abs_mul]
      exact mul_le_mul (hB _ (M ht)) (by simpa using hK t ht) (abs_nonneg _) B0
    filter_upwards [on_rational_windows g,Measure.ae_ne volume d] with t h n ht
    by_cases z : v t = 0
    · exact critical t (Ioc_subset_Icc_self ht) z
    obtain ⟨l,r,H,s,m⟩ := regular_window D V ⟨ht.1,ht.2.lt_of_ne n⟩ z
    exact (h l r (patch s (H.1.trans H.2) m).1 H).continuousWithinAt
  refine ⟨Q,?_⟩
  have H : ∀ t ∈ Ioo c d, HasDerivAt (fun u => F (φ u)-G u) 0 t := by
    intro t ht
    have ht' := Ioo_subset_Icc_self ht
    have N := Icc_mem_nhds ht.1 ht.2
    by_cases z : v t = 0
    · have A : HasDerivAt (F ∘ φ) 0 t := by
        have L := (hasDerivAt_iff_tendsto_slope.mp ((D t ht').hasDerivAt N)).abs.const_mul B
        rw [z,abs_zero,mul_zero] at L
        apply hasDerivAt_iff_tendsto_slope.mpr
        apply squeeze_zero_norm' _ L
        filter_upwards [mem_nhdsWithin_of_mem_nhds N] with u hu
        simp only [Real.norm_eq_abs,slope_def_field,Function.comp_apply,abs_div,← mul_div_assoc]
        exact div_le_div_of_nonneg_right (p376_l25 P hB (M ht') (M hu)) (abs_nonneg _)
      have U := (lemma_6_3_1 Q ht' (critical t ht' z)).hasDerivAt N
      simpa [Function.comp_def,Pi.sub_def,G,g,z] using A.sub U
    obtain ⟨l,r,J,s,m⟩ := regular_window D V ht z
    apply (hasDerivAt_const t (F (φ l)-G l)).congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds J.1 J.2] with u hu
    have S : Icc (l:ℝ) u ⊆ Icc l r := Icc_subset_Icc_right hu.2.le
    have L := s (left_mem_Icc.mpr (hu.1.trans hu.2).le)
    have U := s (Ioo_subset_Icc_self hu)
    have E := (patch (S.trans s) hu.1 (m.imp (·.mono S) (·.mono S))).2
    dsimp [F,G,p380_l77]
    linarith [p372_l06 P a (left_mem_Icc.mpr P.1.le) _ (M L) _ (M U),
      p372_l06 Q c (left_mem_Icc.mpr cd.le) _ L _ U]
  have A := (lemma_6_2_3 P).comp C M
  have E := (Chapter05.corollary_5_3_2 (A.sub (lemma_6_2_3 Q))).mp H c
    (left_mem_Icc.mpr cd.le) d (right_mem_Icc.mpr cd.le)
  simp only [Pi.sub_apply,Function.comp_apply,p380_l77,intervalIntegral.integral_same] at E
  change (∫ x in φ c..φ d, f x) = ∫ t in c..d, g t
  linarith [p372_l06 P a (left_mem_Icc.mpr P.1.le) _ (M (left_mem_Icc.mpr cd.le))
    _ (M (right_mem_Icc.mpr cd.le))]

abbrev FoldedSubstitution := @exercise_6_3_11
end
end Zorich.MathematicalAnalysis1.Chapter06
