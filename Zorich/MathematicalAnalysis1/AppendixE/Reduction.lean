import Zorich.MathematicalAnalysis1.AppendixE.Mass
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.FiniteDimension

namespace Zorich.MathematicalAnalysis1.AppendixE
noncomputable section
open Chapter06 ExaminationTopics Set Filter Topology MeasureTheory

variable {a b : ℝ} {f g D : ℝ → ℝ}

theorem equation_e_2 (hf : Proper f a b) (hD : ContinuousOn D (Icc a b))
    (dg : ∀ x ∈ Icc a b, HasDerivWithinAt g (D x) (Icc a b) x) :
    Proper (f * D) a b ∧ topic_2_1_9 f g a b (∫ x in a..b, f x * D x) := by
  have h := corollary_6_1_1 hf.1 hD
  exact ⟨proposition_6_1_4_e hf h, topic_2_1_9_reduction hf h
    (fun x hx => (dg x hx).continuousWithinAt)
    (fun x hx => (dg x (Ioo_subset_Icc_self hx)).hasDerivAt (Icc_mem_nhds hx.1 hx.2))⟩
abbrev SmoothIntegratorReduction := @equation_e_2

theorem p600_l36 (dg : ∀ x ∈ Icc a b, HasDerivWithinAt g (D x) (Icc a b) x)
    (q : Tagged a b) (f : ℝ → ℝ) :
    ∃ z : ℕ → ℝ, (∀ i < q.p.n, z i ∈ Ioo (q.p.x i) (q.p.x (i+1))) ∧
      weightedSum f g q = definition_6_1_3 (f * D) q +
        ∑ i ∈ Finset.range q.p.n, f (q.t i) * (D (z i) - D (q.t i)) * dx q.p i := by
  have sample (i : ℕ) (hi : i < q.p.n) :
      ∃ t ∈ Ioo (q.p.x i) (q.p.x (i+1)),
        g (q.p.x (i+1)) - g (q.p.x i) = D t * dx q.p i := by
    obtain ⟨x,hx,e⟩ := exists_hasDerivAt_eq_slope g D (q.p.inc i hi)
      (fun t ht => ((dg t (inside q.p hi ht)).mono (inside q.p hi)).continuousWithinAt)
      (fun t ht => ((dg t (inside q.p hi (Ioo_subset_Icc_self ht))).mono
        (inside q.p hi)).hasDerivAt (Icc_mem_nhds ht.1 ht.2))
    exact ⟨x,hx,((eq_div_iff (width_pos q.p hi).ne').mp e).symm⟩
  choose! z hz e using sample
  refine ⟨z,hz,?_⟩
  rw [weightedSum, definition_6_1_3, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  rw [e i (Finset.mem_range.mp hi), Pi.mul_apply]; ring
abbrev SeparateMeanValueTags := @p600_l36

theorem p600_l67 (hf : Proper f a b) (hD : ContinuousOn D (Icc a b))
    (dg : ∀ x ∈ Icc a b, HasDerivWithinAt g (D x) (Icc a b) x) :
    Tendsto (fun q => weightedSum f g q - definition_6_1_3 (f * D) q)
      (FineFilter a b) (𝓝 0) := by
  obtain ⟨p,_,h⟩ := equation_e_2 hf hD dg
  simpa only [Pi.mul_def, sub_self] using h.sub (p354_l23.mp (bridge p).2)
abbrev VanishingTagDiscrepancy := @p600_l67

variable {V W U : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup U] [NormedSpace ℝ U]

private theorem transport (L : V →L[ℝ] W) {v : ℝ → V} {I : V} (h : p360_l18 v a b I) :
    p360_l18 (fun t => L (v t)) a b (L I) := by
  unfold p360_l18 at h ⊢
  simpa [Function.comp_def, map_sum, map_smul] using (L.continuous.tendsto I).comp h

private theorem mapsRegular (L : V →L[ℝ] W) (w : ℝ → V)
    (h : (∃ C : ℝ, ∀ x ∈ Icc a b, ‖w x‖ ≤ C) ∧
      ∀ᵐ x ∂volume, x ∈ Ioc a b → ContinuousWithinAt w (Icc a b) x) :
    (∃ C : ℝ, ∀ x ∈ Icc a b, ‖L (w x)‖ ≤ C) ∧
      ∀ᵐ x ∂volume, x ∈ Ioc a b → ContinuousWithinAt (fun t => L (w t)) (Icc a b) x := by
  obtain ⟨⟨C,k⟩,u⟩ := h
  refine ⟨⟨‖L‖ * C, fun x hx => (L.le_opNorm _).trans
    (mul_le_mul_of_nonneg_left (k x hx) (norm_nonneg _))⟩, ?_⟩
  filter_upwards [u] with x hx using fun t => L.continuous.continuousAt.comp_continuousWithinAt (hx t)

private theorem finiteTest [FiniteDimensional ℝ V] (hab : a < b) (v : ℝ → V) :
    (∃ I, p360_l18 v a b I) ↔ (∃ C : ℝ, ∀ x ∈ Icc a b, ‖v x‖ ≤ C) ∧
      ∀ᵐ x ∂volume, x ∈ Ioc a b → ContinuousWithinAt v (Icc a b) x := by
  let E := (Module.finBasis ℝ V).equivFunL
  have T := exercise_6_1_6_d (fun x => E (v x)) hab
  constructor
  · rintro ⟨I,hI⟩
    simpa using mapsRegular E.symm.toContinuousLinearMap (fun x => E (v x))
      (T.mp ⟨E I,transport E.toContinuousLinearMap hI⟩)
  intro h
  obtain ⟨I,hI⟩ := T.mpr (mapsRegular E.toContinuousLinearMap v h)
  exact ⟨E.symm I, by simpa using transport E.symm.toContinuousLinearMap hI⟩

private theorem vectorError (B : V →L[ℝ] W →L[ℝ] U) (f : ℝ → V) (g D : ℝ → W)
    (dg : ∀ x ∈ Icc a b, HasDerivWithinAt g (D x) (Icc a b) x)
    {C η δ : ℝ} (bound : ∀ x ∈ Icc a b, ‖f x‖ ≤ C)
    (osc : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, dist x y < δ → dist (D x) (D y) < η)
    (q : Tagged a b) (fine : Mesh q.p < δ) :
    ‖p599_l92 B f g q - ∑ i ∈ Finset.range q.p.n,
      dx q.p i • B (f (q.t i)) (D (q.t i))‖ ≤ ‖B‖ * C * η * (b-a) := by
  rw [p599_l92, ← Finset.sum_sub_distrib, ← widths q.p, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
  intro i hi
  have r := Finset.mem_range.mp hi
  have tag := q.mem i r
  have sub := inside q.p r
  let v := D (q.t i)
  have H (x) (hx : x ∈ cell q.p i) :
      HasDerivWithinAt (fun t => g t - t • v) (D x - v) (cell q.p i) x := by
    simpa [Pi.sub_def] using ((dg x (sub hx)).mono sub).sub
      (((hasDerivAt_id' x).smul_const v).hasDerivWithinAt (s := cell q.p i))
  have K (x) (hx : x ∈ Ico (q.p.x i) (q.p.x (i+1))) : ‖D x - v‖ ≤ η := by
    rw [← dist_eq_norm]
    refine le_of_lt (osc x (sub (Ico_subset_Icc_self hx)) _ (sub tag) ?_)
    refine lt_of_le_of_lt ?_ ((width_le q.p r).trans_lt fine)
    rw [Real.dist_eq, abs_le]; unfold dx
    constructor <;> linarith [tag.1,tag.2,hx.1,hx.2]
  have E := norm_image_sub_le_of_norm_deriv_le_segment' (f' := fun x => D x - v) H K _
    (right_mem_Icc.mpr (q.p.inc i r).le)
  have A : ‖g (q.p.x (i+1)) - g (q.p.x i) - dx q.p i • v‖ ≤ η * dx q.p i := by
    unfold dx; rw [sub_smul, sub_sub_sub_comm]; exact E
  rw [← (B (f (q.t i))).map_smul, ← (B (f (q.t i))).map_sub, mul_assoc (‖B‖ * C)]
  exact B.le_of_opNorm₂_le_of_le le_rfl (bound _ (sub tag)) A

theorem problem_e_2_1 [FiniteDimensional ℝ V] [FiniteDimensional ℝ U]
    (B : V →L[ℝ] W →L[ℝ] U) (f : ℝ → V) (g D : ℝ → W) (hab : a < b)
    (hf : ∃ I, p360_l18 f a b I) (hD : ContinuousOn D (Icc a b))
    (dg : ∀ x ∈ Icc a b, HasDerivWithinAt g (D x) (Icc a b) x) :
    ∃ J, p360_l18 (fun t => B (f t) (D t)) a b J ∧ equation_e_1 B f g a b J := by
  obtain ⟨⟨C,k⟩,u⟩ := (finiteTest hab f).mp hf
  obtain ⟨M,m⟩ := isCompact_Icc.exists_bound_of_continuousOn hD
  obtain ⟨J,hJ⟩ := (finiteTest hab (fun t => B (f t) (D t))).mpr (by
    refine ⟨⟨‖B‖ * C * M, fun x hx => B.le_of_opNorm₂_le_of_le le_rfl (k x hx) (m x hx)⟩, ?_⟩
    filter_upwards [u] with x hx
    intro t
    exact (B.continuous.continuousAt.comp_continuousWithinAt (hx t)).clm_apply (hD x (Ioc_subset_Icc_self t)))
  refine ⟨J,hJ,hab,Metric.tendsto_nhds.mpr fun ε he => ?_⟩
  have C0 := (norm_nonneg _).trans (k a (left_mem_Icc.mpr hab.le))
  let A := ‖B‖ * C * (b-a)
  have A0 : 0 ≤ A := mul_nonneg (by positivity) (sub_nonneg.mpr hab.le)
  let η := (ε/2) / (A+1)
  have pos : 0 < η := by unfold η; positivity
  obtain ⟨δ,d,H⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hD) η pos
  have fine : ∀ᶠ q in FineFilter a b, Mesh q.p < δ :=
    fine_basis.eventually_iff.mpr ⟨δ,d,fun _ h => h⟩
  unfold p360_l18 at hJ
  filter_upwards [fine,Metric.tendsto_nhds.mp hJ _ (half_pos he)] with q hq h
  apply (dist_triangle _ (∑ i ∈ Finset.range q.p.n, dx q.p i • B (f (q.t i)) (D (q.t i))) _).trans_lt
  refine (add_lt_add ?_ h).trans_eq (add_halves ε)
  rw [dist_eq_norm]
  refine (vectorError B f g D dg k H q hq).trans_lt ?_
  calc
    _ = A * η := by unfold A; ring
    _ < (A+1) * η := by nlinarith
    _ = ε / 2 := mul_div_cancel₀ _ (by positivity)
abbrev VectorStieltjesByFiniteIncrements := @problem_e_2_1

end
end Zorich.MathematicalAnalysis1.AppendixE
