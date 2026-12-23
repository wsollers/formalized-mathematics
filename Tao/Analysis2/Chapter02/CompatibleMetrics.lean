import Tao.Analysis2.Chapter02.UniformContinuity
import Tao.Analysis2.Chapter02.TopologicalMaps

/-! PDF 50 lines 17–19, 26–27. Open sets alone do not determine
the metric notions of Cauchy sequence, completeness, boundedness
or uniform continuity. -/

namespace Tao.Analysis2.Chapter02

noncomputable section

open Chapter01 Set Filter Topology

def compress (x : ℝ) : ℝ := x / (1 + |x|)
def expand (x : ℝ) : ℝ := x / (1 - |x|)
def compressedDistance (x y : ℝ) : ℝ := RealDistance (compress x) (compress y)

theorem compress_bound (x : ℝ) : |compress x| < 1 := by
  rw [compress, abs_div, abs_of_pos (show 0 < 1 + |x| by positivity)]
  exact (div_lt_one (by positivity)).mpr (by linarith)

theorem expand_compress (x : ℝ) : expand (compress x) = x := by
  have h := (sub_pos.mpr (compress_bound x)).ne'
  rw [expand, div_eq_iff h, compress, abs_div, abs_of_pos (show 0 < 1 + |x| by positivity)]
  have hp : 0 < 1 + |x| := by positivity
  field_simp
  ring

theorem compressedMetric : MetricLaws compressedDistance :=
  pullbackLaws example_1_1_4 compress (Function.LeftInverse.injective expand_compress)

theorem sameOpenSets (U : Set ℝ) :
    OpenIn compressedDistance U ↔ OpenIn RealDistance U := by
  have hc : ContinuousIn RealDistance RealDistance compress := continuousBridge.mpr
    (continuous_id.div (continuous_const.add continuous_id.abs)
      (fun x => (show 0 < 1 + |x| by positivity).ne'))
  have he (x : ℝ) : ContinuousAtIn RealDistance RealDistance expand (compress x) :=
    continuousAtBridge.mpr (continuousAt_id.div
      (continuousAt_const.sub continuousAt_id.abs) (sub_pos.mpr (compress_bound x)).ne')
  constructor
  · intro ho
    have h : ContinuousIn RealDistance compressedDistance id := hc
    exact (theorem_2_1_5 example_1_1_4 compressedMetric id).2.1.mp h U ho
  · intro ho
    have h : ContinuousIn compressedDistance RealDistance id := by
      intro x ε hε
      obtain ⟨δ, hδ, hb⟩ := he x ε hε
      refine ⟨δ, hδ, fun y hy => ?_⟩
      simpa only [expand_compress, id_eq] using hb (compress y) hy
    exact (theorem_2_1_5 compressedMetric example_1_1_4 id).2.1.mp h U ho

theorem compressedNatLimit :
    ConvergesIn RealDistance 0 (fun n : ℕ => compress n) 1 := by
  have he (n : ℕ) : compress n = 1 - 1 / ((n : ℝ) + 1) := by
    rw [compress, abs_of_nonneg (Nat.cast_nonneg _), add_comm 1]
    field_simp
    ring
  simp_rw [he]
  apply convergenceBridge.mpr
  simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_sub 1

theorem uncompressedNatNotCauchy : ¬ CauchyIn RealDistance (fun n : ℕ => (n : ℝ)) := by
  intro h
  obtain ⟨N, hb⟩ := h 1 zero_lt_one
  have ht := hb (N + 1) (by omega) N le_rfl
  norm_num [RealDistance, p016_l14] at ht

theorem p050_l17 :
    MetricLaws compressedDistance ∧ (∀ U, OpenIn compressedDistance U ↔ OpenIn RealDistance U) ∧
    CauchyIn compressedDistance (fun n : ℕ => (n : ℝ)) ∧
    ¬ CauchyIn RealDistance (fun n : ℕ => (n : ℝ)) ∧
    ¬ CompleteIn compressedDistance ∧ CompleteIn RealDistance ∧
    BoundedIn compressedDistance univ ∧ ¬ BoundedIn RealDistance univ := by
  have hc : CauchyIn compressedDistance (fun n : ℕ => (n : ℝ)) :=
    show CauchyIn RealDistance (fun n : ℕ => compress n) from
      lemma_1_4_7 example_1_1_4 compressedNatLimit
  refine ⟨compressedMetric, sameOpenSets, hc, uncompressedNatNotCauchy, ?_,
    example_1_4_11.1, ?_, ?_⟩
  · intro h
    obtain ⟨x, hx⟩ := h _ hc
    have he := proposition_1_1_20 example_1_1_4 compressedNatLimit
      (show ConvergesIn RealDistance 0 (fun n : ℕ => compress n) (compress x) from hx)
    exact (compress_bound x).not_ge (he.trans_le (le_abs_self _))
  · intro x
    refine ⟨2, by norm_num, fun y _ => ?_⟩
    change |compress y - compress x| < 2
    rw [sub_eq_add_neg]
    apply (abs_add_le _ _).trans_lt
    rw [abs_neg]
    linarith [compress_bound y, compress_bound x]
  · intro h
    obtain ⟨r, hr, hb⟩ := h 0
    have ht : |r - 0| < r := hb (mem_univ r)
    simp [abs_of_pos hr] at ht

abbrev MetricDependence := p050_l17

theorem p050_l26 :
    UniformIn RealDistance RealDistance id ∧ ¬ UniformIn compressedDistance RealDistance id := by
  refine ⟨fun ε hε => ⟨ε, hε, fun _ _ h => h⟩, fun h => uncompressedNatNotCauchy ?_⟩
  intro ε hε
  obtain ⟨δ, hδ, hmap⟩ := h ε hε
  obtain ⟨N, hN⟩ := p050_l17.2.2.1 δ hδ
  exact ⟨N, fun j hj k hk => hmap _ _ (hN j hj k hk)⟩

abbrev UniformityDependsOnMetric := p050_l26

end

end Tao.Analysis2.Chapter02
