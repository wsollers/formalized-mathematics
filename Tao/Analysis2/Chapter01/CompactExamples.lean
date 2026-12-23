import Tao.Analysis2.Chapter01.TotalBoundedness
import Tao.Analysis2.Chapter01.RelativeTopology
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Exercises 1.5.4–5 and 1.5.13–14 (PDF 36–37). -/

namespace Tao.Analysis2.Chapter01

noncomputable section

open Filter Set Topology

theorem exercise_1_5_4 :
    ∃ (f : ℝ → ℝ) (V : Set ℝ), Continuous f ∧ OpenIn RealDistance V ∧
      ¬ OpenIn RealDistance (f '' V) := by
  refine ⟨fun _ => 1, univ, continuous_const, (remark_1_2_14 example_1_1_4).2.1.2.1, ?_⟩
  simpa using p028_l05.1

abbrev OpenImageFailure := exercise_1_5_4

theorem exercise_1_5_5 :
    ∃ (f : ℝ → ℝ) (F : Set ℝ), Continuous f ∧ ClosedIn RealDistance F ∧
      ¬ ClosedIn RealDistance (f '' F) := by
  refine ⟨Real.exp, univ, Real.continuous_exp, (remark_1_2_14 example_1_1_4).2.1.2.2, ?_⟩
  have he : Real.exp '' univ = Ioi 0 := by
    ext x
    constructor
    · rintro ⟨y, _, rfl⟩
      exact Real.exp_pos y
    · exact fun h => ⟨Real.log x, mem_univ _, Real.exp_log h⟩
  rw [he]
  intro h
  have hc := (closedBridge (Ioi (0 : ℝ))).mp h
  have hm : (0 : ℝ) ∈ closure (Ioi 0) := by rw [closure_Ioi]; exact self_mem_Ici
  rw [hc.closure_eq] at hm
  exact lt_irrefl (0 : ℝ) hm

abbrev ClosedImageFailure := exercise_1_5_5

theorem exercise_1_5_13 (E F : Set ℝ) (he : CompactSubset RealDistance E)
    (hf : CompactSubset RealDistance F) :
    CompactSubset euclideanDistance {p : Coordinates 2 | p 0 ∈ E ∧ p 1 ∈ F} := by
  apply (compactSubsetCriterion _ _).mpr
  intro u hu
  obtain ⟨x, hx, φ, hφ, hlim⟩ := (compactSubsetCriterion _ _).mp he
    (fun k => u k 0) (fun k => (hu k).1)
  obtain ⟨y, hy, ψ, hψ, hlim'⟩ := (compactSubsetCriterion _ _).mp hf
    (fun k => u (φ k) 1) (fun k => (hu (φ k)).2)
  refine ⟨![x, y], ⟨hx, hy⟩, φ ∘ ψ, hφ.comp hψ, ?_⟩
  obtain ⟨h₁, h₂, h₃⟩ := proposition_1_1_18 0 (u ∘ (φ ∘ ψ)) ![x, y]
  apply h₁.mpr
  apply h₂.mpr
  apply h₃.mpr
  intro i
  fin_cases i
  · exact (remark_1_1_15 ..).mp (lemma_1_4_3 hlim ⟨ψ, hψ, fun _ => rfl⟩)
  · exact (remark_1_1_15 ..).mp hlim'

abbrev CompactCartesianProduct := exercise_1_5_13

theorem exercise_1_5_14 {X : Type*} {d : X → X → ℝ} (hd : MetricLaws d)
    (E : Set X) (hne : E.Nonempty) (hc : CompactSubset d E) (x₀ : X) :
    ∃ x ∈ E, d x₀ x = sInf (d x₀ '' E) := by
  let R := sInf (d x₀ '' E)
  have hb : BddBelow (d x₀ '' E) := ⟨0, by rintro _ ⟨y, _, rfl⟩; exact hd.nonneg ..⟩
  have hex : ∀ n : ℕ, ∃ x ∈ E, d x₀ x < R + 1 / ((n : ℝ) + 1) := by
    intro n
    have hlt : R < R + 1 / ((n : ℝ) + 1) := lt_add_of_pos_right _ (by positivity)
    obtain ⟨_, ⟨x, hx, rfl⟩, h⟩ := exists_lt_of_csInf_lt (hne.image (d x₀)) hlt
    exact ⟨x, hx, h⟩
  choose u hu hnear using hex
  obtain ⟨x, hx, φ, hφ, hlim⟩ := (compactSubsetCriterion _ _).mp hc u hu
  have hconst : ConvergesIn d 1 (fun _ => x₀) x₀ :=
    fun _ hε => ⟨1, by simp, fun _ _ => (hd.self _).trans_le hε.le⟩
  have hdlim := exercise_1_1_16 hd hconst
    (remark_1_1_16 (by norm_num : (0 : ℤ) ≤ 1) hlim)
  have huplim : Tendsto (fun n : ℕ => R + 1 / ((φ n : ℝ) + 1)) atTop (𝓝 R) := by
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hφ.tendsto_atTop
      |>.const_add R
  exact ⟨x, hx, le_antisymm
    (le_of_tendsto_of_tendsto hdlim huplim (Eventually.of_forall fun n => (hnear _).le))
    (csInf_le hb (mem_image_of_mem _ hx))⟩

abbrev NearestPoint := @exercise_1_5_14

end
end Tao.Analysis2.Chapter01
