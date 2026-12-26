import Wilansky.TopologyForAnalysis.Chapter08.BetaSubsets

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter08
open Set Topology Filter

private theorem approachFrom (U : Set ℝ) (opened : IsOpen U) (adherent : Real.sqrt 2 ∈ closure U) :
    ∃ u : ℕ → ℚ, Tendsto (fun n => (u n : ℝ)) atTop (𝓝 (Real.sqrt 2)) ∧
      ∀ n, (u n : ℝ) ∈ U := by
  have near : Real.sqrt 2 ∈ closure (U ∩ range ((↑) : ℚ → ℝ)) :=
    closure_minimal (Rat.denseRange_cast.open_subset_closure_inter opened) isClosed_closure adherent
  obtain ⟨v,inside,limit⟩ := mem_closure_iff_seq_limit.mp near
  choose u agrees using fun n => (inside n).2
  exact ⟨u,limit.congr' (.of_forall fun n => (agrees n).symm),
    fun n => (agrees n).symm ▸ (inside n).1⟩

theorem problem_8_3_123 :
    ∃ u v : ℕ → ℚ, Tendsto (fun n => (u n : ℝ)) atTop (𝓝 (Real.sqrt 2)) ∧
      Tendsto (fun n => (v n : ℝ)) atTop (𝓝 (Real.sqrt 2)) ∧
      ∃ z, MapClusterPt z atTop (eta ∘ u) ∧ ¬ MapClusterPt z atTop (eta ∘ v) := by
  obtain ⟨u,left,below⟩ := approachFrom (Iio (Real.sqrt 2)) isOpen_Iio (by simp [closure_Iio])
  obtain ⟨v,right,above⟩ := approachFrom (Ioi (Real.sqrt 2)) isOpen_Ioi (by simp [closure_Ioi])
  let lower := {q : ℚ | (q : ℝ) < Real.sqrt 2}
  have clopen : IsClopen lower := by
    have equality : lower = ((↑) : ℚ → ℝ) ⁻¹' Iic (Real.sqrt 2) := by
      ext q
      change (q : ℝ) < Real.sqrt 2 ↔ (q : ℝ) ≤ Real.sqrt 2
      exact ⟨le_of_lt,fun bound => lt_of_le_of_ne bound (irrational_sqrt_two.ne_rat q).symm⟩
    exact ⟨by rw [equality]; exact isClosed_Iic.preimage Rat.continuous_coe_real,
      isOpen_Iio.preimage Rat.continuous_coe_real⟩
  let code : C(ℚ,Fin 2) := ⟨lower.indicator (fun _ => 1),clopen.continuous_indicator continuous_const⟩
  obtain ⟨F,agrees⟩ := lemma_8_3_2 code
  obtain ⟨z,cluster⟩ := exists_clusterPt_of_compactSpace (map (eta ∘ u) atTop)
  refine ⟨u,v,left,right,z,cluster,fun other => ?_⟩
  have first : F z = 1 := (isClosed_singleton.preimage F.continuous).mem_of_mapClusterPt
    (show MapClusterPt z atTop (eta ∘ u) from cluster) (.of_forall fun n => by
      change F (eta (u n)) = 1
      have inside : u n ∈ lower := below n
      exact (congrFun agrees (u n)).trans (indicator_of_mem inside (fun _ => (1 : Fin 2))))
  have second : F z = 0 := (isClosed_singleton.preimage F.continuous).mem_of_mapClusterPt
    other (.of_forall fun n => by
      change F (eta (v n)) = 0
      have outside : v n ∉ lower := (show Real.sqrt 2 < (v n : ℝ) from above n).not_gt
      exact (congrFun agrees (v n)).trans (indicator_of_notMem outside (fun _ => (1 : Fin 2))))
  exact one_ne_zero (first.symm.trans second)
abbrev OppositeRationalApproachesHaveDifferentBetaClusters := problem_8_3_123

end Wilansky.TopologyForAnalysis.Chapter08
