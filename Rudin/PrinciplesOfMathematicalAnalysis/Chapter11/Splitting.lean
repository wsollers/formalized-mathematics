import Rudin.PrinciplesOfMathematicalAnalysis.Chapter11.SetLimits

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter11
open Filter Topology Set
noncomputable section

open MeasureTheory Set
local notation "R" n:max => Fin n → ℝ
variable {n : ℕ} {A B : Set (R n)}

local notation "I" => definition_11_4
local notation "E" => definition_11_4_elementary
local notation "Box" => helper_box

open scoped ENNReal symmDiff
variable {m : OuterMeasure (R n)} {C D : Set (R n)}

local notation "d" => definition_11_9
local notation "MF" => definition_11_9_finite
local notation "Meas" => definition_11_9_measurable

variable [NeZero n] {μ : Set (R n) → ℝ≥0∞}
local notation "Reg" => definition_11_5
local notation "M" => definition_11_7

variable (h : Reg n μ) (f : ∀ A ∈ E n, μ A ≠ ∞)
local notation "O" => M h f

theorem helper_elementary_split (a : A ∈ E n) : MeasurableSet[(O).caratheodory] A := by
  apply (OuterMeasure.isCaratheodory_iff_le _).mpr
  intro T
  rw [definition_11_7_inf h f T]
  refine le_iInf fun t => le_iInf fun u => le_iInf fun v => ?_
  have l : T ∩ A ⊆ ⋃ i, t i ∩ A := by rw [← iUnion_inter];exact inter_subset_inter v Subset.rfl
  have k : T \ A ⊆ ⋃ i, t i \ A := by rw [← iUnion_sdiff];exact sdiff_subset_sdiff_left v
  refine (add_le_add ((measure_mono l).trans (measure_iUnion_le _))
    ((measure_mono k).trans (measure_iUnion_le _))).trans ?_
  rw [← ENNReal.tsum_add]
  apply ENNReal.tsum_le_tsum
  intro i
  have b := (u i).1
  have r := (helper_box_semiring n).isSetRing_supClosure
  have e := r.inter_mem b a
  have j := r.sdiff_mem b a
  rw [theorem_11_8 h f e,theorem_11_8 h f j,← h.1 e j (by grind),
    inter_union_sdiff]
noncomputable abbrev ElementaryCaratheodorySplitting := @helper_elementary_split

theorem helper_finite_split (a : MF O A) : MeasurableSet[(O).caratheodory] A := by
  obtain ⟨s,u,t⟩ := a
  apply (OuterMeasure.isCaratheodory_iff _).mpr
  intro T
  have l : Tendsto (fun _ : ℕ => d O T T) atTop (𝓝 0) := by
    rw [(theorem_11_10_distance O T T T T).2.1]; exact tendsto_const_nhds
  obtain ⟨_,p,q,_⟩ := theorem_11_10_limits (s := fun _ => T) l t
  have v := (helper_outer_limit p).add (helper_outer_limit q)
  refine tendsto_nhds_unique tendsto_const_nhds (v.congr' (Eventually.of_forall fun i => ?_))
  exact ((OuterMeasure.isCaratheodory_iff _).mp (helper_elementary_split h f (u i)) T).symm
noncomputable abbrev FiniteApproximationSplitting := @helper_finite_split

theorem helper_finite_value (a : MF O A) : O A ≠ ∞ := by
  obtain ⟨s,u,t⟩ := a
  obtain ⟨i,v⟩ := (t.eventually (gt_mem_nhds ENNReal.zero_lt_top)).exists
  have b := tsub_le_iff_right.mp (theorem_11_10_reverse O A (s i)).1
  exact (b.trans_lt (ENNReal.add_lt_top.mpr ⟨v,by rw [theorem_11_8 h f (u i)]; exact (f _ (u i)).lt_top⟩)).ne
noncomputable abbrev FiniteApproximationHasFiniteContent := @helper_finite_value

theorem theorem_11_10_add (a : MF O A) (b : MF O B) :
    O A + O B = O (A ∪ B) + O (A ∩ B) := by
  have p := (OuterMeasure.isCaratheodory_iff _).mp (helper_finite_split h f a)
  have u := p (A ∪ B)
  have w := p B
  rw [show (A ∪ B) ∩ A = A by grind,show (A ∪ B) \ A = B \ A by grind] at u
  rw [inter_comm] at w
  rw [u,w];ac_rfl
noncomputable abbrev FiniteMeasurableModularity := @theorem_11_10_add

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter11
