import Rudin.PrinciplesOfMathematicalAnalysis.Chapter11.OpenBoxes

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

theorem helper_outer_open (a : Meas O A) {ε : ℝ≥0∞} (p : ε ≠ 0) :
    ∃ G, IsOpen G ∧ A ⊆ G ∧ O (G \ A) < ε := by
  obtain ⟨s,m,rfl⟩ := a
  obtain ⟨δ,t,q⟩ := ENNReal.exists_pos_sum_of_countable' p ℕ
  choose U l r u using fun i => helper_near_cover h f (helper_finite_value h f (m i)) (t i)
  let G := fun i => ⋃ j, U i j
  have b (i) : O (G i \ s i) ≤ δ i := by
    have c : O (G i) ≤ O (s i) + δ i := by
      refine (measure_iUnion_le _).trans ?_
      simp_rw [fun j => theorem_11_8 h f (l i j).1]; exact (u i).le
    rw [(OuterMeasure.isCaratheodory_iff _).mp (helper_finite_split h f (m i)) _,
      inter_eq_self_of_subset_right (r i)] at c
    exact ENNReal.le_of_add_le_add_left (helper_finite_value h f (m i)) c
  refine ⟨⋃ i, G i,isOpen_iUnion fun i => isOpen_iUnion fun j => (l i j).2,
    iUnion_mono r,?_⟩
  have e : (⋃ i, G i) \ (⋃ i, s i) ⊆ ⋃ i, G i \ s i := by
    intro x hx
    obtain ⟨i,y⟩ := mem_iUnion.mp hx.1
    exact mem_iUnion.mpr ⟨i,y,fun z => hx.2 (mem_iUnion.mpr ⟨i,z⟩)⟩
  exact ((measure_mono e).trans ((measure_iUnion_le _).trans (ENNReal.tsum_le_tsum b))).trans_lt q
noncomputable abbrev OpenApproximationInMeasure := @helper_outer_open

theorem remarks_11_11_b (a : Meas O A) {ε : ℝ≥0∞} (p : ε ≠ 0) :
    ∃ F G, IsClosed F ∧ IsOpen G ∧ F ⊆ A ∧ A ⊆ G ∧ O (G \ A) < ε ∧ O (A \ F) < ε := by
  obtain ⟨G,u,v,w⟩ := helper_outer_open h f a p
  have b : Meas O Aᶜ := (helper_measurable_iff h f).mpr ((helper_measurable_iff h f).mp a).compl
  obtain ⟨T,l,j,k⟩ := helper_outer_open h f b p
  exact ⟨Tᶜ,G,l.isClosed_compl,u,compl_subset_comm.mp j,v,w,by
    rwa [show A \ Tᶜ = T \ Aᶜ by ext; simp [and_comm]]⟩
noncomputable abbrev MeasurableRegularity := @remarks_11_11_b

theorem remarks_11_11_d (a : Meas O A) :
    ∃ F G, MeasurableSet F ∧ MeasurableSet G ∧ F ⊆ A ∧ A ⊆ G ∧
      O (G \ A) = 0 ∧ O (A \ F) = 0 ∧ A = F ∪ (A \ F) := by
  obtain ⟨ε,_,p,t⟩ := exists_seq_strictAnti_tendsto' ENNReal.zero_lt_top
  choose F G b c l u v w using fun i => remarks_11_11_b h f a (p i).1.ne'
  have k := iUnion_subset l
  refine ⟨⋃ i, F i,⋂ i, G i,MeasurableSet.iUnion fun i => (b i).measurableSet,
    MeasurableSet.iInter fun i => (c i).measurableSet,k,subset_iInter u,?_,?_,by grind⟩
  · exact le_bot_iff.mp (ge_of_tendsto' t fun i =>
      (measure_mono (sdiff_subset_sdiff_left (iInter_subset G i))).trans (v i).le)
  exact le_bot_iff.mp (ge_of_tendsto' t fun i =>
    (measure_mono (sdiff_subset_sdiff_right (subset_iUnion F i))).trans (w i).le)
noncomputable abbrev BorelSandwich := @remarks_11_11_d

omit [NeZero n] in
theorem remarks_11_11_e (m : OuterMeasure (R n)) : definition_11_1_sigma {S | m S = 0} :=
  ⟨fun _ _ a b => ⟨measure_union_null a b,measure_mono_null sdiff_subset a⟩,
    fun _ p => measure_iUnion_null p⟩
noncomputable abbrev NullSigmaRing := @remarks_11_11_e

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter11
