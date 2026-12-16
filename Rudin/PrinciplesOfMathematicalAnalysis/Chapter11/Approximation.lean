import Rudin.PrinciplesOfMathematicalAnalysis.Chapter11.Splitting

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

theorem helper_near_cover (b : O A ≠ ∞) {ε : ℝ≥0∞} (p : 0 < ε) :
    ∃ t : ℕ → Set (R n), (∀ i, t i ∈ E n ∧ IsOpen (t i)) ∧ A ⊆ ⋃ i, t i ∧
      (∑' i, μ (t i)) < O A + ε := by
  have q : O A < O A + ε := by simpa using ENNReal.add_lt_add_left b p
  conv_lhs at q => rw [definition_11_7_inf]
  simpa only [iInf_lt_iff,exists_prop] using q
noncomputable abbrev NearlyOptimalCover := @helper_near_cover

theorem helper_split_approx (a : MeasurableSet[(O).caratheodory] A)
    (b : O A ≠ ∞) {ε : ℝ≥0∞} (p : 0 < ε) :
    ∃ V ∈ E n, d O A V ≤ ε := by
  have z := ENNReal.half_pos p.ne'
  obtain ⟨t,u,l,q⟩ := helper_near_cover h f b z
  have k := ENNReal.tendsto_tsum_compl_atTop_zero (q.trans_le le_top).ne
  obtain ⟨F,w⟩ := (ENNReal.tendsto_nhds_zero.mp k _ z).exists
  let V := ⋃ i ∈ F, t i
  refine ⟨V,(helper_box_semiring n).isSetRing_supClosure.biUnion_mem F (fun i _ => (u i).1),?_⟩
  have l₁ : O (A \ V) ≤ ε/2 := by
    have j : A \ V ⊆ ⋃ i : {i // i ∉ F}, t i := by
      intro x hx
      obtain ⟨i,hi⟩ := mem_iUnion.mp (l hx.1)
      exact mem_iUnion.mpr ⟨⟨i,fun r => hx.2 (mem_iUnion₂.mpr ⟨i,r,hi⟩)⟩,hi⟩
    refine (measure_mono j).trans ((measure_iUnion_le _).trans ?_)
    simp_rw [fun i => theorem_11_8 h f (u i).1];exact w
  have l₂ : O (V \ A) ≤ ε/2 := by
    have c : O (⋃ i, t i) ≤ O A + ε/2 := by
      refine (measure_iUnion_le _).trans ?_
      simp_rw [fun i => theorem_11_8 h f (u i).1]
      exact q.le
    rw [(OuterMeasure.isCaratheodory_iff _).mp a _,inter_eq_self_of_subset_right l] at c
    exact (measure_mono (sdiff_subset_sdiff_left (show V ⊆ ⋃ i, t i from
      iUnion₂_subset fun i _ => subset_iUnion t i))).trans (ENNReal.le_of_add_le_add_left b c)
  exact (measure_union_le _ _).trans ((add_le_add l₁ l₂).trans (ENNReal.add_halves ε).le)
noncomputable abbrev FiniteSplittingApproximation := @helper_split_approx

theorem helper_finite_iff : MF O A ↔ MeasurableSet[(O).caratheodory] A ∧ O A ≠ ∞ := by
  refine ⟨fun a => ⟨helper_finite_split h f a,helper_finite_value h f a⟩,?_⟩
  rintro ⟨a,b⟩
  obtain ⟨ε,_,p,t⟩ := exists_seq_strictAnti_tendsto' (show (0:ℝ≥0∞) < ∞ from ENNReal.zero_lt_top)
  choose s u l using fun i => helper_split_approx h f a b (p i).1
  exact ⟨s,u,tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds t
    (fun _ => bot_le) l⟩
noncomputable abbrev FiniteApproximationCriterion := @helper_finite_iff

def helper_cube (n i : ℕ) := Box (fun _ : Fin n => Icc (-(i:ℝ)) i)
noncomputable abbrev ExhaustingCube := @helper_cube

theorem helper_cube_mem (i : ℕ) : helper_cube n i ∈ E n :=
  subset_supClosure (s := I n) ⟨_,fun _ => ⟨bddBelow_Icc,bddAbove_Icc,ordConnected_Icc⟩,rfl⟩
noncomputable abbrev CubeElementary := @helper_cube_mem

theorem helper_cube_cover (A : Set (R n)) : A = ⋃ i, A ∩ helper_cube n i := by
  refine Subset.antisymm (fun x hx => ?_) (iUnion_subset fun i => inter_subset_left)
  obtain ⟨i,b⟩ := exists_nat_gt ‖x‖
  refine mem_iUnion.mpr ⟨i,hx,helper_box_mem.mpr fun j => ?_⟩
  exact abs_le.mp (by simpa using (norm_le_pi_norm x j).trans b.le)
noncomputable abbrev CubeExhaustion := @helper_cube_cover

theorem helper_measurable_iff : Meas O A ↔ MeasurableSet[(O).caratheodory] A := by
  constructor
  · rintro ⟨s,b,rfl⟩
    exact @MeasurableSet.iUnion _ _ _ _ _ (fun i => helper_finite_split h f (b i))
  intro a
  refine ⟨fun i => A ∩ helper_cube n i,fun i => (helper_finite_iff h f).mpr ⟨?_,?_⟩,
    helper_cube_cover A⟩
  · exact a.inter (helper_elementary_split h f (helper_cube_mem i))
  have e : O (helper_cube n i) ≠ ∞ := by
    rw [theorem_11_8 h f (helper_cube_mem i)]
    exact f _ (helper_cube_mem i)
  exact ne_top_of_le_ne_top e (measure_mono inter_subset_right)
noncomputable abbrev MeasurabilityViaSplitting := @helper_measurable_iff

theorem theorem_11_10_finite (a : Meas O A) : MF O A ↔ O A ≠ ∞ :=
  (helper_finite_iff h f).trans (and_iff_right ((helper_measurable_iff h f).mp a))
noncomputable abbrev FiniteMeasureCriterion := @theorem_11_10_finite

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter11
