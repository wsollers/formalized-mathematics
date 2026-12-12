import Mathlib.Topology.Instances.CantorSet
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.MetricSpace.Perfect
import Mathlib.Analysis.SpecificLimits.Normed

namespace Abbott.UnderstandingAnalysis.Chapter03
open Set Filter Cardinal
open scoped Topology

theorem definition_P097L016 : preCantorSet 0 = Icc 0 1 := rfl
abbrev InitialCantorInterval := definition_P097L016

theorem theorem_P097L017 : preCantorSet 1 = Icc 0 (1/3) ∪ Icc (2/3) 1 := by
  rw [preCantorSet_succ, preCantorSet_zero]
  ext x
  simp only [mem_union, mem_image, mem_Icc]
  constructor
  · rintro (⟨y, ⟨a,b⟩, rfl⟩ | ⟨y, ⟨a,b⟩, rfl⟩)
    · left; constructor <;> linarith
    · right; constructor <;> linarith
  · rintro (⟨a,b⟩ | ⟨a,b⟩)
    · exact Or.inl ⟨3*x, ⟨by linarith, by linarith⟩, by ring⟩
    · exact Or.inr ⟨3*x-2, ⟨by linarith, by linarith⟩, by ring⟩
abbrev FirstMiddleThirdRemoval := theorem_P097L017

theorem theorem_P097L032 : preCantorSet 2 =
    (Icc 0 (1/9) ∪ Icc (2/9) (1/3)) ∪ (Icc (2/3) (7/9) ∪ Icc (8/9) 1) := by
  rw [preCantorSet_succ, theorem_P097L017, image_union, image_union]
  have h (a b c : ℝ) : (fun x => (c+x)/3) '' Icc a b = Icc ((c+a)/3) ((c+b)/3) := by
    ext x
    constructor
    · rintro ⟨y, ⟨ha,hb⟩, rfl⟩
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨ha,hb⟩
      exact ⟨3*x-c, ⟨by linarith, by linarith⟩, by ring⟩
  have h0 := h 0 (1/3) 0
  have h1 := h (2/3) 1 0
  simp only [zero_add] at h0 h1
  rw [h0,h1,h,h]
  norm_num
abbrev SecondMiddleThirdRemoval := theorem_P097L032

theorem definition_P097L055 : cantorSet = ⋂ n, preCantorSet n := rfl
abbrev CantorIntersection := definition_P097L055

theorem theorem_P098L064 : (0:ℝ) ∈ cantorSet ∧ (1:ℝ) ∈ cantorSet := by
  refine ⟨zero_mem_cantorSet, mem_iInter.mpr fun n => ?_⟩
  induction n with
  | zero => exact ⟨zero_le_one,le_rfl⟩
  | succ n ih => exact Or.inr ⟨1,ih,by norm_num⟩
abbrev CantorOuterEndpoints := theorem_P098L064

theorem theorem_P097L053 (n : ℕ) :
    ∃ a : Fin (2^n) → ℝ, Function.Injective a ∧
    preCantorSet n = ⋃ i, Icc (a i) (a i + (1/3:ℝ)^n) ∧
    ∀ i, a i ∈ cantorSet ∧ a i + (1/3:ℝ)^n ∈ cantorSet := by
  induction n with
  | zero =>
    rw [pow_zero]
    refine ⟨fun _ => 0, fun i j _ => Subsingleton.elim _ _, ?_, ?_⟩
    · rw [iUnion_const]; simp
    · simpa using theorem_P098L064
  | succ n ih =>
    obtain ⟨a,ha,he,hend⟩ := ih
    let e : Fin (2^(n+1)) ≃ Fin (2^n) ⊕ Fin (2^n) :=
      (finCongr (by rw [pow_succ, mul_two])).trans finSumFinEquiv.symm
    let b := Sum.elim (fun i => a i / 3) (fun i => (2+a i)/3)
    have hb : Function.Injective b := by
      rintro (i|i) (j|j) h <;> simp [b] at h ⊢
      · exact ha (by linarith)
      · linarith [(cantorSet_subset_unitInterval (hend i).1).2,
          (cantorSet_subset_unitInterval (hend j).1).1]
      · linarith [(cantorSet_subset_unitInterval (hend j).1).2,
          (cantorSet_subset_unitInterval (hend i).1).1]
      · exact ha (by linarith)
    refine ⟨b ∘ e, hb.comp e.injective, ?_, ?_⟩
    · ext x
      rw [preCantorSet_succ,he]
      simp only [mem_union,mem_image,mem_iUnion,mem_Icc,Function.comp_apply,pow_succ]
      constructor
      · rintro (⟨y,⟨i,h1,h2⟩,rfl⟩|⟨y,⟨i,h1,h2⟩,rfl⟩)
        · refine ⟨e.symm (.inl i), ?_⟩
          simp only [Equiv.apply_symm_apply,b,Sum.elim_inl]
          constructor <;> linarith
        · refine ⟨e.symm (.inr i), ?_⟩
          simp only [Equiv.apply_symm_apply,b,Sum.elim_inr]
          constructor <;> linarith
      · rintro ⟨k,hk⟩
        cases h : e k with
        | inl i =>
          simp only [h,b,Sum.elim_inl] at hk
          exact Or.inl ⟨3*x,⟨i,by linarith,by linarith⟩,by ring⟩
        | inr i =>
          simp only [h,b,Sum.elim_inr] at hk
          exact Or.inr ⟨3*x-2,⟨i,by linarith,by linarith⟩,by ring⟩
    · intro k
      simp only [Function.comp_apply,pow_succ]
      rw [cantorSet_eq_union_halves]
      cases e k with
      | inl i => exact ⟨Or.inl ⟨_,(hend i).1,rfl⟩, Or.inl ⟨_,(hend i).2,by simp [b]; ring⟩⟩
      | inr i => exact ⟨Or.inr ⟨_,(hend i).1,rfl⟩, Or.inr ⟨_,(hend i).2,by simp [b]; ring⟩⟩
abbrev CantorStageIntervalsAndEndpoints := theorem_P097L053

theorem theorem_P098L103 : HasSum (fun n : ℕ => (1/3:ℝ)*(2/3:ℝ)^n) 1 := by
  convert (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 2/3) (by norm_num)).mul_left (1/3:ℝ) using 1 <;> first | rfl | norm_num
abbrev RemovedLengthsSumToOne := theorem_P098L103

theorem theorem_P098L109 : Nonempty (cantorSet ≃ (ℕ → Bool)) := ⟨cantorSetEquivNatToBool⟩
abbrev CantorBinaryCoding := theorem_P098L109

theorem theorem_P099L027 : #cantorSet = #ℝ := by
  rw [Cardinal.mk_congr cantorSetEquivNatToBool, ← power_def, mk_bool, mk_nat,
    two_power_aleph0, mk_real]
abbrev CantorCardinalityContinuum := theorem_P099L027

theorem theorem_P099L023 : Uncountable cantorSet := by
  rw [
    ← Cardinal.aleph0_lt_mk_iff, theorem_P099L027, mk_real]
  exact aleph0_lt_continuum
abbrev CantorUncountable := theorem_P099L023

theorem theorem_P100L054 (x : ℝ) : (3:ℝ)^x = 2 ↔ x = Real.log 2 / Real.log 3 := by
  rw [← (Real.log_injOn_pos.eq_iff (show (3:ℝ)^x ∈ Ioi 0 from by exact Real.rpow_pos_of_pos (by norm_num) x) (show (2:ℝ) ∈ Ioi 0 from by norm_num)), Real.log_rpow (by norm_num),
    eq_div_iff (Real.log_pos (by norm_num : (1:ℝ)<3)).ne']
abbrev CantorSimilarityDimension := theorem_P100L054

end Abbott.UnderstandingAnalysis.Chapter03
