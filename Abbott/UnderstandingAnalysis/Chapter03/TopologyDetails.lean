import Abbott.UnderstandingAnalysis.Chapter03.FurtherExamples
import Abbott.UnderstandingAnalysis.Chapter03.MiddleFourth

namespace Abbott.UnderstandingAnalysis.Chapter03
open Set Filter Metric
open scoped Topology

open MeasureTheory

theorem CantorVolumeBound (n : ℕ) :
    volume cantorSet ≤ ENNReal.ofReal ((2/3:ℝ)^n) := by
  obtain ⟨a,_,he,_⟩ := theorem_P097L053 n
  have hs : cantorSet ⊆ preCantorSet n := iInter_subset _ _
  rw [he] at hs
  apply (measure_mono hs).trans
  apply (measure_iUnion_le _).trans
  simp only [Real.volume_Icc,add_sub_cancel_left,tsum_fintype,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]
  rw [show (2/3:ℝ)^n = 2^n*(1/3:ℝ)^n by rw [← mul_pow]; ring_nf,
    ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_pow (by norm_num)]
  norm_num

theorem theorem_P098L102 : volume cantorSet = 0 := by
  have h := (ENNReal.continuous_ofReal.tendsto 0).comp
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 2/3) (by norm_num))
  exact nonpos_iff_eq_zero.mp (by simpa using ge_of_tendsto h (Eventually.of_forall CantorVolumeBound))
abbrev CantorMeasureZero := @theorem_P098L102

theorem theorem_P098L071 (n : ℕ) (x : ℝ) (hx : x ∈ frontier (preCantorSet n)) :
    x ∈ RationalPoints := by
  induction n generalizing x with
  | zero =>
    rw [preCantorSet_zero,frontier, isClosed_Icc.closure_eq,interior_Icc] at hx
    rcases hx with ⟨⟨h1,h2⟩,h3⟩
    have he : x=0 ∨ x=1 := by simp at h3; grind
    rcases he with rfl|rfl
    · exact ⟨0,by simp⟩
    · exact ⟨1,by simp⟩
  | succ n ih =>
    rw [frontier,(isClosed_preCantorSet _).closure_eq,preCantorSet_succ] at hx
    rcases hx with ⟨h,hnot⟩
    rcases h with ⟨y,hy,rfl⟩|⟨y,hy,rfl⟩
    · have hn : y ∉ interior (preCantorSet n) := by
        intro hm
        apply hnot
        have ho : IsOpen ((fun t : ℝ => 3*t) ⁻¹' interior (preCantorSet n)) :=
          isOpen_interior.preimage (by fun_prop)
        exact interior_maximal (fun t ht => Or.inl ⟨3*t,interior_subset ht,by ring⟩)
          ho (by change 3*(y/3) ∈ interior (preCantorSet n); rwa [show 3*(y/3)=y by ring])
      obtain ⟨q,rfl⟩ := ih y ⟨subset_closure hy,hn⟩
      exact ⟨q/3,by push_cast; rfl⟩
    · have hn : y ∉ interior (preCantorSet n) := by
        intro hm
        apply hnot
        have ho : IsOpen ((fun t : ℝ => 3*t-2) ⁻¹' interior (preCantorSet n)) :=
          isOpen_interior.preimage (by fun_prop)
        exact interior_maximal (fun t ht => Or.inr ⟨3*t-2,interior_subset ht,by ring⟩)
          ho (by change 3*((2+y)/3)-2 ∈ interior (preCantorSet n); rwa [show 3*((2+y)/3)-2=y by ring])
      obtain ⟨q,rfl⟩ := ih y ⟨subset_closure hy,hn⟩
      exact ⟨(2+q)/3,by push_cast; rfl⟩
abbrev CantorStageRationalEndpoints := @theorem_P098L071

theorem theorem_P099L025 : (⋃ n, frontier (preCantorSet n)).Countable :=
  (countable_range ((↑) : ℚ → ℝ)).mono (iUnion_subset fun n x hx => theorem_P098L071 n x hx)
abbrev CountableStageEndpoints := @theorem_P099L025

theorem theorem_P104L017 (a b : ℝ) (h : a < b) : ¬ IsOpen (Ioc a b) ∧ ¬ IsClosed (Ioc a b) := by
  constructor
  · intro ho
    have he := ho.interior_eq
    rw [interior_Ioc] at he
    have hm := he.symm ▸ (show b ∈ Ioc a b from ⟨h,le_rfl⟩)
    exact lt_irrefl b hm.2
  · intro hc
    have he := hc.closure_eq
    rw [closure_Ioc h.ne] at he
    have hm := he ▸ (show a ∈ Icc a b from ⟨le_rfl,h.le⟩)
    exact lt_irrefl a hm.1
abbrev HalfOpenNeither := @theorem_P104L017

theorem theorem_P114L023 (a b : ℝ) (h : a < b) : Perfect (Icc a b) := by
  rw [← closure_Ioo h.ne]
  exact isOpen_Ioo.perfect_closure
abbrev NondegenerateIntervalsPerfect := @theorem_P114L023

theorem theorem_P120L025 (A : Set ℝ) : Dense A ↔ derivedSet A = univ := by
  refine ⟨DenseLimitPoints,fun h x => derivedSet_subset_closure A ?_⟩
  rw [h]; trivial
abbrev DenseLimitCharacterization := @theorem_P120L025

theorem theorem_P120L028 : IsNowhereDense (range ((↑) : ℤ → ℝ)) := by
  rw [Int.isClosedEmbedding_coe_real.isClosed_range.isNowhereDense_iff,
    interior_eq_empty_iff_dense_compl]
  apply dense_irrational.mono
  rintro x hx ⟨z,rfl⟩
  exact hx ⟨z,by simp⟩
abbrev IntegersNowhereDense := @theorem_P120L028

theorem theorem_P120L030 (A : Set ℝ) : IsNowhereDense A ↔ ∀ a b : ℝ, a < b → ¬ Ioo a b ⊆ closure A := by
  constructor
  · intro h a b hab hs
    obtain ⟨x,hx⟩ := nonempty_Ioo.mpr hab
    exact (show x ∉ interior (closure A) by rw [show interior _ = ∅ from h]; simp)
      (interior_maximal hs isOpen_Ioo hx)
  · intro h
    apply Set.not_nonempty_iff_eq_empty.mp
    intro hn
    obtain ⟨a,b,hab,hs⟩ := isOpen_interior.exists_Ioo_subset hn
    exact h a b hab (hs.trans interior_subset)
abbrev NowhereDenseNoIntervals := @theorem_P120L030

end Abbott.UnderstandingAnalysis.Chapter03
