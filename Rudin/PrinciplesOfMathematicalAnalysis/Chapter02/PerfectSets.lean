import Rudin.PrinciplesOfMathematicalAnalysis.Chapter02.CompactIntersections
import Rudin.PrinciplesOfMathematicalAnalysis.Chapter02.SetOperations
import Mathlib.Topology.MetricSpace.Perfect
import Mathlib.Topology.Instances.CantorSet
import Mathlib.Topology.DerivedSet
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter02
open Filter Topology
open scoped ENNReal

theorem helper_uncountable_iff (A : Type*) : definition_2_4_uncountable A ↔ ¬ Countable A := by
  rw [← helper_at_most_countable_iff]
  exact not_or.symm
abbrev SourceUncountabilityExcludesMathlibCountability := @helper_uncountable_iff

theorem theorem_2_43 {k : ℕ} (P : Set (EuclideanSpace ℝ (Fin k)))
    (hP : definition_2_18h P) (hne : P.Nonempty) : definition_2_4_uncountable P := by
  obtain ⟨f,hf,_,hi⟩ := ((helper_perfect_iff P).mp hP).exists_nat_bool_injection hne
  apply (helper_uncountable_iff P).mpr
  intro hc
  letI := hc
  have hinj : Function.Injective (fun x => (⟨f x,hf (Set.mem_range_self x)⟩ : P)) :=
    fun x y h => hi (congrArg Subtype.val h)
  have hcount : Countable (ℕ → Bool) := hinj.countable
  exact ((helper_uncountable_iff _).mp theorem_2_14) hcount
abbrev NonemptyPerfectEuclideanSetsAreUncountable := @theorem_2_43

theorem theorem_2_43_infinite {X : Type*} [MetricSpace X] (P : Set X)
    (hP : definition_2_18h P) (hne : P.Nonempty) : P.Infinite := by
  obtain ⟨p,hp⟩ := hne
  exact Set.Infinite.of_accPt (((helper_perfect_iff P).mp hP).acc p hp)
abbrev NonemptyPerfectSetsAreInfinite := @theorem_2_43_infinite

theorem corollary_2_43 (a b : ℝ) (hab : a < b) : definition_2_4_uncountable (Set.Icc a b) := by
  apply (helper_uncountable_iff _).mpr
  exact fun h => (not_le.mpr hab) (Cardinal.Real.Icc_countable_iff.mp h)
abbrev EveryNondegenerateRealIntervalIsUncountable := @corollary_2_43

def definition_2_44_stage (n : ℕ) : Set ℝ := preCantorSet n
abbrev CantorConstructionStage := @definition_2_44_stage

def definition_2_44 : Set ℝ := ⋂ n : ℕ, definition_2_44_stage (n+1)
abbrev TernaryCantorSet := @definition_2_44

theorem helper_cantor_eq : definition_2_44 = cantorSet := by
  exact preCantorSet_antitone.iInter_nat_add 1
abbrev SourceCantorSetAgreesWithMathlib := @helper_cantor_eq

theorem cantor_stage_zero : definition_2_44_stage 0 = Set.Icc 0 1 := rfl
abbrev InitialCantorStageIsUnitInterval := @cantor_stage_zero

theorem cantor_stages_nested : Antitone definition_2_44_stage := preCantorSet_antitone
abbrev CantorConstructionStagesAreNested := @cantor_stages_nested

theorem cantor_stages_compact (n : ℕ) : definition_2_32 (definition_2_44_stage n) :=
  (helper_compact_iff _).mpr (isCompact_Icc.of_isClosed_subset
    (isClosed_preCantorSet n) preCantorSet_subset_unitInterval)
abbrev CantorConstructionStagesAreCompact := @cantor_stages_compact

theorem cantor_compact : definition_2_32 definition_2_44 := by
  rw [helper_cantor_eq,helper_compact_iff]
  exact isCompact_cantorSet
abbrev CantorSetIsCompact := @cantor_compact

theorem cantor_nonempty : definition_2_44.Nonempty := by
  rw [helper_cantor_eq]
  exact ⟨0,zero_mem_cantorSet⟩
abbrev CantorSetIsNonempty := @cantor_nonempty

theorem helper_binary_sequences_preperfect : Preperfect (Set.univ : Set (ℕ → Bool)) := by
  classical
  rw [preperfect_iff_nhds]
  intro f _ U hU
  obtain ⟨V,hVU,hVo,hfV⟩ := mem_nhds_iff.mp hU
  obtain ⟨I,u,hu,hs⟩ := isOpen_pi_iff.mp hVo f hfV
  obtain ⟨n,hn⟩ := Set.infinite_univ.exists_notMem_finite I.finite_toSet
  let g := Function.update f n (!(f n))
  refine ⟨g,⟨hVU (hs ?_),Set.mem_univ _⟩,?_⟩
  · intro i hi
    have hin : i ≠ n := by intro he; subst i; exact hn.2 hi
    simpa [g,Function.update_of_ne hin] using (hu i hi).2
  · intro he
    have hh := congrFun he n
    simp only [g,Function.update_self] at hh
    cases h : f n <;> simp [h] at hh
abbrev BinarySequenceSpaceHasNoIsolatedPoints := @helper_binary_sequences_preperfect

theorem cantor_perfect : definition_2_18h definition_2_44 := by
  rw [helper_cantor_eq,helper_perfect_iff]
  refine ⟨isClosed_cantorSet,?_⟩
  let e := cantorSetHomeomorphNatToBool.symm
  let f : (ℕ → Bool) → ℝ := fun s => (e s).val
  have hf : Continuous f := continuous_subtype_val.comp e.continuous
  have hi : Function.Injective f := fun x y h => e.injective (Subtype.ext h)
  have hr : f '' Set.univ = cantorSet := by
    ext x
    constructor
    · rintro ⟨s,_,rfl⟩; exact (e s).property
    · intro hx; exact ⟨e.symm ⟨x,hx⟩,Set.mem_univ _,by simp [f]⟩
  intro x hx
  have ha := (helper_binary_sequences_preperfect (e.symm ⟨x,hx⟩) (Set.mem_univ _)).map
    hf.continuousAt hi
  rw [Filter.map_principal,hr] at ha
  simpa [f] using ha
abbrev CantorSetIsPerfect := @cantor_perfect

theorem cantor_uncountable : definition_2_4_uncountable definition_2_44 := by
  apply (helper_uncountable_iff _).mpr
  rw [helper_cantor_eq]
  intro hc
  letI := hc
  have h := Countable.of_equiv cantorSet cantorSetEquivNatToBool
  exact ((helper_uncountable_iff _).mp theorem_2_14) h
abbrev CantorSetIsUncountable := @cantor_uncountable

theorem helper_volume_cantor_affine (S : Set ℝ) (a : ℝ) :
    MeasureTheory.volume ((fun x : ℝ => (a+x)/3) '' S) =
      ENNReal.ofReal (1/3) * MeasureTheory.volume S := by
  have he : (fun x : ℝ => (a+x)/3) '' S =
      (fun x : ℝ => 3*x) ⁻¹' ((fun x : ℝ => -a+x) ⁻¹' S) := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      change -a+3*((a+y)/3) ∈ S
      convert hy using 1 <;> ring
    · intro hx
      refine ⟨-a+3*x,hx,?_⟩
      ring
  rw [he,Real.volume_preimage_mul_left (by norm_num : (3:ℝ) ≠ 0),
    MeasureTheory.measure_preimage_add]
  norm_num
abbrev VolumeOfCantorAffineCopy := @helper_volume_cantor_affine

theorem cantor_measure_zero : MeasureTheory.volume definition_2_44 = 0 := by
  rw [helper_cantor_eq]
  let v := MeasureTheory.volume cantorSet
  have hv : v ≠ ∞ := isCompact_cantorSet.measure_lt_top.ne
  have hle : v ≤ ENNReal.ofReal (1/3)*v + ENNReal.ofReal (1/3)*v := by
    calc
      v = MeasureTheory.volume ((fun x : ℝ => (0+x)/3) '' cantorSet ∪
          (fun x : ℝ => (2+x)/3) '' cantorSet) := by
        simpa only [zero_add] using congrArg MeasureTheory.volume cantorSet_eq_union_halves
      _ ≤ _ := (MeasureTheory.measure_union_le _ _).trans_eq (by
        rw [helper_volume_cantor_affine,helper_volume_cantor_affine])
  have hf : ENNReal.ofReal (1/3)*v + ENNReal.ofReal (1/3)*v ≠ ∞ := by finiteness
  have hr := (ENNReal.toReal_le_toReal hv hf).mpr hle
  have hz : v.toReal = 0 := by
    rw [ENNReal.toReal_add (by finiteness) (by finiteness)] at hr
    simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num : (0:ℝ) ≤ 1/3)] at hr
    nlinarith [ENNReal.toReal_nonneg (a := v)]
  exact ((ENNReal.toReal_eq_zero_iff v).mp hz).resolve_right hv
abbrev CantorSetHasLebesgueMeasureZero := @cantor_measure_zero

theorem cantor_contains_no_segment (a b : ℝ) (hab : a < b) :
    ¬ Set.Ioo a b ⊆ definition_2_44 := by
  intro h
  have hv := MeasureTheory.measure_mono (μ := MeasureTheory.volume) h
  rw [cantor_measure_zero,Real.volume_Ioo] at hv
  have he := le_antisymm hv bot_le
  have hh := ENNReal.ofReal_eq_zero.mp he
  linarith
abbrev CantorSetContainsNoNonemptyRealSegment := @cantor_contains_no_segment

theorem helper_positive_gap_counterexample (k m : ℕ) :
    ¬ Set.Ioo (((3*k:ℕ)+1:ℝ)/3^m) (((3*k:ℕ)+2:ℝ)/3^m) ⊆ Set.Ioo (-2:ℝ) (-1) := by
  have hp : (0:ℝ) < 3^m := pow_pos (by norm_num) _
  have hl : (((3*k:ℕ)+1:ℝ)/3^m) < (((3*k:ℕ)+2:ℝ)/3^m) := by
    apply (div_lt_div_iff_of_pos_right hp).mpr
    norm_cast
    omega
  obtain ⟨x,hx,hy⟩ := exists_between hl
  intro hs
  have hm := hs ⟨hx,hy⟩
  have hn : (0:ℝ) ≤ (((3*k:ℕ)+1:ℝ)/3^m) := by positivity
  linarith [hm.2]
abbrev PositiveIndexedCantorGapsCannotLieInNegativeSegment := @helper_positive_gap_counterexample

theorem helper_affine_third_interval (a b c : ℝ) :
    (fun x : ℝ => (c+x)/3) '' Set.Icc a b = Set.Icc ((c+a)/3) ((c+b)/3) := by
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩; constructor <;> linarith [hy.1,hy.2]
  · intro hx
    refine ⟨3*x-c,⟨by linarith [hx.1],by linarith [hx.2]⟩,?_⟩
    ring
abbrev AffineThirdMapsClosedIntervalsToClosedIntervals := @helper_affine_third_interval

theorem cantor_stage_one : definition_2_44_stage 1 =
    Set.Icc (0:ℝ) (1/3) ∪ Set.Icc (2/3) 1 := by
  change preCantorSet 1 = _
  rw [preCantorSet_succ,preCantorSet_zero]
  have h0 := helper_affine_third_interval 0 1 0
  simp only [zero_add] at h0
  rw [h0,helper_affine_third_interval]
  norm_num
abbrev FirstCantorStageHasTwoThirdIntervals := @cantor_stage_one

theorem cantor_stage_two : definition_2_44_stage 2 =
    (Set.Icc (0:ℝ) (1/9) ∪ Set.Icc (2/9) (1/3)) ∪
    (Set.Icc (2/3) (7/9) ∪ Set.Icc (8/9) 1) := by
  change preCantorSet 2 = _
  rw [preCantorSet_succ,show preCantorSet 1 = _ from cantor_stage_one,
    Set.image_union,Set.image_union]
  have h0 (a b : ℝ) := helper_affine_third_interval a b 0
  simp only [zero_add] at h0
  rw [h0,h0,helper_affine_third_interval,helper_affine_third_interval]
  norm_num
abbrev SecondCantorStageHasFourNinthIntervals := @cantor_stage_two

theorem helper_cantor_one : (1:ℝ) ∈ cantorSet := by
  apply Set.mem_iInter.mpr
  intro n
  induction n with
  | zero => norm_num [preCantorSet_zero]
  | succ n ih =>
    rw [preCantorSet_succ]
    exact Or.inr ⟨1,ih,by norm_num⟩
abbrev OneRemainsInEveryCantorStage := @helper_cantor_one

theorem helper_cantor_affine_mem (x : ℝ) (hx : x ∈ cantorSet) :
    x/3 ∈ cantorSet ∧ (2+x)/3 ∈ cantorSet := by
  constructor <;> rw [cantorSet_eq_union_halves]
  · exact Or.inl ⟨x,hx,rfl⟩
  · exact Or.inr ⟨x,hx,rfl⟩
abbrev CantorAffineCopiesStayInCantorSet := @helper_cantor_affine_mem

theorem cantor_stage_interval_count (n : ℕ) :
    ∃ (I : Type) (_ : Fintype I), Fintype.card I = 2^n ∧
      ∃ a : I → ℝ, (definition_2_44_stage n = ⋃ i, Set.Icc (a i) (a i+1/3^n)) ∧
        ∀ i, a i ∈ cantorSet ∧ a i+1/3^n ∈ cantorSet := by
  induction n with
  | zero =>
    refine ⟨Unit,inferInstance,by simp,fun _ => 0,?_,?_⟩
    · change Set.Icc (0:ℝ) 1 = ⋃ _ : Unit, Set.Icc (0:ℝ) (0+1/3^0)
      ext x
      simp only [Set.mem_iUnion,pow_zero,div_one,zero_add]
      constructor
      · intro hx; exact ⟨(),hx⟩
      · rintro ⟨_,hx⟩; exact hx
    · intro i
      exact ⟨zero_mem_cantorSet,by simpa using helper_cantor_one⟩
  | succ n ih =>
    obtain ⟨I,hI,hcard,a,ha,hend⟩ := ih
    letI := hI
    let b : I ⊕ I → ℝ := Sum.elim (fun i => a i/3) (fun i => (2+a i)/3)
    refine ⟨I ⊕ I,inferInstance,by simp [hcard,pow_succ]; omega,b,?_,?_⟩
    · change preCantorSet (n+1) = _
      rw [preCantorSet_succ,show preCantorSet n = _ from ha,Set.image_iUnion,Set.image_iUnion,
        Set.iUnion_sum]
      congr 1
      · apply Set.iUnion_congr
        intro i
        have h := helper_affine_third_interval (a i) (a i+1/3^n) 0
        simp only [zero_add] at h
        rw [h]
        congr 1
        dsimp [b]
        rw [pow_succ]
        ring
      · apply Set.iUnion_congr
        intro i
        rw [helper_affine_third_interval]
        congr 1
        dsimp [b]
        rw [pow_succ]
        ring
    · intro i
      cases i with
      | inl i =>
        refine ⟨(helper_cantor_affine_mem _ (hend i).1).1,?_⟩
        have he : b (Sum.inl i)+1/3^(n+1) = (a i+1/3^n)/3 := by
          dsimp [b]; rw [pow_succ]; ring
        rw [he]; exact (helper_cantor_affine_mem _ (hend i).2).1
      | inr i =>
        refine ⟨(helper_cantor_affine_mem _ (hend i).1).2,?_⟩
        have he : b (Sum.inr i)+1/3^(n+1) = (2+(a i+1/3^n))/3 := by
          dsimp [b]; rw [pow_succ]; ring
        rw [he]; exact (helper_cantor_affine_mem _ (hend i).2).2
abbrev CantorStageIsUnionOfTwoToNIntervalsOfLengthThreeToMinusN := @cantor_stage_interval_count

theorem perfect_set_ball_refinement {X : Type*} [MetricSpace X] (P U : Set X)
    (hP : definition_2_18h P) (hU : IsOpen U) (hne : (U ∩ P).Nonempty) (a : X) :
    ∃ y ∈ P, ∃ r > 0, Metric.closedBall y r ⊆ U ∧ a ∉ Metric.closedBall y r := by
  obtain ⟨x,hx⟩ := hne
  have hinf : (U ∩ P).Infinite := Set.Infinite.of_accPt
    ((((helper_perfect_iff P).mp hP).acc.open_inter hU) x hx)
  obtain ⟨y,hy,hya⟩ := hinf.exists_notMem_finite (Set.finite_singleton a)
  have hya' : y ≠ a := by simpa only [Set.mem_singleton_iff] using hya
  have ho := hU.inter (isOpen_compl_singleton (x := a))
  obtain ⟨r,hr,hsub⟩ := Metric.isOpen_iff.mp ho y ⟨hy.1,hya'⟩
  have hs : Metric.closedBall y (r/2) ⊆ U ∩ {a}ᶜ :=
    (Metric.closedBall_subset_ball (by linarith)).trans hsub
  refine ⟨y,hy.2,r/2,by linarith,hs.trans Set.inter_subset_left,?_⟩
  intro ha; exact (hs ha).2 (Set.mem_singleton a)
abbrev PerfectSetsAdmitNestedBallsAvoidingPrescribedPoints := @perfect_set_ball_refinement

theorem helper_cantor_integer_gaps (m : ℕ) (x : ℝ) (hx : x ∈ cantorSet) (k : ℤ) :
    x ∉ Set.Ioo ((3*(k:ℝ)+1)/3^(m+1)) ((3*(k:ℝ)+2)/3^(m+1)) := by
  induction m generalizing x k with
  | zero =>
    have hu := cantorSet_subset_unitInterval hx
    have hstage : x ∈ definition_2_44_stage 1 := Set.mem_iInter.mp hx 1
    rw [cantor_stage_one] at hstage
    intro hg
    norm_num at hg
    rcases lt_trichotomy k 0 with hk | hk | hk
    · have hk' : (k:ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
      linarith [hu.1,hg.2]
    · subst k
      rcases hstage with h | h <;> norm_num at hg <;> linarith [h.1,h.2,hg.1,hg.2]
    · have hk' : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
      linarith [hu.2,hg.1]
  | succ m ih =>
    rw [cantorSet_eq_union_halves] at hx
    rintro ⟨hl,hr⟩
    rcases hx with ⟨y,hy,rfl⟩ | ⟨y,hy,rfl⟩
    · apply ih y hy k
      constructor
      · apply (div_lt_iff₀ (by positivity : (0:ℝ) < 3^(m+1))).mpr
        have h := (div_lt_iff₀ (by positivity : (0:ℝ) < 3^(m+1+1))).mp hl
        rw [pow_succ] at h
        nlinarith
      · apply (lt_div_iff₀ (by positivity : (0:ℝ) < 3^(m+1))).mpr
        have h := (lt_div_iff₀ (by positivity : (0:ℝ) < 3^(m+1+1))).mp hr
        rw [pow_succ] at h
        nlinarith
    · apply ih y hy (k-2*3^m)
      constructor
      · apply (div_lt_iff₀ (by positivity : (0:ℝ) < 3^(m+1))).mpr
        have h := (div_lt_iff₀ (by positivity : (0:ℝ) < 3^(m+1+1))).mp hl
        simp only [Int.cast_sub,Int.cast_mul,Int.cast_ofNat,Int.cast_pow] at ⊢
        simp only [pow_succ] at h ⊢
        nlinarith
      · apply (lt_div_iff₀ (by positivity : (0:ℝ) < 3^(m+1))).mpr
        have h := (lt_div_iff₀ (by positivity : (0:ℝ) < 3^(m+1+1))).mp hr
        simp only [Int.cast_sub,Int.cast_mul,Int.cast_ofNat,Int.cast_pow] at ⊢
        simp only [pow_succ] at h ⊢
        nlinarith
abbrev IntegerIndexedMiddleThirdGapsAvoidCantorSet := @helper_cantor_integer_gaps

theorem cantor_gaps_avoid_set (k m : ℕ) (hm : 0 < m) :
    Disjoint definition_2_44 (Set.Ioo ((3*(k:ℝ)+1)/3^m) ((3*(k:ℝ)+2)/3^m)) := by
  rw [helper_cantor_eq,Set.disjoint_left]
  intro x hx hg
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm)
  exact helper_cantor_integer_gaps n x hx (k:ℤ) (by simpa using hg)
abbrev DisplayedTernaryGapsAvoidCantorSet := @cantor_gaps_avoid_set

theorem cantor_stage_endpoints (x : ℝ) (hx : x ∈ definition_2_44) (n : ℕ) :
    ∃ a ∈ definition_2_44, ∃ b ∈ definition_2_44,
      x ∈ Set.Icc a b ∧ b-a = 1/3^n := by
  obtain ⟨I,hI,_,a,ha,hend⟩ := cantor_stage_interval_count n
  have hm : x ∈ definition_2_44_stage n :=
    Set.mem_iInter.mp (show x ∈ cantorSet from helper_cantor_eq ▸ hx) n
  rw [ha] at hm
  obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hm
  refine ⟨a i,?_,a i+1/3^n,?_,hi,by ring⟩
  · rw [helper_cantor_eq]; exact (hend i).1
  · rw [helper_cantor_eq]; exact (hend i).2
abbrev CantorStageEndpointsRemainInCantorSet := @cantor_stage_endpoints

end Rudin.PrinciplesOfMathematicalAnalysis.Chapter02
