import Abbott.UnderstandingAnalysis.Chapter07.Properties

namespace Abbott.UnderstandingAnalysis.Chapter07
open Set Filter MeasureTheory
open scoped Topology
open Bruckner.ElementaryRealAnalysis.Chapter04 Bruckner.ElementaryRealAnalysis.Chapter08

variable {a b c d x y ε M : ℝ} {f g F G : ℝ → ℝ} {n m : ℕ} {p q t : ℕ → ℝ}

theorem imageBounds {A : Set ℝ} (h : GloballyBoundedOn f A) :
    BddBelow (f '' A) ∧ BddAbove (f '' A) := by
  obtain ⟨K,t⟩ := h
  constructor
  · refine ⟨-K,?_⟩; rintro _ ⟨z,hz,rfl⟩; exact (abs_le.mp (t _ hz)).1
  · refine ⟨K,?_⟩; rintro _ ⟨z,hz,rfl⟩; exact (abs_le.mp (t _ hz)).2

theorem exercise_7_4_1_a {A : Set ℝ} (h : GloballyBoundedOn f A) :
    sSup ((fun z => |f z|) '' A) - sInf ((fun z => |f z|) '' A) ≤
      sSup (f '' A) - sInf (f '' A) := by
  rcases A.eq_empty_or_nonempty with e|k
  · simp [e]
  rw [sub_le_iff_le_add]
  apply csSup_le (k.image _)
  rintro _ ⟨u,hu,rfl⟩
  rw [← sub_le_iff_le_add']
  apply le_csInf (k.image _)
  rintro _ ⟨v,hv,rfl⟩
  obtain ⟨l,r⟩ := imageBounds h
  have mu := mem_image_of_mem f hu
  have mv := mem_image_of_mem f hv
  exact sub_le_comm.mp ((abs_sub_abs_le_abs_sub _ _).trans (abs_le.mpr
    ⟨by linarith [csInf_le l mu,le_csSup r mv],sub_le_sub (le_csSup r mu) (csInf_le l mv)⟩))
abbrev AbsoluteOscillation := @exercise_7_4_1_a

theorem cellExtrema (h : GloballyBoundedOn f (Icc a b)) (hp : IntervalPartition a b n p)
    {i : ℕ} (hi : i < n) (hz : x ∈ Icc (p i) (p (i+1))) :
    f x ∈ Icc (sInf (f '' Icc (p i) (p (i+1)))) (sSup (f '' Icc (p i) (p (i+1)))) := by
  obtain ⟨K,r⟩ := h
  obtain ⟨l,u⟩ := imageBounds (f := f) (A := Icc (p i) (p (i+1)))
    ⟨K,fun z h => r z (cellSubset hp hi h)⟩
  exact ⟨csInf_le l (mem_image_of_mem _ hz),le_csSup u (mem_image_of_mem _ hz)⟩

theorem exercise_7_4_5_a (h : GloballyBoundedOn f (Icc a b)) (k : GloballyBoundedOn g (Icc a b))
    (hp : IntervalPartition a b n p) :
    UpperSum (fun z => f z + g z) n p ≤ UpperSum f n p + UpperSum g n p ∧
    LowerSum f n p + LowerSum g n p ≤ LowerSum (fun z => f z + g z) n p := by
  simp only [UpperSum,LowerSum,p517_l23,p517_l29,← Finset.sum_add_distrib]
  constructor
  · refine Finset.sum_le_sum fun i hi => ?_
    have r := Finset.mem_range.mp hi
    have w := (hp.2.2.2 i r).le
    rw [← mul_add]
    apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr w)
    apply csSup_le ((nonempty_Icc.mpr w).image _)
    rintro _ ⟨z,hz,rfl⟩
    exact add_le_add (cellExtrema h hp r hz).2 (cellExtrema k hp r hz).2
  · refine Finset.sum_le_sum fun i hi => ?_
    have r := Finset.mem_range.mp hi
    have w := (hp.2.2.2 i r).le
    rw [← mul_add]
    apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr w)
    apply le_csInf ((nonempty_Icc.mpr w).image _)
    rintro _ ⟨z,hz,rfl⟩
    exact add_le_add (cellExtrema h hp r hz).1 (cellExtrema k hp r hz).1
abbrev SumSubadditivity := @exercise_7_4_5_a

theorem exercise_7_4_5_a_strict : ∃ p : ℕ → ℝ, IntervalPartition 0 1 1 p ∧
    UpperSum (fun z => z + (1-z)) 1 p < UpperSum id 1 p + UpperSum (fun z => 1-z) 1 p := by
  refine ⟨fun i => i,by norm_num [IntervalPartition,p268_l04],?_⟩
  have r : (fun z : ℝ => 1-z) '' Icc (0:ℝ) 1 = Icc (0:ℝ) 1 := by
    ext z
    constructor
    · rintro ⟨y,⟨l,u⟩,rfl⟩; constructor <;> linarith
    · rintro ⟨l,u⟩; exact ⟨1-z,⟨by linarith,by linarith⟩,by ring⟩
  have e : (fun z : ℝ => z + (1-z)) = fun _ => 1 := by ext; ring
  rw [e]
  norm_num [UpperSum,p517_l23,r,csSup_Icc zero_le_one,(nonempty_Icc.mpr (zero_le_one : (0:ℝ) ≤ 1)).image_const]
abbrev CancellationStrict := @exercise_7_4_5_a_strict

end Abbott.UnderstandingAnalysis.Chapter07
