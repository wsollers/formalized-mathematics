import Abbott.UnderstandingAnalysis.Chapter07.Darboux

namespace Abbott.UnderstandingAnalysis.Chapter07
open Set Filter MeasureTheory
open scoped Topology
open Bruckner.ElementaryRealAnalysis.Chapter04 Bruckner.ElementaryRealAnalysis.Chapter08

variable {a b c d x y ε M : ℝ} {f g F G : ℝ → ℝ} {n m : ℕ} {p q t : ℕ → ℝ}

theorem reciprocalSums (hp : IntervalPartition 1 4 n p) :
    LowerSum (fun z => 1/z) n p = ∑ i ∈ Finset.range n, (p (i+1)-p i)*(1/p (i+1)) ∧
    UpperSum (fun z => 1/z) n p = ∑ i ∈ Finset.range n, (p (i+1)-p i)*(1/p i) := by
  have pos (i) (h : i ≤ n) : 0 < p i := by
    induction i with
    | zero => rw [hp.2.1]; norm_num
    | succ i ih => exact (ih (by omega)).trans (hp.2.2.2 i h)
  constructor <;> apply Finset.sum_congr rfl <;> intro i hi <;> have k := hp.2.2.2 i (Finset.mem_range.mp hi)
  · have l : IsLeast ((fun z : ℝ => 1/z) '' Icc (p i) (p (i+1))) (1/p (i+1)) := by
      refine ⟨⟨_,right_mem_Icc.mpr k.le,rfl⟩,?_⟩
      rintro _ ⟨z,hz,rfl⟩
      exact one_div_le_one_div_of_le ((pos i (Finset.mem_range.mp hi).le).trans_le hz.1) hz.2
    exact congrArg _ l.csInf_eq
  · have l : IsGreatest ((fun z : ℝ => 1/z) '' Icc (p i) (p (i+1))) (1/p i) := by
      refine ⟨⟨_,left_mem_Icc.mpr k.le,rfl⟩,?_⟩
      rintro _ ⟨z,hz,rfl⟩
      exact one_div_le_one_div_of_le (pos i (Finset.mem_range.mp hi).le) hz.1
    exact congrArg _ l.csSup_eq
noncomputable def cuts (i : ℕ) : ℝ := if i = 0 then 1 else if i = 1 then 3/2 else if i = 2 then 2 else 4
noncomputable def extra (i : ℕ) : ℝ := if i = 3 then 3 else cuts i

theorem exercise_7_2_2_a : IntervalPartition 1 4 3 cuts ∧
    LowerSum (fun z => 1/z) 3 cuts = 13/12 ∧ UpperSum (fun z => 1/z) 3 cuts = 11/6 ∧
    UpperSum (fun z => 1/z) 3 cuts - LowerSum (fun z => 1/z) 3 cuts = 3/4 := by
  have h : IntervalPartition 1 4 3 cuts := by
    refine ⟨by decide,rfl,by norm_num [cuts],fun i hi => ?_⟩
    interval_cases i <;> norm_num [cuts]
  refine ⟨h,?_⟩
  rw [(reciprocalSums h).1,(reciprocalSums h).2]; norm_num [Finset.sum_range_succ,cuts]
abbrev ReciprocalBounds := @exercise_7_2_2_a

theorem exercise_7_2_2_b : IntervalPartition 1 4 4 extra ∧
    UpperSum (fun z => 1/z) 4 extra - LowerSum (fun z => 1/z) 4 extra = 1/2 := by
  have h : IntervalPartition 1 4 4 extra := by
    refine ⟨by decide,rfl,by norm_num [cuts,extra],fun i hi => ?_⟩
    interval_cases i <;> norm_num [cuts,extra]
  refine ⟨h,?_⟩
  rw [(reciprocalSums h).1,(reciprocalSums h).2]; norm_num [Finset.sum_range_succ,cuts,extra]
abbrev InsertThree := @exercise_7_2_2_b

theorem exercise_7_2_2_c : ∃ p, IntervalPartition 1 4 6 p ∧
    UpperSum (fun z => 1/z) 6 p - LowerSum (fun z => 1/z) 6 p < 2/5 := by
  let z := fun i : ℕ => 1+(i:ℝ)/2
  have h : IntervalPartition 1 4 6 z := by
    refine ⟨by decide,by norm_num [z],by norm_num [z],fun i hi => ?_⟩
    unfold z; push_cast; linarith
  refine ⟨_,h,?_⟩
  rw [(reciprocalSums h).1,(reciprocalSums h).2]; norm_num [Finset.sum_range_succ,z]
abbrev FinerGrid := @exercise_7_2_2_c

theorem exercise_7_2_3_b (h : 0 < n) :
    let z := fun i : ℕ => (i:ℝ)/n
    IntervalPartition 0 1 n z ∧ LowerSum id n z = ((n:ℝ)-1)/(2*n) ∧
      UpperSum id n z = ((n:ℝ)+1)/(2*n) := by
  let z := fun i : ℕ => (i:ℝ)/n
  have hn : 0 < (n:ℝ) := by exact_mod_cast h
  have k (i : ℕ) : z i < z (i+1) := by unfold z; gcongr; omega
  have s (m : ℕ) : ∑ i ∈ Finset.range m, (i:ℝ) = (m:ℝ)*(m-1)/2 := by
    induction m with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ,ih,Nat.cast_succ]; ring
  refine ⟨⟨h,by simp,div_self hn.ne',fun i _ => k i⟩,?_,?_⟩
  · calc
      _ = ∑ i ∈ Finset.range n, (i:ℝ)/(n:ℝ)^2 := by
        apply Finset.sum_congr rfl; intro i _
        rw [image_id,csInf_Icc (k i).le]; simp [z]; field_simp; ring
      _ = _ := by rw [← Finset.sum_div,s]; field_simp
  · calc
      _ = ∑ i ∈ Finset.range n, ((i:ℝ)+1)/(n:ℝ)^2 := by
        apply Finset.sum_congr rfl; intro i _
        rw [image_id,csSup_Icc (k i).le]; simp [z]; field_simp; ring
      _ = _ := by rw [← Finset.sum_div,Finset.sum_add_distrib,s]; simp; field_simp; ring
abbrev IdentityGrid := @exercise_7_2_3_b

end Abbott.UnderstandingAnalysis.Chapter07
