import Trench.IntroductionToRealAnalysis.Chapter07.Jordan
import Trench.IntroductionToRealAnalysis.Chapter07.Iteration

noncomputable section
namespace Trench.IntroductionToRealAnalysis.Chapter07
open Lebl.BasicAnalysis2.Chapter10 MeasureTheory Set Filter
open scoped Classical Topology
variable {ι : Type} [Fintype ι] {s t : Set (X ι)} {a b : X ι} {f : X ι → ℝ}

theorem p446_l03 (a b : X ι) : p445_l23 (fun i => Icc (a i) (b i)) = Icc a b :=
  pi_univ_Icc a b

theorem p447_l11 (a b : ℝ) (u v : Plane) (l h : X (Fin 3)) :
    BoxVolume (fun _ : Fin 1 => a) (fun _ => b) = b-a ∧
    BoxVolume u v = (v 0-u 0)*(v 1-u 1) ∧
    BoxVolume l h = (h 0-l 0)*(h 1-l 1)*(h 2-l 2) := by
  simp [BoxVolume,p091_l17,Fin.prod_univ_succ,mul_assoc]

theorem p447_l09_zero (z : p447_l09 a b) : BoxVolume a b = 0 := by
  obtain ⟨i,h⟩ := z
  exact Finset.prod_eq_zero (Finset.mem_univ i) (sub_eq_zero.mpr h.symm)

abbrev p447_l29 := @p092_l45
abbrev p447_l32 := @p092_l50
abbrev p448_l36 := @exercise_7_1_1
abbrev p463_l03 := @exercise_7_1_27_b

theorem p458_l22_corrected (P : Grid ι) (f : X ι → ℝ) (s : Set (X ι)) :
    U s f P - L s f P = ∑ d,
      (sSup (f '' Block s P d) - sInf (f '' Block s P d)) * volume.real (Block s P d) := by
  simp only [sub_mul,Finset.sum_sub_distrib]; rfl

-- An identity function on two unit cells has oscillation one on both,
-- although the ambient dimension is only one.
theorem p458_l22_counterexample :
    let B := fun i : Fin 2 => Icc (i.val : ℝ) ((i.val : ℝ)+1)
    let w := fun i => (sSup (id '' B i) - sInf (id '' B i))*volume.real (B i)
    ∑ i, w i ≠ w 0 := by
  intro B w
  have e (i : Fin 2) : w i = 1 := by
    have h : (i.val : ℝ) ≤ i.val + 1 := by linarith
    simp [w,B,csSup_Icc h,csInf_Icc h,Real.volume_real_Icc_of_le h]
  norm_num [Fin.sum_univ_two,e]

theorem p463_l21 (h : ∀ x ∈ s \ t, ContinuousWithinAt f s x) :
    {x | ¬ ContinuousAt (s.indicator f) x} ⊆ t ∪ frontier s := by
  intro x hx
  by_cases k : x ∈ t
  · exact Or.inl k
  refine Or.inr ⟨Classical.byContradiction fun w => hx (outside w f),fun w => hx ?_⟩
  have v := mem_interior_iff_mem_nhds.mp w
  exact ((h x ⟨interior_subset w,k⟩).continuousAt v).congr_of_eventuallyEq
    (by filter_upwards [v] with y hy using indicator_of_mem hy f)

theorem p496_l17 (R s : Set (X ι)) (P : Grid ι) :
    U R (Chi s) P = ∑ d, if (Block R P d ∩ s).Nonempty then volume.real (Block R P d) else 0 := by
  apply Finset.sum_congr rfl
  intro d _
  let B := Block R P d
  by_cases k : (B ∩ s).Nonempty
  · obtain ⟨x,hx,m⟩ := k
    have e : IsGreatest (Chi s '' B) 1 := by
      refine ⟨⟨x,hx,indicator_of_mem m _⟩,?_⟩
      rintro _ ⟨y,_,rfl⟩
      by_cases n : y ∈ s <;> simp [Chi,p123_l08,n]
    rw [if_pos (show (B ∩ s).Nonempty from ⟨x,hx,m⟩),e.csSup_eq,one_mul]
  rw [if_neg k]
  rcases B.eq_empty_or_nonempty with z|⟨x,hx⟩
  · simp [show Block R P d = ∅ from z]
  have e : IsGreatest (Chi s '' B) 0 := by
    refine ⟨⟨x,hx,indicator_of_notMem (fun h => k ⟨x,hx,h⟩) _⟩,?_⟩
    rintro _ ⟨y,hy,rfl⟩
    exact (indicator_of_notMem (show y ∉ s from fun h => k ⟨y,hy,h⟩) _).le
  rw [e.csSup_eq,zero_mul]

theorem p496_l27 (R s : Set (X ι)) (P : Grid ι) :
    L R (Chi s) P = ∑ d, if Block R P d ⊆ s then volume.real (Block R P d) else 0 := by
  apply Finset.sum_congr rfl
  intro d _
  let B := Block R P d
  rcases B.eq_empty_or_nonempty with z|⟨x,hx⟩
  · simp [show Block R P d = ∅ from z]
  by_cases k : B ⊆ s
  · have e : IsLeast (Chi s '' B) 1 := by
      refine ⟨⟨x,hx,indicator_of_mem (k hx) _⟩,?_⟩
      rintro _ ⟨y,hy,rfl⟩
      exact (indicator_of_mem (k hy) (fun _ => (1:ℝ))).ge
    rw [if_pos k,e.csInf_eq,one_mul]
  rw [if_neg k]
  obtain ⟨y,hy,v⟩ := not_subset.mp k
  have e : IsLeast (Chi s '' B) 0 := by
    refine ⟨⟨y,hy,indicator_of_notMem v _⟩,?_⟩
    rintro _ ⟨z,_,rfl⟩
    by_cases n : z ∈ s <;> simp [Chi,p123_l08,n]
  rw [e.csInf_eq,zero_mul]

theorem p496_l34 (R s : Set (X ι)) (P : Grid ι) :
    U R (Chi s) P - L R (Chi s) P =
      ∑ d, if (Block R P d ∩ s).Nonempty ∧ (Block R P d ∩ sᶜ).Nonempty
        then volume.real (Block R P d) else 0 := by
  rw [p496_l17,p496_l27,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro d _
  rcases (Block R P d).eq_empty_or_nonempty with z|⟨x,hx⟩
  · simp [z]
  by_cases h : Block R P d ⊆ s
  · have k : ¬ (Block R P d ∩ sᶜ).Nonempty := fun ⟨_,hy,n⟩ => n (h hy)
    simp [h,k,show (Block R P d ∩ s).Nonempty from ⟨x,hx,h hx⟩]
  obtain ⟨y,hy,n⟩ := not_subset.mp h
  simp [h,show (Block R P d ∩ sᶜ).Nonempty from ⟨y,hy,n⟩]

theorem p496_l40_corrected {x : X ι} (p : x ∈ frontier s) (h : x ∈ interior (Icc a b))
    (P : Grid ι) : ∃ d, x ∈ Block (Icc a b) P d ∧
      (Block (Icc a b) P d ∩ s).Nonempty ∧ (Block (Icc a b) P d ∩ sᶜ).Nonempty := by
  have find (t : Set (X ι)) (m : x ∈ closure t) :
      ∃ d, x ∈ Block (Icc a b) P d ∧ (Block (Icc a b) P d ∩ t).Nonempty := by
    let B := Block (Icc a b) P
    let C := fun d => if (B d ∩ t).Nonempty then B d else ∅
    have c : IsClosed (⋃ d, C d) := by
      apply isClosed_iUnion_of_finite
      intro d; unfold C; split
      · exact blockClosed isClosed_Icc P d
      exact isClosed_empty
    have k : Icc a b ∩ t ⊆ ⋃ d, C d := by
      rintro y ⟨v,w⟩
      have z : y ∈ B (code P y) := inCell P v
      exact mem_iUnion.mpr ⟨code P y,by
        rw [show C (code P y) = B (code P y) from if_pos ⟨y,z,w⟩]; exact z⟩
    have u : x ∈ closure (Icc a b ∩ t) := by
      apply mem_closure_iff_nhds.mpr
      intro V hv
      obtain ⟨y,⟨z,r⟩,l⟩ := mem_closure_iff_nhds.mp m _
        (inter_mem hv (mem_interior_iff_mem_nhds.mp h))
      exact ⟨y,z,r,l⟩
    obtain ⟨d,v⟩ := mem_iUnion.mp (closure_minimal k c u)
    unfold C at v
    split at v
    · exact ⟨d,v,by assumption⟩
    contradiction
  by_cases m : x ∈ s
  · obtain ⟨d,k,v⟩ := find sᶜ (by rw [closure_compl]; exact p.2)
    exact ⟨d,k,⟨x,k,m⟩,v⟩
  obtain ⟨d,k,v⟩ := find s p.1
  exact ⟨d,k,v,x,k,m⟩

abbrev ProductOfIntervalsAsBox := @p446_l03 -- 446:3-18
abbrev LowDimensionalBoxContents := @p447_l11 -- 447:11-13
abbrev CollapsedProductIsZero := @p447_l09_zero -- 447:9-10
abbrev CellEndpointsAndVolume := @p447_l29 -- 447:18-29
abbrev GridCoversAndAdds := @p447_l32 -- 447:32-35
abbrev DegenerateBoxConvention := @p448_l36 -- 448:36-40
abbrev OscillationOverEveryCell := @p458_l22_corrected -- 458:22-27
abbrev TwoCellsInDimensionOne := @p458_l22_counterexample -- 458:22-27
abbrev IndependenceOfContainingBox := @p463_l03 -- 463:3-7
abbrev ExceptionalPointsAfterExtension := @p463_l21 -- 463:21-24
abbrev OuterIndicatorSum := @p496_l17 -- 496:17-26
abbrev InnerIndicatorSum := @p496_l27 -- 496:27-33
abbrev MixedCellDifference := @p496_l34 -- 496:34-39
abbrev FrontierInsideEnclosure := @p496_l40_corrected -- 496:39-43
end Trench.IntroductionToRealAnalysis.Chapter07
