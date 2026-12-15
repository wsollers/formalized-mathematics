import Bartle.RealAnalysis.Chapter05.IntervalExercises
import Bartle.RealAnalysis.Chapter05.CombinationExercises
import Bartle.RealAnalysis.Chapter04.Sides

namespace Bartle.RealAnalysis.Chapter05
noncomputable section
open Set Filter Topology Chapter03 Chapter04
open scoped Classical
variable {A : Set ℝ} {c x y a b : ℝ} {f g : ℝ → ℝ}

abbrev p161_l25 (f : ℝ → ℝ) (A : Set ℝ) := MonotoneOn f A
abbrev p161_l26 (f : ℝ → ℝ) (A : Set ℝ) := StrictMonoOn f A
abbrev p161_l27 (f : ℝ → ℝ) (A : Set ℝ) := AntitoneOn f A
abbrev p161_l29 (f : ℝ → ℝ) (A : Set ℝ) := StrictAntiOn f A
abbrev p161_l32 (f : ℝ → ℝ) (A : Set ℝ) := MonotoneOn f A ∨ AntitoneOn f A
abbrev p161_l33 (f : ℝ → ℝ) (A : Set ℝ) := StrictMonoOn f A ∨ StrictAntiOn f A
theorem p161_l36 : (MonotoneOn f A → AntitoneOn (-f) A) ∧ (AntitoneOn f A → MonotoneOn (-f) A) :=
  ⟨fun h _ i _ j e => neg_le_neg (h i j e),fun h _ i _ j e => neg_le_neg (h i j e)⟩

abbrev before (A : Set ℝ) (c : ℝ) := (A ∩ Iio c).Nonempty
abbrev after (A : Set ℝ) (c : ℝ) := (A ∩ Ioi c).Nonempty
abbrev Lvals (f : ℝ → ℝ) (A : Set ℝ) (c : ℝ) := f '' (A ∩ Iio c)
abbrev Rvals (f : ℝ → ℝ) (A : Set ℝ) (c : ℝ) := f '' (A ∩ Ioi c)
theorem boundL (m : MonotoneOn f A) (h : c ∈ A) : f c ∈ upperBounds (Lvals f A c) := by
  rintro _ ⟨x,⟨hx,e⟩,rfl⟩; exact m hx h (le_of_lt e)
theorem boundR (m : MonotoneOn f A) (h : c ∈ A) : f c ∈ lowerBounds (Rvals f A c) := by
  rintro _ ⟨x,⟨hx,e⟩,rfl⟩; exact m h hx (le_of_lt e)
theorem approachingLeft (i : OrdConnected A) (h : c ∈ A) (l : before A c) : Accum (A ∩ Iio c) c := by
  obtain ⟨x,hx,e⟩ := l
  exact accumMono (openIntervalAccum e (right_mem_Icc.mpr (le_of_lt e))) fun _ u =>
    ⟨i.out hx h (Ioo_subset_Icc_self u),u.2⟩
theorem approachingRight (i : OrdConnected A) (h : c ∈ A) (r : after A c) : Accum (A ∩ Ioi c) c := by
  obtain ⟨x,hx,e⟩ := r
  exact accumMono (openIntervalAccum e (left_mem_Icc.mpr (le_of_lt e))) fun _ u =>
    ⟨i.out h hx (Ioo_subset_Icc_self u),u.1⟩

theorem theorem_5_6_1_i (m : MonotoneOn f A) (h : c ∈ A) (l : before A c) :
    BddAbove (Lvals f A c) ∧ Tendsto f (fromLeft A c) (𝓝 (sSup (Lvals f A c))) := by
  refine ⟨⟨_,boundL m h⟩,Metric.tendsto_nhds.mpr fun ε he => leftWindow.mpr ?_⟩
  obtain ⟨_,⟨y,⟨hy,e⟩,rfl⟩,u⟩ := exists_lt_of_lt_csSup (l.image f) (sub_lt_self _ he)
  refine ⟨c-y,sub_pos.mpr e,fun x hx p q => ?_⟩
  rw [Real.dist_eq,abs_lt]
  have v := le_csSup ⟨_,boundL m h⟩ (mem_image_of_mem f (show x ∈ A ∩ Iio c from ⟨hx,sub_pos.mp p⟩))
  constructor <;> linarith [m hy hx (by linarith)]
theorem theorem_5_6_1_ii (m : MonotoneOn f A) (h : c ∈ A) (r : after A c) :
    BddBelow (Rvals f A c) ∧ Tendsto f (fromRight A c) (𝓝 (sInf (Rvals f A c))) := by
  refine ⟨⟨_,boundR m h⟩,Metric.tendsto_nhds.mpr fun ε he => rightWindow.mpr ?_⟩
  obtain ⟨_,⟨y,⟨hy,e⟩,rfl⟩,u⟩ := exists_lt_of_csInf_lt (r.image f) (lt_add_of_pos_right _ he)
  refine ⟨y-c,sub_pos.mpr e,fun x hx p q => ?_⟩
  rw [Real.dist_eq,abs_lt]
  have v := csInf_le ⟨_,boundR m h⟩ (mem_image_of_mem f (show x ∈ A ∩ Ioi c from ⟨hx,sub_pos.mp p⟩))
  constructor <;> linarith [m hx hy (by linarith)]
theorem p161_l39 (m : AntitoneOn f A) (h : c ∈ A) :
    (before A c → Tendsto f (fromLeft A c) (𝓝 (-sSup (Lvals (-f) A c)))) ∧
    (after A c → Tendsto f (fromRight A c) (𝓝 (-sInf (Rvals (-f) A c)))) := by
  have n := p161_l36.2 m
  exact ⟨fun l => by simpa using (theorem_5_6_1_i n h l).2.neg,
    fun r => by simpa using (theorem_5_6_1_ii n h r).2.neg⟩

theorem matching : ContinuousWithinAt f A c ↔
    Tendsto f (fromLeft A c) (𝓝 (f c)) ∧ Tendsto f (fromRight A c) (𝓝 (f c)) := by
  rw [continuousWithinAt_iff_continuous_left'_right',puncture,puncture] <;> rfl
theorem corollary_5_6_2 (i : OrdConnected A) (m : MonotoneOn f A) (h : c ∈ A)
    (l : before A c) (r : after A c) :
    (ContinuousWithinAt f A c ↔ Tendsto f (fromLeft A c) (𝓝 (f c)) ∧ Tendsto f (fromRight A c) (𝓝 (f c))) ∧
    (ContinuousWithinAt f A c ↔ sSup (Lvals f A c) = f c ∧ f c = sInf (Rvals f A c)) := by
  haveI : (fromLeft A c).NeBot := accPt_principal_iff_nhdsWithin.mp (approachingLeft i h l)
  haveI : (fromRight A c).NeBot := accPt_principal_iff_nhdsWithin.mp (approachingRight i h r)
  have L := (theorem_5_6_1_i m h l).2
  have R := (theorem_5_6_1_ii m h r).2
  refine ⟨matching,matching.trans ⟨fun t => ⟨tendsto_nhds_unique L t.1,tendsto_nhds_unique t.2 R⟩,?_⟩⟩
  exact fun t => ⟨by rwa [t.1] at L,by rwa [← t.2] at R⟩

def p162_l33 (f : ℝ → ℝ) (A : Set ℝ) (c : ℝ) :=
  (if after A c then sInf (Rvals f A c) else f c) -
  (if before A c then sSup (Lvals f A c) else f c)
abbrev jump := p162_l33
abbrev low (f : ℝ → ℝ) (A : Set ℝ) (c : ℝ) := if before A c then sSup (Lvals f A c) else f c
abbrev high (f : ℝ → ℝ) (A : Set ℝ) (c : ℝ) := if after A c then sInf (Rvals f A c) else f c
theorem figure_5_6_1 (m : MonotoneOn f A) (h : c ∈ A) :
    low f A c ≤ f c ∧ f c ≤ high f A c ∧ 0 ≤ jump f A c := by
  have u : low f A c ≤ f c := by
    unfold low; split
    · exact csSup_le (Set.Nonempty.image _ ‹before A c›) (boundL m h)
    exact le_rfl
  have v : f c ≤ high f A c := by
    unfold high; split
    · exact le_csInf (Set.Nonempty.image _ ‹after A c›) (boundR m h)
    exact le_rfl
  exact ⟨u,v,sub_nonneg.mpr (u.trans v)⟩
theorem p162_l37 (i : OrdConnected A) (m : MonotoneOn f A) (h : c ∈ A)
    (l : before A c) (r : after A c) {L R : ℝ}
    (p : Tendsto f (fromLeft A c) (𝓝 L)) (q : Tendsto f (fromRight A c) (𝓝 R)) :
    jump f A c = R-L ∧ R-L = sInf (Rvals f A c)-sSup (Lvals f A c) := by
  haveI : (fromLeft A c).NeBot := accPt_principal_iff_nhdsWithin.mp (approachingLeft i h l)
  haveI : (fromRight A c).NeBot := accPt_principal_iff_nhdsWithin.mp (approachingRight i h r)
  rw [tendsto_nhds_unique p (theorem_5_6_1_i m h l).2,tendsto_nhds_unique q (theorem_5_6_1_ii m h r).2]
  simp [jump,p162_l33,l,r]
theorem lowLimit (m : MonotoneOn f A) (h : c ∈ A) :
    Tendsto f (fromLeft A c) (𝓝 (low f A c)) := by
  by_cases l : before A c
  · simpa [low,l] using (theorem_5_6_1_i m h l).2
  apply p109_l47
  intro k
  obtain ⟨x,hx,_⟩ := definition_4_1_1.mp k 1 zero_lt_one
  exact l ⟨x,hx⟩
theorem highLimit (m : MonotoneOn f A) (h : c ∈ A) :
    Tendsto f (fromRight A c) (𝓝 (high f A c)) := by
  by_cases r : after A c
  · simpa [high,r] using (theorem_5_6_1_ii m h r).2
  apply p109_l47
  intro k
  obtain ⟨x,hx,_⟩ := definition_4_1_1.mp k 1 zero_lt_one
  exact r ⟨x,hx⟩
theorem theorem_5_6_3 (i : OrdConnected A) (m : MonotoneOn f A) (h : c ∈ A) :
    ContinuousWithinAt f A c ↔ jump f A c = 0 := by
  change ContinuousWithinAt f A c ↔ high f A c-low f A c = 0
  rw [matching]
  have L := lowLimit m h
  have R := highLimit m h
  constructor
  · intro t
    have l : low f A c = f c := by
      by_cases q : before A c
      · haveI : (fromLeft A c).NeBot := accPt_principal_iff_nhdsWithin.mp (approachingLeft i h q)
        exact tendsto_nhds_unique L t.1
      simp [low,q]
    have r : high f A c = f c := by
      by_cases q : after A c
      · haveI : (fromRight A c).NeBot := accPt_principal_iff_nhdsWithin.mp (approachingRight i h q)
        exact tendsto_nhds_unique R t.2
      simp [high,q]
    rw [l,r,sub_self]
  · intro e
    obtain ⟨l,r,_⟩ := figure_5_6_1 m h
    rw [show low f A c = f c by linarith] at L
    rw [show high f A c = f c by linarith] at R
    exact ⟨L,R⟩
theorem p162_l25 (i : OrdConnected A) (m : MonotoneOn f A) (h : IsLeast A a) (r : after A a) :
    (ContinuousWithinAt f A a ↔ f a = sInf (Rvals f A a)) ∧
    (ContinuousWithinAt f A a ↔ Tendsto f (fromRight A a) (𝓝 (f a))) := by
  have n : ¬ before A a := fun ⟨_,hx,t⟩ => (h.2 hx).not_gt t
  have L := lowLimit m h.1
  simp only [low,if_neg n] at L
  exact ⟨by simp [theorem_5_6_3 i m h.1,jump,p162_l33,n,r,sub_eq_zero] <;> grind,
    matching.trans (and_iff_right L)⟩
theorem p162_l30 (i : OrdConnected A) (m : MonotoneOn f A) (h : IsGreatest A b) (l : before A b) :
    (ContinuousWithinAt f A b ↔ f b = sSup (Lvals f A b)) ∧
    (ContinuousWithinAt f A b ↔ Tendsto f (fromLeft A b) (𝓝 (f b))) := by
  have n : ¬ after A b := fun ⟨_,hx,t⟩ => (h.2 hx).not_gt t
  have R := highLimit m h.1
  simp only [high,if_neg n] at R
  exact ⟨by simp [theorem_5_6_3 i m h.1,jump,p162_l33,n,l,sub_eq_zero],matching.trans (and_iff_left R)⟩
theorem p162_l32 (i : OrdConnected A) (m : AntitoneOn f A) (h : c ∈ A) :
    ContinuousWithinAt f A c ↔ jump (-f) A c = 0 :=
  (show ContinuousWithinAt f A c ↔ ContinuousWithinAt (-f) A c from
    ⟨fun t => t.neg,fun t => by simpa using t.neg⟩).trans (theorem_5_6_3 i (p161_l36.2 m) h)

theorem p161_l44 :
    let f : ℝ → ℝ := fun x => if x ≤ 1 then 0 else 1
    MonotoneOn f (Icc 0 2) ∧ ¬ ContinuousWithinAt f (Icc 0 2) 1 := by
  refine ⟨fun x _ y _ e => by dsimp; split_ifs <;> grind,fun p => ?_⟩
  obtain ⟨d,hd,D⟩ := (definition_5_1_1 (by norm_num : (1:ℝ) ∈ Icc 0 2)).mp p 1 zero_lt_one
  obtain ⟨x,l,r⟩ := exists_between (lt_min (by norm_num : (1:ℝ)<2) (lt_add_of_pos_right 1 hd))
  have t := D x ⟨by linarith,(lt_min_iff.mp r).1.le⟩ (by rw [abs_lt]; constructor <;> linarith [(lt_min_iff.mp r).2])
  norm_num [l.not_ge] at t

abbrev IncreasingOnSet := @p161_l25
abbrev StrictIncreasing := @p161_l26
abbrev DecreasingOnSet := @p161_l27
abbrev StrictDecreasing := @p161_l29
abbrev MonotoneOnSet := @p161_l32
abbrev StrictEitherDirection := @p161_l33
abbrev NegateDirection := @p161_l36
abbrev IncreasingLeftLimit := @theorem_5_6_1_i
abbrev IncreasingRightLimit := @theorem_5_6_1_ii
abbrev DecreasingTraces := @p161_l39
abbrev MatchingTraces := @corollary_5_6_2
abbrev JumpHeight := @p162_l33
abbrev JumpDiagram := @figure_5_6_1
abbrev JumpFormula := @p162_l37
abbrev ZeroJump := @theorem_5_6_3
abbrev LeftEndpointCriterion := @p162_l25
abbrev RightEndpointCriterion := @p162_l30
abbrev DecreasingCriteria := @p162_l32
abbrev MonotoneStep := @p161_l44

end
end Bartle.RealAnalysis.Chapter05
