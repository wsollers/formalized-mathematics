import Abbott.UnderstandingAnalysis.Chapter07.NullSets

namespace Abbott.UnderstandingAnalysis.Chapter07
open Set Filter MeasureTheory
open scoped Topology
open Bruckner.ElementaryRealAnalysis.Chapter04 Bruckner.ElementaryRealAnalysis.Chapter08

variable {a b c d x y ε M : ℝ} {f g F G : ℝ → ℝ} {n m : ℕ} {p q t : ℕ → ℝ}

open Bruckner.ElementaryRealAnalysis.Chapter05 (RealCharacteristic)
open Bruckner.ElementaryRealAnalysis.Chapter06

theorem example_7_3_3_bounds (hp : IntervalPartition 0 1 n p) :
    LowerSum (RealCharacteristic RationalPoints) n p = 0 ∧
    UpperSum (RealCharacteristic RationalPoints) n p = 1 := by
  let f := RealCharacteristic RationalPoints
  have h : GloballyBoundedOn f (Icc 0 1) := ⟨1,fun z _ => charBound _ z⟩
  obtain ⟨l,_,u⟩ := exercise_8_2_17_c h hp
  obtain ⟨t,ht,_,w⟩ := (p535_l10 hp).1
  obtain ⟨q,hq,_,v⟩ := (p535_l10 hp).2
  have hl : 0 ≤ sInf (f '' Icc 0 1) := by
    apply le_csInf ((nonempty_Icc.mpr zero_le_one).image _)
    rintro _ ⟨z,_,rfl⟩
    exact indicator_nonneg (fun _ _ => zero_le_one) _
  have hu : sSup (f '' Icc 0 1) ≤ 1 := by
    apply csSup_le ((nonempty_Icc.mpr zero_le_one).image _)
    rintro _ ⟨z,_,rfl⟩
    exact (le_abs_self _).trans (charBound _ z)
  simp only [sub_zero,mul_one] at l u
  exact ⟨le_antisymm ((exercise_8_2_17_d h hp hq).1.trans_eq v) (hl.trans l),
    le_antisymm (u.trans hu) (w.symm.trans_le (exercise_8_2_17_d h hp ht).2)⟩
abbrev DirichletSums := @example_7_3_3_bounds

theorem exercise_7_4_11_neg : ∃ f : ℝ → ℝ, GloballyBoundedOn f (Icc 0 1) ∧
    -UpperIntegral f 0 1 < UpperIntegral (fun z => -f z) 0 1 := by
  let f := RealCharacteristic RationalPoints
  have h : GloballyBoundedOn f (Icc 0 1) := ⟨1,fun z _ => charBound _ z⟩
  have k : GloballyBoundedOn (fun z => -f z) (Icc 0 1) :=
    ⟨1,fun z _ => (abs_neg _).trans_le (charBound _ z)⟩
  refine ⟨f,h,lt_of_lt_of_le (b := 0) (neg_neg_of_pos (zero_lt_one.trans_le ?_)) ?_⟩
  · apply (darbouxIntegralBounds zero_lt_one h).2.2
    rintro _ ⟨n,p,hp,rfl⟩
    exact (example_7_3_3_bounds hp).2.ge
  · apply (darbouxIntegralBounds zero_lt_one k).2.2
    rintro _ ⟨n,p,hp,rfl⟩
    obtain ⟨t,ht,_,v⟩ := (p535_l10 hp).2
    apply le_trans _ (exercise_8_2_17_d k hp ht).2
    have e : TaggedSum (fun z => -f z) n p t = -TaggedSum f n p t := by
      simp only [TaggedSum,p510_l19,mul_neg,Finset.sum_neg_distrib]
    rw [e,show TaggedSum f n p t = 0 from v,neg_zero]
abbrev UpperNegationFailure := @exercise_7_4_11_neg

end Abbott.UnderstandingAnalysis.Chapter07
