import Bartle.RealAnalysis.Chapter02.Bounds
import Bartle.RealAnalysis.Chapter02.Order

/-! §2.3. One-sided bounds, finite insertion and comparison. -/
namespace Bartle.RealAnalysis.Chapter02
noncomputable section
open Set

theorem exercise_2_3_1 : BddBelow (Ici (0 : ℝ)) ∧ ¬ BddAbove (Ici (0 : ℝ)) ∧
    IsGLB (Ici (0 : ℝ)) 0 :=
  ⟨isGLB_Ici.bddBelow,fun hb =>
    p048_l23.2.2.1.2 (property_2_3_6 _ ⟨0,mem_Ici.mpr le_rfl⟩ hb),isGLB_Ici⟩

theorem hint_2_3_1 (v : ℝ) (h : 0 < v) : v/2 ∈ Ici (0 : ℝ) ∧ v/2 < v :=
  ⟨(half_pos h).le,half_lt_self h⟩

theorem exercise_2_3_2 : BddBelow (Ioi (0 : ℝ)) ∧ IsGLB (Ioi (0 : ℝ)) 0 ∧
    ¬ BddAbove (Ioi (0 : ℝ)) ∧ ¬ ∃ u, IsLUB (Ioi (0 : ℝ)) u := by
  have h : ¬ BddAbove (Ioi (0 : ℝ)) := by
    rintro ⟨u,hu⟩
    have k := hu (show max u 0+1 ∈ Ioi (0 : ℝ) by rw [mem_Ioi]; linarith [le_max_right u 0])
    linarith [le_max_left u 0]
  exact ⟨isGLB_Ioi.bddBelow,isGLB_Ioi,h,fun ⟨_,hu⟩ => h hu.bddAbove⟩

def exercise_2_3_3_set := (fun n : ℕ => 1/(n : ℝ)) '' Ioi 0

theorem exercise_2_3_3 : IsGreatest exercise_2_3_3_set 1 ∧
    ∃ l, IsGLB exercise_2_3_3_set l ∧ 0 ≤ l := by
  have h : (1 : ℝ) ∈ exercise_2_3_3_set := ⟨1,by exact Nat.one_pos,by simp⟩
  have hl : (0 : ℝ) ∈ lowerBounds exercise_2_3_3_set := by
    rintro _ ⟨n,_,rfl⟩
    positivity
  obtain ⟨_,_,hi⟩ := p049_l54 _ ⟨_,h⟩ ⟨_,hl⟩
  refine ⟨⟨h,?_⟩,⟨_,hi,hi.2 hl⟩⟩
  rintro _ ⟨n,hn,rfl⟩
  have he : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n from hn)
  simpa using one_div_le_one_div_of_le zero_lt_one he

theorem exercise_2_3_4 :
    let S := (fun n : ℕ => 1-(-1 : ℝ)^n/n) '' Ioi 0
    IsLeast S (1/2) ∧ IsGreatest S 2 := by
  have h (n : ℕ) (hn : 0 < n) :
      1/2 ≤ 1-(-1 : ℝ)^n/n ∧ 1-(-1 : ℝ)^n/n ≤ 2 := by
    by_cases he : n = 1
    · subst n; norm_num
    have h2 : (2 : ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
    have hp : (0 : ℝ) < n := by positivity
    have ha : |(-1 : ℝ)^n/n| ≤ 1/2 := by
      rw [abs_div,abs_pow,abs_neg,abs_one,one_pow,abs_of_pos hp]
      exact one_div_le_one_div_of_le (by norm_num) h2
    rw [abs_le] at ha
    constructor <;> linarith
  refine ⟨⟨⟨2,by decide,by norm_num⟩,?_⟩,⟨⟨1,by decide,by norm_num⟩,?_⟩⟩ <;>
    rintro _ ⟨n,hn,rfl⟩
  · exact (h n hn).1
  · exact (h n hn).2

theorem exercise_2_3_5 (S : Set ℝ) (h : S.Nonempty) (b : BddBelow S) :
    sInf S = -sSup ((fun x => -x) '' S) := by
  obtain ⟨u,hu,hl⟩ := p049_l54 S h b
  rw [hu.csSup_eq (h.image _),hl.csInf_eq h]

theorem exercise_2_3_6 (S : Set ℝ) (u : ℝ) (h : u ∈ S) (hu : u ∈ upperBounds S) :
    IsLUB S u := ⟨hu,fun _ hv => hv h⟩

theorem exercise_2_3_7 (S : Set ℝ) (u : ℝ) : u ∈ upperBounds S ↔ ∀ t > u, t ∉ S :=
  ⟨fun h _ k e => k.not_ge (h e),fun h x hx => le_of_not_gt fun k => h x k hx⟩

theorem exercise_2_3_8 (S : Set ℝ) (u : ℝ) (hu : IsLUB S u) (n : ℕ) (hn : 0 < n) :
    u-1/n ∉ upperBounds S ∧ u+1/n ∈ upperBounds S := by
  have h : (0 : ℝ) < 1/n := by positivity
  exact ⟨fun k => (sub_lt_self u h).not_ge (hu.2 k),
    fun _ hx => (hu.1 hx).trans (le_add_of_nonneg_right h.le)⟩

theorem hint_2_3_9 (A B : Set ℝ) (u : ℝ) :
    u ∈ upperBounds (A ∪ B) ↔ u ∈ upperBounds A ∧ u ∈ upperBounds B :=
  ⟨fun h => ⟨fun _ hx => h (.inl hx),fun _ hx => h (.inr hx)⟩,
    fun h _ hx => hx.elim (fun p => h.1 p) (fun p => h.2 p)⟩

theorem exercise_2_3_9_bounded (A B : Set ℝ) (ba : definition_2_3_1_c A) (bb : definition_2_3_1_c B) :
    definition_2_3_1_c (A ∪ B) :=
  ⟨bddAbove_union.mpr ⟨ba.1,bb.1⟩,bddBelow_union.mpr ⟨ba.2,bb.2⟩⟩

theorem exercise_2_3_9 (A B : Set ℝ) (ha : A.Nonempty) (hb : B.Nonempty)
    (ba : definition_2_3_1_c A) (bb : definition_2_3_1_c B) :
    definition_2_3_1_c (A ∪ B) ∧ IsLUB (A ∪ B) (max (sSup A) (sSup B)) ∧
    IsLUB {sSup A,sSup B} (max (sSup A) (sSup B)) :=
  ⟨exercise_2_3_9_bounded _ _ ba bb,
    (isLUB_csSup ha ba.1).union (isLUB_csSup hb bb.1),isLUB_pair⟩

theorem exercise_2_3_10 (S T : Set ℝ) (b : definition_2_3_1_c S) (h : T.Nonempty) (k : T ⊆ S) :
    sInf S ≤ sInf T ∧ sInf T ≤ sSup T ∧ sSup T ≤ sSup S := by
  have ht := isGLB_csInf h (b.2.mono k)
  have hu := isLUB_csSup h (b.1.mono k)
  exact ⟨ht.2 (fun _ hx => csInf_le b.2 (k hx)),isGLB_le_isLUB ht hu h,
    hu.2 (fun _ hx => le_csSup b.1 (k hx))⟩

theorem exercise_2_3_11 (S : Set ℝ) (s u : ℝ) (hs : IsLUB S s) (h : s ∈ S) (_k : u ∉ S) :
    IsGreatest (S ∪ {u}) (max s u) ∧ IsLUB {s,u} (max s u) :=
  ⟨by rw [union_singleton,max_comm]; exact (show IsGreatest S s from ⟨h,hs.1⟩).insert u,
    isLUB_pair⟩

theorem exercise_2_3_12 (S : Set ℝ) (hf : S.Finite) (h : S.Nonempty) : sSup S ∈ S := by
  induction S,hf using Set.Finite.induction_on with
  | empty => exact (not_nonempty_empty h).elim
  | @insert a S ha hf ih =>
    rcases S.eq_empty_or_nonempty with he|hne
    · subst S; simp
    have hu := (exercise_2_3_11 S _ a (isLUB_csSup hne hf.bddAbove) (ih hne) ha).1
    rw [union_singleton] at hu
    rw [hu.isLUB.csSup_eq h]
    exact hu.1

theorem exercise_2_3_13 (S : Set ℝ) (u : ℝ) : u ∈ upperBounds S ↔ ∀ s ∈ S, s ≤ u :=
  p048_l41 S u

theorem exercise_2_3_14 (S : Set ℝ) (u : ℝ) :
    ((∀ v ∈ upperBounds S, u ≤ v) ↔ ∀ z < u, z ∉ upperBounds S) ∧
    ((∀ z < u, z ∉ upperBounds S) ↔ ∀ z < u, ∃ s ∈ S, z < s) ∧
    ((∀ z < u, ∃ s ∈ S, z < s) ↔ ∀ ε > 0, ∃ s ∈ S, u-ε < s) := p048_l44 S u

theorem exercise_2_3_15 (S : Set ℝ) (u : ℝ) :
    IsLUB S u ↔ (∀ s ∈ S, s ≤ u) ∧ ∀ v < u, ∃ s ∈ S, v < s := lemma_2_3_3 S u

abbrev NonnegativeRay := @exercise_2_3_1
abbrev RejectPositiveLower := @hint_2_3_1
abbrev PositiveRay := @exercise_2_3_2
abbrev Reciprocals := @exercise_2_3_3_set
abbrev ReciprocalExtrema := @exercise_2_3_3
abbrev AlternatingReciprocals := @exercise_2_3_4
abbrev InfimumByNegation := @exercise_2_3_5
abbrev AttainedBound := @exercise_2_3_6
abbrev UpperRayExclusion := @exercise_2_3_7
abbrev ReciprocalTests := @exercise_2_3_8
abbrev UnionUpperTests := @hint_2_3_9
abbrev UnionBoundedness := @exercise_2_3_9_bounded
abbrev UnionBounds := @exercise_2_3_9
abbrev SubsetBounds := @exercise_2_3_10
abbrev AdjoinPoint := @exercise_2_3_11
abbrev FiniteSupremumMember := @exercise_2_3_12
abbrev UnfoldUpperBound := @exercise_2_3_13
abbrev FourLeastnessTests := @exercise_2_3_14
abbrev DetailedCutProof := @exercise_2_3_15

end

end Bartle.RealAnalysis.Chapter02
