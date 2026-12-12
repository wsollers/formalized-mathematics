import Abbott.UnderstandingAnalysis.Chapter02.MonotoneAndSeries
import Mathlib.Topology.Order.LiminfLimsup

namespace Abbott.UnderstandingAnalysis.Chapter02
open Filter
open scoped Topology

noncomputable def TailSupremum (a : ℕ+ → ℝ) (n : ℕ+) : ℝ := sSup (a '' Set.Ici n)
noncomputable def TailInfimum (a : ℕ+ → ℝ) (n : ℕ+) : ℝ := sInf (a '' Set.Ici n)

theorem TailRangeNonempty (a : ℕ+ → ℝ) (n : ℕ+) : (a '' Set.Ici n).Nonempty := ⟨a n,n,Set.mem_Ici.mpr le_rfl,rfl⟩

theorem TailRangeBounds (a : ℕ+ → ℝ) (h : BoundedSequence a) (n : ℕ+) :
    BddAbove (a '' Set.Ici n) ∧ BddBelow (a '' Set.Ici n) := by
  have hh := BoundedSequenceOrderBounds a h
  exact ⟨hh.1.mono (Set.image_subset_range _ _),hh.2.mono (Set.image_subset_range _ _)⟩

theorem exercise_2_4_7_a (a : ℕ+ → ℝ) (h : BoundedSequence a) :
    Tendsto (TailSupremum a) atTop (𝓝 (limsup a atTop)) := by
  have hu := (BoundedSequenceOrderBounds a h).1.isBoundedUnder_of_range (f := atTop)
  have hl := (BoundedSequenceOrderBounds a h).2.isBoundedUnder_of_range (f := atTop)
  rw [definition_2_2_3]
  intro ε hε
  have he : ∀ᶠ n in atTop, a n < limsup a atTop+ε/2 := eventually_lt_of_limsup_lt (by linarith) hu
  obtain ⟨N,hN⟩ := eventually_atTop.1 he
  refine ⟨N,fun n hn => ?_⟩
  have hlo : limsup a atTop ≤ TailSupremum a n := limsup_le_of_le hl.isCoboundedUnder_le
    (eventually_atTop.2 ⟨n,fun k hk => le_csSup (TailRangeBounds a h n).1 ⟨k,hk,rfl⟩⟩)
  have hhi : TailSupremum a n ≤ limsup a atTop+ε/2 := csSup_le (TailRangeNonempty a n)
    (fun _ ⟨k,hk,heq⟩ => heq ▸ (hN k (hn.trans hk)).le)
  rw [abs_lt]
  constructor <;> linarith
abbrev TailSupremaConvergeToMathlibLimsup := exercise_2_4_7_a

theorem exercise_2_4_7_b (a : ℕ+ → ℝ) (h : BoundedSequence a) :
    Tendsto (TailInfimum a) atTop (𝓝 (liminf a atTop)) := by
  have hu := (BoundedSequenceOrderBounds a h).1.isBoundedUnder_of_range (f := atTop)
  have hl := (BoundedSequenceOrderBounds a h).2.isBoundedUnder_of_range (f := atTop)
  rw [definition_2_2_3]
  intro ε hε
  have he : ∀ᶠ n in atTop, liminf a atTop-ε/2 < a n := eventually_lt_of_lt_liminf (by linarith) hl
  obtain ⟨N,hN⟩ := eventually_atTop.1 he
  refine ⟨N,fun n hn => ?_⟩
  have hhi : TailInfimum a n ≤ liminf a atTop := le_liminf_of_le hu.isCoboundedUnder_ge
    (eventually_atTop.2 ⟨n,fun k hk => csInf_le (TailRangeBounds a h n).2 ⟨k,hk,rfl⟩⟩)
  have hlo : liminf a atTop-ε/2 ≤ TailInfimum a n := le_csInf (TailRangeNonempty a n)
    (fun _ ⟨k,hk,heq⟩ => heq ▸ (hN k (hn.trans hk)).le)
  rw [abs_lt]
  constructor <;> linarith
abbrev TailInfimaConvergeToMathlibLiminf := exercise_2_4_7_b

theorem exercise_2_4_7_c_i (a : ℕ+ → ℝ) (h : BoundedSequence a) : liminf a atTop ≤ limsup a atTop :=
  liminf_le_limsup (BoundedSequenceOrderBounds a h).1.isBoundedUnder_of_range
    (BoundedSequenceOrderBounds a h).2.isBoundedUnder_of_range
abbrev LiminfDoesNotExceedLimsup := exercise_2_4_7_c_i

theorem AlternatingSignsBounded : BoundedSequence AlternatingSigns :=
  (definition_2_3_1 _).2 ⟨1,by norm_num,fun n => by simp [AlternatingSigns,abs_pow]⟩

theorem AlternatingTailExtrema (n : ℕ+) : TailSupremum AlternatingSigns n=1 ∧ TailInfimum AlternatingSigns n= -1 := by
  have ha (k : ℕ+) : |AlternatingSigns k| ≤ 1 := by simp [AlternatingSigns,abs_pow]
  have hb := TailRangeBounds AlternatingSigns AlternatingSignsBounded n
  constructor
  · apply le_antisymm
    · exact csSup_le (TailRangeNonempty _ _) (fun _ ⟨k,_,hk⟩ => hk ▸ (abs_le.mp (ha k)).2)
    · exact le_csSup hb.1 ⟨2*n,by change (n:ℕ)≤2*(n:ℕ); omega,AlternatingSignsEven n⟩
  · apply le_antisymm
    · exact csInf_le hb.2 ⟨2*n+1,by change (n:ℕ)≤2*(n:ℕ)+1; omega,AlternatingSignsOdd n⟩
    · exact le_csInf (TailRangeNonempty _ _) (fun _ ⟨k,_,hk⟩ => hk ▸ (abs_le.mp (ha k)).1)

theorem exercise_2_4_7_c_ii : liminf AlternatingSigns atTop= -1 ∧ limsup AlternatingSigns atTop=1 := by
  have h1 := exercise_2_4_7_a AlternatingSigns AlternatingSignsBounded
  have h2 := exercise_2_4_7_b AlternatingSigns AlternatingSignsBounded
  have e1 : TailSupremum AlternatingSigns=(fun _ => (1:ℝ)) := funext (fun n => (AlternatingTailExtrema n).1)
  have e2 : TailInfimum AlternatingSigns=(fun _ => (-1:ℝ)) := funext (fun n => (AlternatingTailExtrema n).2)
  rw [e1] at h1
  rw [e2] at h2
  exact ⟨tendsto_nhds_unique h2 tendsto_const_nhds,tendsto_nhds_unique h1 tendsto_const_nhds⟩
abbrev AlternatingSignsHaveStrictlySeparatedInferiorAndSuperiorLimits := exercise_2_4_7_c_ii

theorem exercise_2_4_7_d (a : ℕ+ → ℝ) (h : BoundedSequence a) :
    (liminf a atTop=limsup a atTop ↔ ∃ L, Tendsto a atTop (𝓝 L)) ∧
    ∀ L, Tendsto a atTop (𝓝 L) → liminf a atTop=L ∧ limsup a atTop=L := by
  refine ⟨⟨fun he => ?_,?_⟩,fun L hL => ⟨hL.liminf_eq,hL.limsup_eq⟩⟩
  · exact ⟨limsup a atTop,tendsto_of_liminf_eq_limsup he rfl
      (BoundedSequenceOrderBounds a h).1.isBoundedUnder_of_range
      (BoundedSequenceOrderBounds a h).2.isBoundedUnder_of_range⟩
  · rintro ⟨L,hL⟩
    rw [hL.liminf_eq,hL.limsup_eq]
abbrev EqualInferiorAndSuperiorLimitsCharacterizeConvergence := exercise_2_4_7_d

end Abbott.UnderstandingAnalysis.Chapter02
