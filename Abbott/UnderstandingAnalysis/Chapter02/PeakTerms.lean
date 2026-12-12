import Abbott.UnderstandingAnalysis.Chapter02.Subsequences

namespace Abbott.UnderstandingAnalysis.Chapter02
open Filter
open scoped Topology

def definition_P078L017 (a : ℕ+ → ℝ) (m : ℕ+) : Prop := ∀ n ≥ m, a n ≤ a m
abbrev PeakTerm := definition_P078L017

noncomputable def FinitePeaks (K : ℕ) (n : ℕ+) : ℝ :=
  if (n:ℕ) ≤ K then 1 else -1/(n:ℝ)

theorem FinitePeaksCharacterization (K : ℕ) (n : ℕ+) :
    PeakTerm (FinitePeaks K) n ↔ (n:ℕ) ≤ K := by
  constructor
  · intro h
    by_contra hn
    have hn1 : ¬ ((n+1:ℕ+):ℕ) ≤ K := by change ¬ (n:ℕ)+1 ≤ K; omega
    have hh := h (n+1) (by change (n:ℕ)≤(n:ℕ)+1; omega)
    change (if ((n+1:ℕ+):ℕ) ≤ K then 1 else -1/((n+1:ℕ+):ℝ)) ≤
      (if (n:ℕ) ≤ K then 1 else -1/(n:ℝ)) at hh
    rw [if_neg hn1,if_neg hn] at hh
    norm_num only [PNat.add_coe,PNat.val_ofNat,Nat.cast_add,Nat.cast_one] at hh
    have hp : (0:ℝ)<(n:ℝ) := by positivity
    have hlt := one_div_lt_one_div_of_lt hp (by linarith : (n:ℝ)<(n:ℝ)+1)
    simp only [neg_div,one_div] at hh hlt
    linarith
  · intro hn m _
    simp only [FinitePeaks,if_pos hn]
    split
    · exact le_rfl
    · have hp : (0:ℝ)<(m:ℝ) := by positivity
      have : -1/(m:ℝ) < 0 := div_neg_of_neg_of_pos (by norm_num) hp
      linarith

theorem exercise_2_5_8_a_i :
    (∀ n, ¬ PeakTerm (FinitePeaks 0) n) ∧
    (∀ n, PeakTerm (FinitePeaks 1) n ↔ n=1) ∧
    (∀ n, PeakTerm (FinitePeaks 2) n ↔ n=1 ∨ n=2) := by
  simp only [FinitePeaksCharacterization]
  refine ⟨?_,?_,?_⟩
  · intro n; have := n.pos; omega
  · intro n
    have := n.pos
    constructor
    · intro hn; apply Subtype.ext; change (n:ℕ)=1; omega
    · rintro rfl; decide
  · intro n
    have := n.pos
    constructor
    · intro hn
      have he : (n:ℕ)=1 ∨ (n:ℕ)=2 := by omega
      exact he.elim (fun h => Or.inl (Subtype.ext h)) (fun h => Or.inr (Subtype.ext h))
    · rintro (rfl | rfl) <;> decide
abbrev SequencesWithZeroOneAndTwoPeakTerms := exercise_2_5_8_a_i

theorem exercise_2_5_8_a_ii :
    (∀ n, PeakTerm AlternatingSigns (2*n)) ∧ ¬ MonotoneSequence AlternatingSigns := by
  constructor
  · intro n m _
    rw [AlternatingSignsEven]
    have h : |AlternatingSigns m| ≤ 1 := by simp [AlternatingSigns,abs_pow]
    exact (abs_le.mp h).2
  · rintro (h | h)
    · have hh := h (by decide : (2:ℕ+)≤3)
      norm_num [AlternatingSigns] at hh
    · have hh := h (by decide : (1:ℕ+)≤2)
      norm_num [AlternatingSigns] at hh
abbrev InfinitelyManyPeaksDoNotImplyMonotonicity := exercise_2_5_8_a_ii

theorem NatMonotoneSubsequence (a : ℕ → ℝ) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ (Monotone (a ∘ φ) ∨ Antitone (a ∘ φ)) := by
  classical
  by_cases hp : ∀ N, ∃ n > N, ∀ m ≥ n, a m ≤ a n
  · obtain ⟨φ,hφ,hpeak⟩ := Nat.exists_strictMono_subsequence hp
    exact ⟨φ,hφ,Or.inr (fun i j hij => hpeak i _ (hφ.monotone hij))⟩
  · push Not at hp
    obtain ⟨N,hN⟩ := hp
    have hnext (i : {n : ℕ // N < n}) : ∃ j : {n : ℕ // N < n},
        i.val < j.val ∧ a i.val < a j.val := by
      obtain ⟨j,hij,haj⟩ := hN i i.property
      have hneq : i.val ≠ j := by intro he; rw [he] at haj; exact lt_irrefl _ haj
      have hij' : i.val < j := lt_of_le_of_ne hij hneq
      exact ⟨⟨j,i.property.trans hij'⟩,hij',haj⟩
    choose next hn ha using hnext
    let seq : ℕ → {n : ℕ // N < n} := fun k => next^[k] ⟨N+1,by omega⟩
    have hs (k : ℕ) : seq (k+1) = next (seq k) := Function.iterate_succ_apply' _ _ _
    refine ⟨fun k => (seq k).val,?_,Or.inl ?_⟩
    · apply strictMono_nat_of_lt_succ
      intro k; rw [hs]; exact hn _
    · apply monotone_nat_of_le_succ
      intro k
      change a (seq k).val ≤ a (seq (k+1)).val
      rw [hs]
      exact (ha _).le

theorem exercise_2_5_8_b_i (a : ℕ+ → ℝ) :
    ∃ φ : ℕ+ → ℕ+, StrictMono φ ∧ MonotoneSequence (a ∘ φ) := by
  obtain ⟨φ,hφ,hm⟩ := NatMonotoneSubsequence (a ∘ OrderIso.pnatIsoNat.symm)
  refine ⟨LiftSubsequenceIndex φ,LiftSubsequenceStrictMono φ hφ,?_⟩
  rcases hm with hm | hm
  · exact Or.inl (hm.comp OrderIso.pnatIsoNat.monotone)
  · exact Or.inr (hm.comp_monotone OrderIso.pnatIsoNat.monotone)
abbrev EveryRealSequenceHasAMonotoneSubsequence := exercise_2_5_8_b_i

theorem exercise_2_5_8_b_ii (a : ℕ+ → ℝ) (hb : BoundedSequence a) :
    ∃ L, SubsequentialLimit a L := by
  obtain ⟨φ,hφ,hm⟩ := exercise_2_5_8_b_i a
  obtain ⟨M,hM,hbound⟩ := (definition_2_3_1 a).1 hb
  have hb' : BoundedSequence (a ∘ φ) :=
    (definition_2_3_1 _).2 ⟨M,hM,fun n => hbound (φ n)⟩
  obtain ⟨L,hL⟩ := theorem_2_4_2 _ hm hb'
  exact ⟨L,φ,hφ,hL⟩
abbrev BolzanoWeierstrassFromMonotoneSubsequences := exercise_2_5_8_b_ii

end Abbott.UnderstandingAnalysis.Chapter02
