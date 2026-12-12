import Abbott.UnderstandingAnalysis.Chapter02.CauchyExamples

namespace Abbott.UnderstandingAnalysis.Chapter02
open Filter
open scoped Topology

def definition_P082L034 (a : ℕ+ → ℝ) : Prop :=
  ∀ ε > 0, ∃ N : ℕ+, ∀ m ≥ N, ∀ n > m, a m-ε < a n
abbrev QuasiIncreasing := definition_P082L034

theorem CauchyImpliesQuasiIncreasing (a : ℕ+ → ℝ) (ha : CauchySeq a) : QuasiIncreasing a := by
  intro ε hε
  obtain ⟨N,hN⟩ := (definition_2_6_1 a).1 ha ε hε
  refine ⟨N,fun m hm n hn => ?_⟩
  have hh := (abs_lt.mp (hN n (hm.trans hn.le) m hm)).1
  linarith

theorem exercise_2_6_6_a : QuasiIncreasing AlternatingReciprocal ∧
    ∀ N, ¬ MonotoneOn AlternatingReciprocal (Set.Ici N) ∧
      ¬ AntitoneOn AlternatingReciprocal (Set.Ici N) :=
  ⟨CauchyImpliesQuasiIncreasing _ (theorem_2_6_2 _ 0 AlternatingReciprocalLimit),
    AlternatingReciprocalNotEventuallyMonotone⟩
abbrev QuasiIncreasingNeedNotBeEventuallyMonotone := exercise_2_6_6_a

theorem MonotonePlusQuasiIncreasing (a b : ℕ+ → ℝ) (ha : Monotone a) (hb : QuasiIncreasing b) :
    QuasiIncreasing (fun n => a n+b n) := by
  intro ε hε
  obtain ⟨N,hN⟩ := hb ε hε
  refine ⟨N,fun m hm n hn => ?_⟩
  have h1 := ha hn.le
  have h2 := hN m hm n hn
  linarith

noncomputable def SteppedOscillation (n : ℕ+) : ℝ := ((n:ℕ)/2:ℕ)+AlternatingReciprocal n

theorem SteppedOscillationEven (n : ℕ+) : SteppedOscillation (2*n)=(n:ℝ)+1/(2*(n:ℝ)) := by
  simp [SteppedOscillation,AlternatingReciprocalEven]

theorem SteppedOscillationOdd (n : ℕ+) : SteppedOscillation (2*n+1)=(n:ℝ)-1/(2*(n:ℝ)+1) := by
  have he : (2*(n:ℕ)+1)/2=(n:ℕ) := by omega
  simp only [SteppedOscillation,AlternatingReciprocalOdd,PNat.add_coe,PNat.mul_coe,
    PNat.val_ofNat,he,neg_div,sub_eq_add_neg]

theorem SteppedOscillationNotEventuallyMonotone (N : ℕ+) :
    ¬ MonotoneOn SteppedOscillation (Set.Ici N) ∧ ¬ AntitoneOn SteppedOscillation (Set.Ici N) := by
  have hN : N ≤ 2*N := by change (N:ℕ)≤2*(N:ℕ); omega
  have hN1 : N ≤ 2*N+1 := by change (N:ℕ)≤2*(N:ℕ)+1; omega
  have hN2 : N ≤ 2*(N+1) := by change (N:ℕ)≤2*((N:ℕ)+1); omega
  have hp : (0:ℝ)<1/(2*(N:ℝ)) := by positivity
  have hq : (0:ℝ)<1/(2*(N:ℝ)+1) := by positivity
  constructor
  · intro h
    have hh := h hN hN1 (by change 2*(N:ℕ)≤2*(N:ℕ)+1; omega)
    rw [SteppedOscillationEven,SteppedOscillationOdd] at hh
    linarith
  · intro h
    have hh := h hN1 hN2 (by change 2*(N:ℕ)+1≤2*((N:ℕ)+1); omega)
    rw [SteppedOscillationEven,SteppedOscillationOdd] at hh
    have hp' : (0:ℝ)<1/(2*((N+1:ℕ+):ℝ)) := by positivity
    norm_num only [PNat.add_coe,PNat.val_ofNat,Nat.cast_add,Nat.cast_one] at hh hp'
    linarith

theorem exercise_2_6_6_b : QuasiIncreasing SteppedOscillation ∧ Divergent SteppedOscillation ∧
    ∀ N, ¬ MonotoneOn SteppedOscillation (Set.Ici N) ∧ ¬ AntitoneOn SteppedOscillation (Set.Ici N) := by
  refine ⟨?_,?_,SteppedOscillationNotEventuallyMonotone⟩
  · apply MonotonePlusQuasiIncreasing _ _ _ exercise_2_6_6_a.1
    intro i j hij
    change (((i:ℕ)/2:ℕ):ℝ) ≤ (((j:ℕ)/2:ℕ):ℝ)
    exact Nat.cast_le.mpr (Nat.div_le_div_right (show (i:ℕ)≤j from hij))
  · rintro ⟨L,hL⟩
    obtain ⟨M,_,hM⟩ := (definition_2_3_1 _).1 (theorem_2_3_2 _ L hL)
    obtain ⟨n,hn⟩ := Chapter01.theorem_1_4_2_i M
    have hh := (abs_le.mp (hM (2*n))).2
    rw [SteppedOscillationEven] at hh
    have hp : (0:ℝ)<1/(2*(n:ℝ)) := by positivity
    linarith
abbrev DivergentQuasiIncreasingSequenceNeedNotBeEventuallyMonotone := exercise_2_6_6_b

theorem exercise_2_6_6_c (a : ℕ+ → ℝ) (ha : QuasiIncreasing a) (hb : BoundedSequence a) :
    Tendsto a atTop (𝓝 (limsup a atTop)) := by
  have hu := (BoundedSequenceOrderBounds a hb).1.isBoundedUnder_of_range (f := atTop)
  have hl := (BoundedSequenceOrderBounds a hb).2.isBoundedUnder_of_range (f := atTop)
  rw [definition_2_2_3]
  intro ε hε
  obtain ⟨A,hA⟩ := ha (ε/3) (by positivity)
  have hf : ∃ᶠ n in atTop, limsup a atTop-ε/3 < a n :=
    frequently_lt_of_lt_limsup hl.isCoboundedUnder_le (by linarith)
  obtain ⟨m,hm,hml⟩ := frequently_atTop.1 hf A
  obtain ⟨B,hB⟩ := eventually_atTop.1 (eventually_lt_of_limsup_lt
    (by linarith : limsup a atTop < limsup a atTop+ε) hu)
  refine ⟨max (m+1) B,fun n hn => ?_⟩
  have hmn : m < n := by
    have h := (le_max_left (m+1) B).trans hn
    change (m:ℕ)<(n:ℕ)
    have h' : (m:ℕ)+1≤(n:ℕ) := h
    omega
  have hlow := hA m hm n hmn
  have hhigh := hB n ((le_max_right _ _).trans hn)
  rw [abs_lt]
  constructor <;> linarith
abbrev BoundedQuasiIncreasingSequenceConverges := exercise_2_6_6_c

end Abbott.UnderstandingAnalysis.Chapter02
