import Abbott.UnderstandingAnalysis.Chapter02.SuperiorInferiorLimits
import Abbott.UnderstandingAnalysis.Chapter02.SequenceExamples
import Mathlib.Topology.Sequences
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

namespace Abbott.UnderstandingAnalysis.Chapter02
open Filter
open scoped Topology

def definition_2_5_1 (a b : ℕ+ → ℝ) : Prop :=
  ∃ φ : ℕ+ → ℕ+, StrictMono φ ∧ b = a ∘ φ
abbrev IsSubsequence := definition_2_5_1

def SubsequentialLimit (a : ℕ+ → ℝ) (L : ℝ) : Prop :=
  ∃ φ : ℕ+ → ℕ+, StrictMono φ ∧ Tendsto (a ∘ φ) atTop (𝓝 L)

theorem PositiveStrictMonoTendsto (φ : ℕ+ → ℕ+) (hφ : StrictMono φ) :
    Tendsto φ atTop atTop := by
  let ψ : ℕ → ℕ := OrderIso.pnatIsoNat ∘ φ ∘ OrderIso.pnatIsoNat.symm
  have hψ : StrictMono ψ := OrderIso.pnatIsoNat.strictMono.comp
    (hφ.comp OrderIso.pnatIsoNat.symm.strictMono)
  have h := OrderIso.pnatIsoNat.symm.tendsto_atTop.comp
    (hψ.tendsto_atTop.comp OrderIso.pnatIsoNat.tendsto_atTop)
  simpa only [ψ, Function.comp_def, OrderIso.symm_apply_apply, OrderIso.apply_symm_apply] using h

theorem theorem_2_5_2 (a : ℕ+ → ℝ) (L : ℝ) (h : Tendsto a atTop (𝓝 L))
    (φ : ℕ+ → ℕ+) (hφ : StrictMono φ) : Tendsto (a ∘ φ) atTop (𝓝 L) :=
  h.comp (PositiveStrictMonoTendsto φ hφ)
abbrev SubsequencesPreserveLimits := theorem_2_5_2

theorem theorem_P075L010 (φ : ℕ+ → ℕ+) (hφ : StrictMono φ) (n : ℕ+) : n ≤ φ n := by
  have h := (OrderIso.pnatIsoNat.strictMono.comp
    (hφ.comp OrderIso.pnatIsoNat.symm.strictMono)).id_le (OrderIso.pnatIsoNat n)
  simpa only [Function.comp_def, id_eq, OrderIso.symm_apply_apply,
    OrderIso.le_iff_le] using h
abbrev SubsequenceIndexDominatesPosition := theorem_P075L010

def LiftSubsequenceIndex (φ : ℕ → ℕ) : ℕ+ → ℕ+ :=
  OrderIso.pnatIsoNat.symm ∘ φ ∘ OrderIso.pnatIsoNat

theorem LiftSubsequenceStrictMono (φ : ℕ → ℕ) (hφ : StrictMono φ) :
    StrictMono (LiftSubsequenceIndex φ) :=
  OrderIso.pnatIsoNat.symm.strictMono.comp (hφ.comp OrderIso.pnatIsoNat.strictMono)

theorem LiftSubsequenceLimit (a : ℕ+ → ℝ) (φ : ℕ → ℕ) (L : ℝ)
    (h : Tendsto ((a ∘ OrderIso.pnatIsoNat.symm) ∘ φ) atTop (𝓝 L)) :
    Tendsto (a ∘ LiftSubsequenceIndex φ) atTop (𝓝 L) :=
  h.comp OrderIso.pnatIsoNat.tendsto_atTop

theorem theorem_2_5_5 (a : ℕ+ → ℝ) (hb : BoundedSequence a) :
    ∃ L, SubsequentialLimit a L := by
  obtain ⟨M, _, hM⟩ := (definition_2_3_1 a).1 hb
  obtain ⟨L, _, φ, hφ, hL⟩ := isCompact_Icc.tendsto_subseq
    (x := a ∘ OrderIso.pnatIsoNat.symm) (fun n => abs_le.mp (hM _))
  exact ⟨L, LiftSubsequenceIndex φ, LiftSubsequenceStrictMono φ hφ,
    LiftSubsequenceLimit a φ L hL⟩
abbrev BolzanoWeierstrassTheorem := theorem_2_5_5

theorem theorem_P075L049 (a : ℕ+ → ℝ) (L M : ℝ)
    (hL : SubsequentialLimit a L) (hM : SubsequentialLimit a M) (hne : L ≠ M) :
    Divergent a := by
  rintro ⟨c, hc⟩
  obtain ⟨φ,hφ,hφL⟩ := hL
  obtain ⟨ψ,hψ,hψM⟩ := hM
  exact hne ((tendsto_nhds_unique hφL (theorem_2_5_2 a c hc φ hφ)).trans
    (tendsto_nhds_unique (theorem_2_5_2 a c hc ψ hψ) hψM))
abbrev DistinctSubsequenceLimitsImplyDivergence := theorem_P075L049

theorem example_2_5_3 (b : ℝ) (hb : 0 < b) (hb1 : b < 1) :
    Tendsto (fun n : ℕ+ => b ^ (n:ℕ)) atTop (𝓝 0) := by
  exact (tendsto_pow_atTop_nhds_zero_iff.2 (by rwa [abs_of_pos hb])).comp PositiveValTendsto
abbrev PositiveGeometricSequenceConvergesToZero := example_2_5_3

theorem exercise_2_5_7 (b : ℝ) :
    Tendsto (fun n : ℕ+ => b ^ (n:ℕ)) atTop (𝓝 0) ↔ -1 < b ∧ b < 1 := by
  rw [PositiveCountTendstoIffNat, tendsto_pow_atTop_nhds_zero_iff, abs_lt]
abbrev GeometricSequenceZeroLimitCriterion := exercise_2_5_7

theorem exercise_2_5_6 (b : ℝ) (hb : 0 ≤ b) :
    Tendsto (fun n : ℕ+ => b ^ (1 / (n:ℝ))) atTop (𝓝 (if b = 0 then 0 else 1)) := by
  by_cases h : b = 0
  · subst b
    have he : (fun n : ℕ+ => (0:ℝ) ^ (1 / (n:ℝ))) = fun _ => 0 := by
      funext n
      exact Real.zero_rpow (by positivity)
    rw [he, if_pos rfl]
    exact tendsto_const_nhds
  · rw [if_neg h]
    convert (Real.continuousAt_const_rpow h).tendsto.comp PositiveReciprocalTendstoZero using 1
    · rfl
    · rw [Real.rpow_zero]
abbrev RootSequenceLimit := exercise_2_5_6

theorem SubsequenceLimitIffCluster (a : ℕ+ → ℝ) (L : ℝ) :
    SubsequentialLimit a L ↔ MapClusterPt L atTop a := by
  constructor
  · rintro ⟨φ,hφ,hL⟩
    exact hL.mapClusterPt.of_comp (PositiveStrictMonoTendsto φ hφ)
  · intro h
    have hn : MapClusterPt L atTop (a ∘ OrderIso.pnatIsoNat.symm) := by
      rw [mapClusterPt_comp, OrderIso.map_atTop]
      exact h
    obtain ⟨φ,hφ,hL⟩ := hn.tendsto_subseq
    exact ⟨LiftSubsequenceIndex φ, LiftSubsequenceStrictMono φ hφ,
      LiftSubsequenceLimit a φ L hL⟩

theorem SubsequenceLimitCompose (a : ℕ+ → ℝ) (φ : ℕ+ → ℕ+) (hφ : StrictMono φ)
    (L : ℝ) (h : SubsequentialLimit (a ∘ φ) L) : SubsequentialLimit a L := by
  obtain ⟨ψ,hψ,hL⟩ := h
  exact ⟨φ ∘ ψ,hφ.comp hψ,hL⟩

theorem example_2_5_4 : SubsequentialLimit example_2_2_8 (-1/5) ∧
    SubsequentialLimit example_2_2_8 (1/5) ∧ Divergent example_2_2_8 := by
  have he : SubsequentialLimit example_2_2_8 (-1/5) := by
    refine ⟨fun n => 2*(n+5),?_,?_⟩
    · intro i j hij; change 2*((i:ℕ)+5) < 2*((j:ℕ)+5); have : (i:ℕ)<j := hij; omega
    · simpa only [Function.comp_def,DampedOscillationEven] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ+ => (-1/5:ℝ)) atTop (𝓝 (-1/5)))
  have ho : SubsequentialLimit example_2_2_8 (1/5) := by
    refine ⟨fun n => 2*(n+5)+1,?_,?_⟩
    · intro i j hij; change 2*((i:ℕ)+5)+1 < 2*((j:ℕ)+5)+1; have : (i:ℕ)<j := hij; omega
    · simpa only [Function.comp_def,DampedOscillationOdd] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ+ => (1/5:ℝ)) atTop (𝓝 (1/5)))
  exact ⟨he,ho,theorem_P075L049 _ _ _ he ho (by norm_num)⟩
abbrev DampedOscillationHasDistinctSubsequenceLimits := example_2_5_4

theorem exercise_2_5_1_a (a : ℕ+ → ℝ) (φ : ℕ+ → ℕ+) (hφ : StrictMono φ)
    (hb : BoundedSequence (a ∘ φ)) : ∃ L, SubsequentialLimit a L := by
  obtain ⟨L,hL⟩ := theorem_2_5_5 (a ∘ φ) hb
  exact ⟨L,SubsequenceLimitCompose a φ hφ L hL⟩
abbrev BoundedSubsequenceForcesConvergentSubsequence := exercise_2_5_1_a

theorem exercise_2_5_1_d (a : ℕ+ → ℝ)
    (h : ∀ n : ℕ+, SubsequentialLimit a (1/(n:ℝ))) : SubsequentialLimit a 0 := by
  apply (SubsequenceLimitIffCluster a 0).2
  exact isClosed_setOf_clusterPt.mem_of_tendsto PositiveReciprocalTendstoZero
    (Eventually.of_forall (fun n => (SubsequenceLimitIffCluster a _).1 (h n)))
abbrev ReciprocalSubsequenceLimitsForceZeroLimitSubsequence := exercise_2_5_1_d

theorem exercise_2_5_2_b (a : ℕ+ → ℝ) (φ : ℕ+ → ℕ+) (hφ : StrictMono φ)
    (h : Divergent (a ∘ φ)) : Divergent a := by
  rintro ⟨L,hL⟩
  exact h ⟨L,theorem_2_5_2 a L hL φ hφ⟩
abbrev DivergentSubsequenceForcesDivergentSequence := exercise_2_5_2_b

theorem exercise_2_5_5 (a : ℕ+ → ℝ) (hb : BoundedSequence a) (L : ℝ)
    (h : ∀ M, SubsequentialLimit a M → M = L) : Tendsto a atTop (𝓝 L) := by
  obtain ⟨M,_,hM⟩ := (definition_2_3_1 a).1 hb
  exact isCompact_Icc.tendsto_nhds_of_unique_mapClusterPt
    (Eventually.of_forall (fun n => abs_le.mp (hM n)))
    (fun x _ hx => h x ((SubsequenceLimitIffCluster a x).2 hx))
abbrev BoundedSequenceWithUniqueSubsequenceLimitConverges := exercise_2_5_5

theorem exercise_2_5_2_c (a : ℕ+ → ℝ) (hb : BoundedSequence a) (hd : Divergent a) :
    ∃ L M, SubsequentialLimit a L ∧ SubsequentialLimit a M ∧ L ≠ M := by
  obtain ⟨L,hL⟩ := theorem_2_5_5 a hb
  by_contra! hn
  exact hd ⟨L,exercise_2_5_5 a hb L (fun M hM => (hn L M hL hM).symm)⟩
abbrev BoundedDivergentSequenceHasDistinctSubsequenceLimits := exercise_2_5_2_c

theorem exercise_2_5_2_a (a : ℕ+ → ℝ)
    (h : ∀ φ : ℕ+ → ℕ+, StrictMono φ → ¬ Function.Surjective φ →
      ∃ L, Tendsto (a ∘ φ) atTop (𝓝 L)) : ∃ L, Tendsto a atTop (𝓝 L) := by
  have hs : StrictMono (fun n : ℕ+ => n+1) := by
    intro i j hij; change (i:ℕ)+1 < (j:ℕ)+1; exact Nat.add_lt_add_right hij 1
  have hn : ¬ Function.Surjective (fun n : ℕ+ => n+1) := by
    intro hh
    obtain ⟨n,he⟩ := hh 1
    have he' : (n:ℕ)+1=1 := congrArg Subtype.val he
    have := n.pos
    omega
  obtain ⟨L,hL⟩ := h _ hs hn
  refine ⟨L,(definition_2_2_3 a L).2 (fun ε hε => ?_)⟩
  obtain ⟨N,hN⟩ := (definition_2_2_3 _ L).1 hL ε hε
  refine ⟨N+1,fun n hn => ?_⟩
  have hn' : (N:ℕ)+1 ≤ (n:ℕ) := hn
  have hp : 0 < (n:ℕ)-1 := by have := N.pos; omega
  let k : ℕ+ := ⟨(n:ℕ)-1,hp⟩
  have hk : N ≤ k := by change (N:ℕ) ≤ (n:ℕ)-1; omega
  have he : k+1=n := Subtype.ext (by change (n:ℕ)-1+1=(n:ℕ); omega)
  simpa only [Function.comp_def,he] using hN k hk
abbrev ConvergenceOfEveryProperSubsequenceForcesConvergence := exercise_2_5_2_a

theorem MonotoneSubsequenceLimit (a : ℕ+ → ℝ) (ha : Monotone a) (L : ℝ)
    (h : SubsequentialLimit a L) : Tendsto a atTop (𝓝 L) := by
  obtain ⟨φ,hφ,hL⟩ := h
  have hu (n : ℕ+) : a n ≤ L := ge_of_tendsto hL
    ((PositiveStrictMonoTendsto φ hφ).eventually (eventually_ge_atTop n) |>.mono
      (fun k hk => ha hk))
  rw [definition_2_2_3]
  intro ε hε
  obtain ⟨K,hK⟩ := (definition_2_2_3 _ L).1 hL ε hε
  refine ⟨φ K,fun n hn => ?_⟩
  have hl := (abs_lt.mp (hK K le_rfl)).1
  have hm := ha hn
  have hh := hu n
  change -ε < a (φ K)-L at hl
  rw [abs_lt]
  constructor <;> linarith

theorem exercise_2_5_2_d (a : ℕ+ → ℝ) (ha : MonotoneSequence a) (L : ℝ)
    (h : SubsequentialLimit a L) : Tendsto a atTop (𝓝 L) := by
  rcases ha with ha | ha
  · exact MonotoneSubsequenceLimit a ha L h
  · have hm : Monotone (fun n => -a n) := fun _ _ hij => neg_le_neg (ha hij)
    obtain ⟨φ,hφ,hL⟩ := h
    have hneg : SubsequentialLimit (fun n => -a n) (-L) := ⟨φ,hφ,hL.neg⟩
    have ht := (MonotoneSubsequenceLimit _ hm _ hneg).neg
    simpa only [neg_neg] using ht
abbrev MonotoneSequenceInheritsSubsequenceLimit := exercise_2_5_2_d

def FrequentStrictLowerBounds (a : ℕ+ → ℝ) : Set ℝ :=
  {x | ∃ᶠ n in atTop, x < a n}

theorem exercise_2_5_9 (a : ℕ+ → ℝ) (hb : BoundedSequence a) :
    SubsequentialLimit a (sSup (FrequentStrictLowerBounds a)) := by
  obtain ⟨M,_,hM⟩ := (definition_2_3_1 a).1 hb
  have hne : (FrequentStrictLowerBounds a).Nonempty := by
    refine ⟨-M-1,Eventually.frequently (Eventually.of_forall (fun n => ?_))⟩
    have := (abs_le.mp (hM n)).1
    linarith
  have hbd : BddAbove (FrequentStrictLowerBounds a) := by
    refine ⟨M,fun x hx => ?_⟩
    obtain ⟨n,hn⟩ := hx.exists
    exact hn.le.trans (abs_le.mp (hM n)).2
  have hu := (BoundedSequenceOrderBounds a hb).1.isBoundedUnder_of_range (f := atTop)
  have hl := (BoundedSequenceOrderBounds a hb).2.isBoundedUnder_of_range (f := atTop)
  have he : sSup (FrequentStrictLowerBounds a) = limsup a atTop := by
    apply le_antisymm
    · apply csSup_le hne
      intro x hx
      by_contra! hn
      have he := eventually_lt_of_limsup_lt hn hu
      obtain ⟨n,hn1,hn2⟩ := (hx.and_eventually he).exists
      exact (lt_asymm hn1 hn2)
    · by_contra! hn
      obtain ⟨x,hx,hxl⟩ := exists_between hn
      have hh := le_csSup hbd (frequently_lt_of_lt_limsup hl.isCoboundedUnder_le hxl)
      exact (not_le_of_gt hx) hh
  rw [he]
  exact (SubsequenceLimitIffCluster a _).2 (MapClusterPt.limsup hl.isCoboundedUnder_le hu)
abbrev FrequentLowerBoundSupremumIsASubsequenceLimit := exercise_2_5_9

end Abbott.UnderstandingAnalysis.Chapter02
