import Trench.IntroductionToRealAnalysis.Chapter04.Residues
import Mathlib.Analysis.Calculus.Deriv.Slope

noncomputable section
namespace Trench.IntroductionToRealAnalysis.Chapter04
open Filter Set Real RealSequences
open scoped Topology
variable {x : ℕ → ℝ} {φ : ℕ → ℕ} {s : EReal} {f : ℝ → ℝ} {a b c : ℝ}

-- @205:47-51 IncreasingIndexSelection
abbrev definition_4_2_1 := Subsequence
-- @205:52-54 IdentitySelection
theorem p205_l52 (x : ℕ → ℝ) : Subsequence x x := ⟨id,strictMono_id,rfl⟩
-- @205:55-93 OddAndEvenReciprocals
theorem example_4_2_1 :
    Subsequence reciprocal (fun n => 1/(2*idx n)) ∧
    Subsequence reciprocal (fun n => 1/(2*(n:ℝ)+1)) := by
  refine ⟨⟨evens,evensStrict,?_⟩,⟨odds,oddsStrict,?_⟩⟩ <;>
    ext n <;> simp [evens,odds,reciprocal,idx] <;> field_simp <;> ring

-- @206:35-56 InheritedExtendedLimit
theorem theorem_4_2_2 {α : Type*} {u : ℕ → α} {F : Filter α}
    (h : Tendsto u atTop F) (m : StrictMono φ) : Tendsto (u ∘ φ) atTop F :=
  h.comp m.tendsto_atTop
-- @206:57-207:16 MonotoneLimitFromSubsequence
theorem theorem_4_2_3 (h : monoSeq x) (u : ClusterValue x s) :
    Tendsto (liftSeq x) atTop (𝓝 s) := by
  obtain ⟨l,t⟩ := monotoneExtended h
  obtain ⟨φ,m,v⟩ := u
  rwa [← tendsto_nhds_unique (theorem_4_2_2 t m) v]
-- @207:20-31 AccumulationBySequences
abbrev theorem_4_2_4 := @Chapter02.RealFunctions.clusterSeq
-- @207:33-208:25 BoundedExtraction
abbrev theorem_4_2_5_a := @boundedSublimit
-- @207:33-43 UnboundedAboveExtraction
theorem theorem_4_2_5_b (h : ¬BddAbove (range x)) : ClusterValue x ⊤ :=
  ((definition_4_1_10 x).1.mpr h) ▸ (extendedExtraction x).1
-- @207:33-43 UnboundedBelowExtraction
theorem theorem_4_2_5_c (h : ¬BddBelow (range x)) : ClusterValue x ⊥ :=
  ((definition_4_1_10 x).2.2.1.mpr h) ▸ (extendedExtraction x).2
-- @208:28-209:6 RelativeContinuityBySequences
theorem theorem_4_2_6 {S : Set ℝ} : ContinuousWithinAt f S c ↔
    ∀ u : ℕ → ℝ, (∀ n, u n ∈ S) → Lim u c → Lim (f ∘ u) (f c) := Chapter02.RealFunctions.withinSeq
-- @209:11-29 ContinuousImageBound
theorem theorem_4_2_7 (h : ContinuousOn f (Icc a b)) : IsCompact (f '' Icc a b) ∧
    Bornology.IsBounded (f '' Icc a b) :=
  ⟨isCompact_Icc.image_of_continuousOn h,(isCompact_Icc.image_of_continuousOn h).isBounded⟩

def flipAmp (n : ℕ) := (-1:ℝ)^n*(1+1/n)

-- @209:31-34 EventualParityCriterion
theorem exercise_4_2_1 (m : StrictMono φ) (l : ℝ) :
    Lim (flipAmp ∘ φ) l ↔ (l = 1 ∧ ∀ᶠ n in atTop, Even (φ n)) ∨
      (l = -1 ∧ ∀ᶠ n in atTop, Odd (φ n)) := by
  have u : Lim (fun n => 1+1/(φ n:ℝ)) 1 := by
    simpa [Function.comp_def] using! (invN.const_add 1).comp m.tendsto_atTop
  have d (n) : 0 < 1+1/(φ n:ℝ) := by positivity
  constructor
  · intro t
    have v : Lim (fun n => (-1:ℝ)^φ n) l := by
      have k := t.div u one_ne_zero
      rw [div_one] at k
      exact k.congr' (Eventually.of_forall fun n => mul_div_cancel_right₀ _ (d n).ne')
    have k := exercise_4_1_32 v ((finite_singleton (1:ℝ)).insert (-1) |>.subset
      (by rintro _ ⟨n,rfl⟩; rcases Nat.even_or_odd (φ n) with h|h <;> simp [h.neg_one_pow]))
    obtain ⟨i,e⟩ := k.exists
    rcases Nat.even_or_odd (φ i) with h|h
    · left; rw [h.neg_one_pow] at e; refine ⟨e.symm,k.mono fun n hn => ?_⟩
      exact (Nat.even_or_odd _).resolve_right fun g => by rw [g.neg_one_pow,← e] at hn; norm_num at hn
    · right; rw [h.neg_one_pow] at e; refine ⟨e.symm,k.mono fun n hn => ?_⟩
      exact (Nat.even_or_odd _).resolve_left fun g => by rw [g.neg_one_pow,← e] at hn; norm_num at hn
  · rintro (⟨rfl,h⟩|⟨rfl,h⟩)
    · exact u.congr' (h.mono fun n e => by simp [flipAmp,e.neg_one_pow])
    · exact u.neg.congr' (h.mono fun n e => by simp [flipAmp,e.neg_one_pow])

-- @206:5-34 OppositeParityLimits
theorem example_4_2_2 :
    Lim (flipAmp ∘ odds) 1 ∧ Lim (flipAmp ∘ evens) (-1) ∧ ¬conv flipAmp := by
  have h := (exercise_4_2_1 oddsStrict 1).mpr (.inl ⟨rfl,Eventually.of_forall fun n => ⟨n,two_mul n⟩⟩)
  have g := (exercise_4_2_1 evensStrict (-1)).mpr (.inr ⟨rfl,Eventually.of_forall fun n => ⟨n,rfl⟩⟩)
  refine ⟨h,g,?_⟩
  rintro ⟨l,t⟩
  have e := (tendsto_nhds_unique h (theorem_4_2_2 t oddsStrict)).trans
    (tendsto_nhds_unique (theorem_4_2_2 t evensStrict) g)
  norm_num at e

-- @210:3-5 EveryPositiveIntegerOccursRepeatedly
theorem exercise_4_2_3 : ∃ u : ℕ → ℝ, ∀ k : ℕ, 0 < k → sublimit u k := by
  refine ⟨fun n => (Nat.unpair n).1,fun k _ => ?_⟩
  have t : Tendsto (Nat.pair k) atTop atTop := tendsto_atTop.mpr fun b =>
    (eventually_ge_atTop b).mono fun n h => h.trans (Nat.right_le_pair k n)
  obtain ⟨φ,m,g⟩ := strictMono_subseq_of_tendsto_atTop t
  exact ⟨_,g,by simp [Function.comp_def]⟩
-- @210:6-7 InfiniteLimitInheritance
abbrev exercise_4_2_4 := @theorem_4_2_2
-- @210:8-10 AlternatingSubsequenceForcesZero
theorem exercise_4_2_5 (u : Lim x a) (m : StrictMono φ) (p : ∀ n, 0 ≤ (-1:ℝ)^n*x (φ n)) :
    a = 0 := by
  have t := theorem_4_2_2 u m
  exact le_antisymm (le_of_tendsto (theorem_4_2_2 t evensStrict)
    (Eventually.of_forall fun n => by simpa [evens,pow_succ,pow_mul] using p (2*n+1)))
    (ge_of_tendsto (theorem_4_2_2 t oddsStrict)
    (Eventually.of_forall fun n => by simpa [odds,pow_mul] using p (2*n)))
-- @210:11-12 DecreasingSubsequenceLimit
abbrev exercise_4_2_6 := @theorem_4_2_3
-- @210:13-14 BothInfiniteExtractions
theorem exercise_4_2_7 (x : ℕ → ℝ) :
    (¬BddAbove (range x) → ClusterValue x ⊤) ∧ (¬BddBelow (range x) → ClusterValue x ⊥) :=
  ⟨theorem_4_2_5_b,theorem_4_2_5_c⟩

def alternateIndex (x : ℕ → ℝ) (n : ℕ) := if Even n then x (n/2) else idx (n/2)
-- @565:25-25 InterlacingWithGrowingIndices
theorem answer_4_2_8 (u : Lim x a) : sublimit (alternateIndex x) a ∧
    (∀ b, sublimit (alternateIndex x) b → b = a) ∧ ¬bounded (alternateIndex x) := by
  refine ⟨⟨odds,oddsStrict,by simpa [Function.comp_def,alternateIndex,odds] using u⟩,?_,?_⟩
  · rintro b ⟨φ,m,t⟩
    have l : Tendsto (fun n => φ n/2) atTop atTop :=
      tendsto_atTop.mpr fun k => (m.tendsto_atTop.eventually (eventually_ge_atTop (k*2))).mono
        fun _ e => (Nat.le_div_iff_mul_le (by decide)).mpr e
    refine tendsto_nhds_unique t ((u.comp l).congr' ?_)
    filter_upwards [t.eventually (gt_mem_nhds (lt_add_one b)),
      (idxTop.comp l).eventually (eventually_gt_atTop (b+1))] with n h e
    simp only [Function.comp_def,alternateIndex] at *
    split_ifs at h ⊢ <;> first | rfl | linarith
  · intro k
    apply unboundedTop idxTop
    simpa [Function.comp_def,evens,alternateIndex,show ∀ n : ℕ, (2*n+1)/2=n by intro n; omega] using subBound k evens
-- @210:15-18 NecessityOfBoundForUniqueCluster
theorem exercise_4_2_8 :
    (bounded x → (∀ b, sublimit x b → b = a) → Lim x a) ∧
    ∃ y : ℕ → ℝ, sublimit y 0 ∧ (∀ b, sublimit y b → b = 0) ∧ ¬conv y := by
  obtain ⟨p,q,r⟩ := answer_4_2_8 (show Lim (fun _ => 0) 0 from tendsto_const_nhds)
  exact ⟨fun h => (uniqueSublimit h).mpr,_,p,q,mt convBounded r⟩

open Chapter02.RealFunctions (Cluster Limit)
-- @210:19-25 DeletedSequenceTest
theorem exercise_4_2_9_a {S : Set ℝ} (_ : Cluster S c) : Limit S f c a ↔
    ∀ u : ℕ → ℝ, (∀ n, u n ∈ S \ {c}) → Lim u c → Lim (f ∘ u) a := Chapter02.RealFunctions.limitSeq
-- @210:26-27 BothOneSidedSequenceTests
theorem exercise_4_2_9_b :
    (Tendsto f (𝓝[<] c) (𝓝 a) ↔ ∀ u : ℕ → ℝ, (∀ n, u n < c) → Lim u c → Lim (f ∘ u) a) ∧
    (Tendsto f (𝓝[>] c) (𝓝 a) ↔ ∀ u : ℕ → ℝ, (∀ n, c < u n) → Lim u c → Lim (f ∘ u) a) :=
  ⟨Chapter02.RealFunctions.withinSeq,Chapter02.RealFunctions.withinSeq⟩

lemma attainedBySequence (e : a ≤ b) (h : ContinuousOn f (Icc a b)) :
    ∃ x ∈ Icc a b, IsMaxOn f (Icc a b) x := by
  let S := f '' Icc a b
  have k : S.Nonempty := (nonempty_Icc.mpr e).image f
  have u : BddAbove S := (theorem_4_2_7 h).1.bddAbove
  have L : sSup S ∈ closure S := csSup_mem_closure k u
  obtain ⟨v,p,t⟩ := mem_closure_iff_seq_limit.mp L
  choose y q r using p
  obtain ⟨x,hx,φ,m,d⟩ := isCompact_Icc.tendsto_subseq q
  have g := theorem_4_2_6.mp (h x hx) (y ∘ φ) (fun n => q _) d
  have z : f x = sSup S := tendsto_nhds_unique g ((theorem_4_2_2 t m).congr'
    (Eventually.of_forall fun n => (r _).symm))
  exact ⟨x,hx,fun i hi => (le_csSup u ⟨i,hi,rfl⟩).trans_eq z.symm⟩
-- @210:28-30 ExtremizersBySequentialCompactness
theorem exercise_4_2_10 (e : a ≤ b) (h : ContinuousOn f (Icc a b)) :
    (∃ x ∈ Icc a b, IsMinOn f (Icc a b) x) ∧ ∃ y ∈ Icc a b, IsMaxOn f (Icc a b) y := by
  obtain ⟨x,hx,m⟩ := attainedBySequence e h.neg
  exact ⟨⟨x,hx,fun z hz => show f x ≤ f z from neg_le_neg_iff.mp (show -f z ≤ -f x from m hz)⟩,attainedBySequence e h⟩
-- @210:31-32 UniformityByPairedSequences
theorem exercise_4_2_11 (h : ContinuousOn f (Icc a b)) : UniformContinuousOn f (Icc a b) := by
  by_contra k
  obtain ⟨ε,p,H⟩ := Chapter02.RealFunctions.notUniform.mp k
  choose x u y v w g using fun n => H _ (one_div_pos.mpr (idxPos n))
  obtain ⟨z,l,φ,m,t⟩ := isCompact_Icc.tendsto_subseq u
  have q : Lim (y ∘ φ) z := exercise_4_1_7 t fun δ e =>
    ((reciprocalZero.comp m.tendsto_atTop).eventually (gt_mem_nhds e)).mono fun n i => (w _).trans i
  have d := ((theorem_4_2_6.mp (h _ l) _ (fun n => u _) t).sub
    (theorem_4_2_6.mp (h _ l) _ (fun n => v _) q)).abs
  have := ge_of_tendsto d (Eventually.of_forall fun n => g (φ n))
  simpa [not_le.mpr p] using this
-- @210:33-37 CommonImageLimit
theorem exercise_4_2_12 {S : Set ℝ} (p : Cluster S c)
    (h : ∀ u : ℕ → ℝ, (∀ n, u n ∈ S \ {c}) → Lim u c → conv (f ∘ u)) :
    ∃ L, Limit S f c L ∧ ∀ u : ℕ → ℝ, (∀ n, u n ∈ S \ {c}) → Lim u c → Lim (f ∘ u) L := by
  obtain ⟨L,t⟩ := Chapter02.RealFunctions.commonLimit p h
  exact ⟨L,t,(Chapter02.RealFunctions.limitSeq).mp t⟩
-- @210:38-46 SequentialDerivative
theorem exercise_4_2_13 {S : Set ℝ} (h : S ∈ 𝓝 c) :
    DifferentiableAt ℝ f c ↔ ∀ u : ℕ → ℝ, (∀ n, u n ∈ S \ {c}) → Lim u c →
      conv (fun n => (f (u n)-f c)/(u n-c)) := by
  have k : 𝓝[S \ {c}] c = 𝓝[≠] c := by
    rw [Set.diff_eq,nhdsWithin_inter,nhdsWithin_eq_nhds.mpr h,inf_eq_right.mpr nhdsWithin_le_nhds]
  have p : Cluster S c := by rw [Cluster,accPt_principal_iff_nhdsWithin,k]; infer_instance
  simp_rw [← slope_def_field]
  constructor
  · intro d u m t
    exact ⟨_,(Chapter02.RealFunctions.withinSeq (S := S \ {c}) (c := c) (f := slope f c)).mp (by rw [k]; exact hasDerivAt_iff_tendsto_slope.mp d.hasDerivAt) u m t⟩
  · intro H
    obtain ⟨l,t,_⟩ := exercise_4_2_12 (f := slope f c) p H
    exact (hasDerivAt_iff_tendsto_slope.mpr (by rw [← k]; exact t :
      Tendsto (slope f c) (𝓝[≠] c) (𝓝 l))).differentiableAt

abbrev IncreasingIndexSelection := @definition_4_2_1 -- 205:47-51
abbrev IdentitySelection := @p205_l52 -- 205:52-54
abbrev OddAndEvenReciprocals := @example_4_2_1 -- 205:55-93
abbrev InheritedExtendedLimit := @theorem_4_2_2 -- 206:35-56
abbrev MonotoneLimitFromSubsequence := @theorem_4_2_3 -- 206:57-207:16
abbrev AccumulationBySequences := @theorem_4_2_4 -- 207:20-31
abbrev BoundedExtraction := @theorem_4_2_5_a -- 207:33-208:25
abbrev UnboundedAboveExtraction := @theorem_4_2_5_b -- 207:33-43
abbrev UnboundedBelowExtraction := @theorem_4_2_5_c -- 207:33-43
abbrev RelativeContinuityBySequences := @theorem_4_2_6 -- 208:28-209:6
abbrev ContinuousImageBound := @theorem_4_2_7 -- 209:11-29
abbrev EventualParityCriterion := @exercise_4_2_1 -- 209:31-34
abbrev OppositeParityLimits := @example_4_2_2 -- 206:5-34
abbrev EveryPositiveIntegerOccursRepeatedly := @exercise_4_2_3 -- 210:3-5
abbrev InfiniteLimitInheritance := @exercise_4_2_4 -- 210:6-7
abbrev AlternatingSubsequenceForcesZero := @exercise_4_2_5 -- 210:8-10
abbrev DecreasingSubsequenceLimit := @exercise_4_2_6 -- 210:11-12
abbrev BothInfiniteExtractions := @exercise_4_2_7 -- 210:13-14
abbrev InterlacingWithGrowingIndices := @answer_4_2_8 -- 565:25-25
abbrev NecessityOfBoundForUniqueCluster := @exercise_4_2_8 -- 210:15-18
abbrev DeletedSequenceTest := @exercise_4_2_9_a -- 210:19-25
abbrev BothOneSidedSequenceTests := @exercise_4_2_9_b -- 210:26-27
abbrev ExtremizersBySequentialCompactness := @exercise_4_2_10 -- 210:28-30
abbrev UniformityByPairedSequences := @exercise_4_2_11 -- 210:31-32
abbrev CommonImageLimit := @exercise_4_2_12 -- 210:33-37
abbrev SequentialDerivative := @exercise_4_2_13 -- 210:38-46

end Trench.IntroductionToRealAnalysis.Chapter04
