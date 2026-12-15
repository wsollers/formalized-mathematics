import Zorich.MathematicalAnalysis1.Chapter03.Existence
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.MetricSpace.Sequences

namespace Zorich.MathematicalAnalysis1.Chapter03
noncomputable section
open Filter Topology Set
variable {x y : ℕ → ℝ}

-- 111:101-103 definition Subsequence | A strictly increasing selection of slots.
def definition_3_1_11 (u v : ℕ → ℝ) := ∃ φ : ℕ → ℕ, StrictMono φ ∧ v = u ∘ φ

def oddSlot (n : ℕ) := 2*n
def evenSlot (n : ℕ) := 2*n+1
lemma oddInc : StrictMono oddSlot := by intro i j h; unfold oddSlot; omega
lemma evenInc : StrictMono evenSlot := by intro i j h; unfold evenSlot; omega

-- 111:104-106 example OddSelection | Odd ranks in order work; switching the first two does not.
theorem p111_l104 : definition_3_1_11 rank (fun n => 2*n+1) ∧
    ¬ definition_3_1_11 rank (fun n => if n = 0 then 3 else if n = 1 then 1 else 2*n+1) := by
  refine ⟨⟨oddSlot,oddInc,by ext n; simp [rank,oddSlot]⟩,?_⟩
  rintro ⟨φ,h,t⟩
  have m : StrictMono rank := by intro i j hij; unfold rank; gcongr
  have u := m.comp h
  rw [← t] at u
  have := u (show 0 < (1:ℕ) by decide)
  norm_num at this

-- 111:107-112:17 lemma BoundedSelection | A bounded real sequence has a convergent subsequence.
theorem lemma_3_1_1 (h : definition_3_1_5 x) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ definition_3_1_3 (x ∘ φ) := by
  obtain ⟨M,k⟩ := h
  obtain ⟨a,_,φ,hφ,t⟩ := isCompact_Icc.tendsto_subseq
    (fun n => show x n ∈ Icc (-M) M from abs_le.mp (k n).le)
  exact ⟨φ,hφ,a,t⟩

-- 112:18-30 definition InfiniteLimits | Positive, negative, and unsigned escape use distinct tests.
theorem definition_3_1_12 :
    (Tendsto x atTop atTop ↔ ∀ c : ℝ, ∃ N, ∀ n > N, c < x n) ∧
    (Tendsto x atTop atBot ↔ ∀ c : ℝ, ∃ N, ∀ n > N, x n < c) ∧
    (Tendsto (fun n => |x n|) atTop atTop ↔ ∀ c : ℝ, ∃ N, ∀ n > N, c < |x n|) := by
  simp only [atTop_basis_Ioi.tendsto_right_iff,atBot_basis_Iio.tendsto_right_iff,forall_true_left, mem_Ioi, mem_Iio,after, and_self]

-- 112:33-33 claim EscapeNotConvergence | Unsigned escape precludes a finite limit.
theorem p112_l33 (h : Tendsto (fun n => |x n|) atTop atTop) : ¬ definition_3_1_3 x :=
  fun ⟨_,t⟩ => not_tendsto_atTop_of_tendsto_nhds t.abs h

abbrev extSeq (u : ℕ → ℝ) (n : ℕ) : EReal := u n
abbrev lower (u : ℕ → ℝ) := liminf (extSeq u) atTop
abbrev upper (u : ℕ → ℝ) := limsup (extSeq u) atTop

-- 112:42-45 claim IncreasingTailInfima | With a lower bound, tail infima increase to a real or positive infinity.
theorem p112_l42 (h : BddBelow (range x)) : Monotone (low x) ∧
    (Tendsto (low x) atTop atTop ∨ definition_3_1_3 (low x)) := by
  have m : Monotone (low x) := by
    intro i j hij
    refine le_csInf (show (tailSet x j).Nonempty from ⟨x j,j,self_mem_Ici,rfl⟩) ?_
    rintro _ ⟨k,hk,rfl⟩
    exact csInf_le (h.mono (image_subset_range x (Ici i))) ⟨k,hij.trans hk,rfl⟩
  exact ⟨m,tendsto_atTop_of_monotone m⟩

-- 112:46-113:13 definition InferiorLimit | Extended-real limit of successive tail infima.
theorem definition_3_1_13 (u : ℕ → ℝ) :
    Tendsto (fun n => ⨅ i ≥ n, extSeq u i) atTop (𝓝 (lower u)) := by
  rw [lower,liminf_eq_iSup_iInf_of_nat]
  exact tendsto_atTop_iSup fun _ _ h => le_iInf₂ fun i hi => iInf₂_le i (h.trans hi)

-- 113:14-21 definition SuperiorLimit | Extended-real limit of successive tail suprema.
theorem definition_3_1_14 (u : ℕ → ℝ) :
    Tendsto (fun n => ⨆ i ≥ n, extSeq u i) atTop (𝓝 (upper u)) := by
  rw [upper,limsup_eq_iInf_iSup_of_nat]
  exact tendsto_atTop_iInf fun _ _ h => iSup₂_le fun i hi => le_iSup₂_of_le i (h.trans hi) le_rfl

-- 114:49-50 definition PartialLimit | Equivalence to a convergent subsequence includes both signed infinities.
theorem definition_3_1_15 (u : ℕ → ℝ) (a : EReal) :
    MapClusterPt a atTop (extSeq u) ↔
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (extSeq u ∘ φ) atTop (𝓝 a) :=
  ⟨fun t => t.tendsto_subseq,fun ⟨_,m,t⟩ => MapClusterPt.of_comp m.tendsto_atTop t.mapClusterPt⟩

-- 115:9-11 proposition ExtremePartialLimits | Both extrema are attained without boundedness.
theorem proposition_3_1_1_prime (u : ℕ → ℝ) :
    IsLeast {a | MapClusterPt a atTop (extSeq u)} (lower u) ∧
    IsGreatest {a | MapClusterPt a atTop (extSeq u)} (upper u) :=
  ⟨isLeast_mapClusterPt_liminf,isGreatest_mapClusterPt_limsup⟩

-- 114:73-74 claim ExtendedOrder | All real numbers lie strictly between the two endpoints.
theorem p114_l73 (a : ℝ) : (⊥ : EReal) < a ∧ (a : EReal) < ⊤ :=
  ⟨EReal.bot_lt_coe a,EReal.coe_lt_top a⟩

-- 114:51-68 proposition BoundedPartialLimits | In the bounded case both extrema are finite.
theorem proposition_3_1_1 (h : definition_3_1_5 x) :
    (⊥ : EReal) < lower x ∧ upper x < ⊤ ∧
    IsLeast {a | MapClusterPt a atTop (extSeq x)} (lower x) ∧
    IsGreatest {a | MapClusterPt a atTop (extSeq x)} (upper x) := by
  obtain ⟨M,k⟩ := h
  exact ⟨(EReal.bot_lt_coe (-M)).trans_le (le_liminf_of_le (by isBoundedDefault)
    (.of_forall fun n => EReal.coe_le_coe_iff.mpr (abs_lt.mp (k n)).1.le)),
    lt_of_le_of_lt (limsup_le_of_le (by isBoundedDefault)
      (.of_forall fun n => EReal.coe_le_coe_iff.mpr (abs_lt.mp (k n)).2.le)) (EReal.coe_lt_top M),
    proposition_3_1_1_prime x⟩

-- 112:49-113:6 claim UnboundedTails | Removing finitely many terms cannot supply a missing bound.
theorem p112_l49 :
    (¬ BddBelow (range x) → ∀ n : ℕ, (⨅ i ≥ n, extSeq x i) = ⊥) ∧
    (¬ BddAbove (range x) → ∀ n : ℕ, (⨆ i ≥ n, extSeq x i) = ⊤) := by
  constructor
  · intro h n
    apply (EReal.eq_bot_iff_forall_lt _).mpr
    intro a
    by_contra! k
    have s : IsBoundedUnder (· ≥ ·) atTop x := ⟨a,eventually_map.mpr
      ((eventually_ge_atTop n).mono fun i hi => EReal.coe_le_coe_iff.mp
        (k.trans (iInf₂_le i hi)))⟩
    exact h s.bddBelow_range
  · intro h n
    apply (EReal.eq_top_iff_forall_lt _).mpr
    intro a
    by_contra! k
    have s : IsBoundedUnder (· ≤ ·) atTop x := ⟨a,eventually_map.mpr
      ((eventually_ge_atTop n).mono fun i hi => EReal.coe_le_coe_iff.mp
        ((le_iSup₂ i hi).trans k))⟩
    exact h s.bddAbove_range

-- 114:69-115:8 claim UnboundedDirections | Extract a subsequence escaping in each missing direction.
theorem p114_l69 :
    (¬ BddBelow (range x) → lower x = ⊥ ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (x ∘ φ) atTop atBot) ∧
    (¬ BddAbove (range x) → upper x = ⊤ ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (x ∘ φ) atTop atTop) := by
  constructor
  · intro h
    have e : lower x = ⊥ := by simp [lower,liminf_eq_iSup_iInf_of_nat,p112_l49.1 h]
    obtain ⟨φ,m,t⟩ := (definition_3_1_15 x _).mp (proposition_3_1_1_prime x).1.1
    rw [e] at t
    exact ⟨e,φ,m,EReal.tendsto_coe_nhds_bot_iff.mp t⟩
  · intro h
    have e : upper x = ⊤ := by simp [upper,limsup_eq_iInf_iSup_of_nat,p112_l49.2 h]
    obtain ⟨φ,m,t⟩ := (definition_3_1_15 x _).mp (proposition_3_1_1_prime x).2.1
    rw [e] at t
    exact ⟨e,φ,m,EReal.tendsto_coe_nhds_top_iff.mp t⟩

-- 112:36-41 lemma GeneralSelection | Either a finite limit or escape faster than the rank is attainable.
theorem lemma_3_1_2 (u : ℕ → ℝ) : ∃ φ : ℕ → ℕ, StrictMono φ ∧
    (definition_3_1_3 (u ∘ φ) ∨ (∀ n, rank n < |u (φ n)|) ∧
      Tendsto (fun n => |u (φ n)|) atTop atTop) := by
  by_cases b : definition_3_1_5 u
  · obtain ⟨φ,m,t⟩ := lemma_3_1_1 b
    exact ⟨φ,m,.inl t⟩
  have ub : ¬ BddAbove (range fun n => |u n|) := fun h => b (definition_3_1_9.mp h)
  obtain ⟨_,φ,m,t⟩ := p114_l69.2 ub
  choose N k using fun i => eventually_atTop.mp (t.eventually (eventually_gt_atTop (rank i)))
  let ψ : ℕ → ℕ := Nat.rec (N 0) (fun i r => max (r+1) (N (i+1)))
  have s : StrictMono ψ := strictMono_nat_of_lt_succ fun i => lt_of_lt_of_le
    (Nat.lt_succ_self _) (le_max_left _ _)
  have d : ∀ i, N i ≤ ψ i := by
    rintro (_|i)
    · exact le_rfl
    · exact le_max_right _ _
  exact ⟨φ ∘ ψ,m.comp s,.inr ⟨fun i => k i _ (d i),t.comp s.tendsto_atTop⟩⟩

-- 115:12-19 corollary EqualExtrema | Existence of a signed extended limit is equality of the extrema.
theorem corollary_3_1_3_ext : (∃ a, Tendsto (extSeq x) atTop (𝓝 a)) ↔ lower x = upper x :=
  ⟨fun ⟨_,h⟩ => h.liminf_eq.trans h.limsup_eq.symm,fun e =>
    ⟨lower x,tendsto_of_liminf_eq_limsup rfl e.symm⟩⟩

-- 115:6-8 claim EndpointSqueeze | An extreme value at the opposite end forces signed escape.
theorem p115_l06 : (upper x = ⊥ → Tendsto x atTop atBot) ∧
    (lower x = ⊤ → Tendsto x atTop atTop) := by
  have l : lower x ≤ upper x := liminf_le_limsup
  exact ⟨fun h => EReal.tendsto_coe_nhds_bot_iff.mp
    (tendsto_of_liminf_eq_limsup (bot_unique (l.trans h.le)) h),
    fun h => EReal.tendsto_coe_nhds_top_iff.mp
    (tendsto_of_liminf_eq_limsup h (top_unique (h.ge.trans l)))⟩

-- 115:20-28 corollary AllSubsequences | The identity selection supplies the converse; all selections preserve a limit.
theorem corollary_3_1_4 : (definition_3_1_3 x ↔ ∀ φ : ℕ → ℕ, StrictMono φ →
    definition_3_1_3 (x ∘ φ)) ∧ (∀ φ : ℕ → ℕ, StrictMono φ →
      lower x ≤ lower (x ∘ φ) ∧ upper (x ∘ φ) ≤ upper x) := by
  refine ⟨⟨fun ⟨a,t⟩ φ h => ⟨a,t.comp h.tendsto_atTop⟩,fun h => h id strictMono_id⟩,?_⟩
  intro φ h
  have p := proposition_3_1_1_prime (x ∘ φ)
  have q := proposition_3_1_1_prime x
  exact ⟨q.1.2 (MapClusterPt.of_comp h.tendsto_atTop p.1.1),
    q.2.2 (MapClusterPt.of_comp h.tendsto_atTop p.2.1)⟩

-- 115:29-37 corollary UniquePartialLimit | Uniqueness is equivalent to equality; distinct extrema witness multiplicity.
theorem corollary_3_1_5 : (∃! a, MapClusterPt a atTop (extSeq x)) ↔ lower x = upper x := by
  obtain ⟨l,r⟩ := proposition_3_1_1_prime x
  exact ⟨fun ⟨_,_,h⟩ => (h _ l.1).trans (h _ r.1).symm,
    fun e => ⟨_,l.1,fun _ k => le_antisymm ((r.2 k).trans e.ge) (l.2 k)⟩⟩

lemma partialBounds {a : EReal} {φ : ℕ → ℕ} (m : StrictMono φ)
    (t : Tendsto (extSeq x ∘ φ) atTop (𝓝 a)) : lower x ≤ a ∧ a ≤ upper x := by
  have h := MapClusterPt.of_comp m.tendsto_atTop t.mapClusterPt
  exact ⟨(proposition_3_1_1_prime x).1.2 h,(proposition_3_1_1_prime x).2.2 h⟩

def signs (n : ℕ) := (-1:ℝ)^(n+1)
def mixed (n : ℕ) := if Even (n+1) then rank n else 1/rank n
lemma signsOdd (n : ℕ) : signs (oddSlot n) = -1 := by
  simp [signs,oddSlot,pow_succ,pow_mul]
lemma signsEven (n : ℕ) : signs (evenSlot n) = 1 := by
  simp [signs,evenSlot,pow_succ,pow_mul]
lemma mixedEven (n : ℕ) : mixed (evenSlot n) = rank (evenSlot n) :=
  if_pos ⟨n+1,by unfold evenSlot; omega⟩
lemma mixedOdd (n : ℕ) : mixed (oddSlot n) = 1/rank (oddSlot n) :=
  if_neg (by rintro ⟨a,h⟩; unfold oddSlot at h; omega)
lemma mixedSmall : Tendsto (mixed ∘ oddSlot) atTop (𝓝 0) :=
  (example_3_1_1.1.comp oddInc.tendsto_atTop).congr fun n => (mixedOdd n).symm
lemma mixedLarge : Tendsto (mixed ∘ evenSlot) atTop atTop :=
  (rankTop.comp evenInc.tendsto_atTop).congr fun n => (mixedEven n).symm

-- 112:31-32 counterexample EscapeFailure | The alternating ranks are unbounded but return to zero on odd slots.
theorem p112_l31 : ¬ definition_3_1_5 mixed ∧ ¬ Tendsto mixed atTop atTop ∧
    ¬ Tendsto mixed atTop atBot ∧ ¬ Tendsto (fun n => |mixed n|) atTop atTop := by
  refine ⟨?_,fun h => not_tendsto_atTop_of_tendsto_nhds mixedSmall (h.comp oddInc.tendsto_atTop),
    fun h => not_tendsto_atBot_of_tendsto_nhds mixedSmall (h.comp oddInc.tendsto_atTop),
    fun h => not_tendsto_atTop_of_tendsto_nhds mixedSmall.abs (h.comp oddInc.tendsto_atTop)⟩
  rintro ⟨M,h⟩
  obtain ⟨n,k⟩ := (mixedLarge.eventually (eventually_gt_atTop M)).exists
  exact k.not_ge (le_trans (le_abs_self _) (h _).le)

-- 113:23-40 example SignExtrema | Both signs recur, so both are partial limits.
theorem example_3_1_14 : lower signs = -1 ∧ upper signs = 1 := by
  have a : Tendsto (extSeq signs ∘ oddSlot) atTop (𝓝 (-1)) := by
    simpa [Function.comp_def,extSeq,signsOdd] using
      (tendsto_const_nhds (x := (-1:EReal)) (f := (atTop : Filter ℕ)))
  have b : Tendsto (extSeq signs ∘ evenSlot) atTop (𝓝 1) := by
    simp [Function.comp_def,extSeq,signsEven,tendsto_const_nhds]
  have d (n) : -1 ≤ extSeq signs n ∧ extSeq signs n ≤ 1 := by
    have h : |signs n| ≤ 1 := by simp [signs,abs_pow]
    unfold extSeq
    exact ⟨EReal.coe_le_coe_iff.mpr (abs_le.mp h).1, EReal.coe_le_coe_iff.mpr (abs_le.mp h).2⟩
  exact ⟨le_antisymm (partialBounds (x := signs) oddInc a).1
    (le_liminf_of_le (by isBoundedDefault) (.of_forall fun n => (d n).1)),
    le_antisymm (limsup_le_of_le (by isBoundedDefault) (.of_forall fun n => (d n).2))
      (partialBounds (x := signs) evenInc b).2⟩

-- 113:41-53 example MixedExtrema | The lower partial limit is zero and the upper one infinite.
theorem example_3_1_15 : lower mixed = 0 ∧ upper mixed = ⊤ := by
  have a := partialBounds (x := mixed) oddInc (EReal.tendsto_coe.mpr mixedSmall)
  have b := partialBounds (x := mixed) evenInc (EReal.tendsto_coe_nhds_top_iff.mpr mixedLarge)
  rw [EReal.coe_zero] at a
  refine ⟨le_antisymm a.1 (le_liminf_of_le (by isBoundedDefault) (.of_forall fun n => ?_)),
    top_unique b.2⟩
  have p := rank_pos n
  have : 0 ≤ mixed n := by unfold mixed; split <;> positivity
  unfold extSeq
  exact_mod_cast this

-- 113:54-66 example RankExtrema | Both extended extrema of the ranks are positive infinity.
theorem example_3_1_16 : lower rank = ⊤ ∧ upper rank = ⊤ :=
  let h := EReal.tendsto_coe_nhds_top_iff.mpr rankTop
  ⟨h.liminf_eq,h.limsup_eq⟩

-- 113:67-114:22 example AlternatingReciprocals | Squeeze both extrema to zero.
theorem example_3_1_17 : lower (fun n => signs n/rank n) = 0 ∧
    upper (fun n => signs n/rank n) = 0 := by
  have h : Tendsto (fun n => signs n/rank n) atTop (𝓝 0) :=
    (unitEnvelope fun n => by simp [signs,abs_div,abs_pow,abs_of_pos (rank_pos n)]).1
  have t := EReal.tendsto_coe.mpr h
  rw [EReal.coe_zero] at t
  exact ⟨t.liminf_eq,t.limsup_eq⟩

-- 114:23-33 example NegativeSquares | Negative squares escape below every bound.
theorem example_3_1_18 : lower (fun n => -(rank n)^2) = ⊥ ∧ upper (fun n => -(rank n)^2) = ⊥ :=
  let h := EReal.tendsto_coe_nhds_bot_iff.mpr
    (tendsto_neg_atTop_atBot.comp ((tendsto_pow_atTop (by decide : 2 ≠ (0:ℕ))).comp rankTop))
  ⟨h.liminf_eq,h.limsup_eq⟩

-- 114:34-46 example SignedRanks | Opposite parities escape in opposite directions.
theorem example_3_1_19 : lower (fun n => signs n*rank n) = ⊥ ∧
    upper (fun n => signs n*rank n) = ⊤ := by
  let u := fun n => signs n*rank n
  have a : Tendsto (u ∘ oddSlot) atTop atBot := by
    simpa [u,Function.comp_def,signsOdd] using (tendsto_neg_atTop_atBot.comp (rankTop.comp oddInc.tendsto_atTop))
  have b : Tendsto (u ∘ evenSlot) atTop atTop := by
    simpa [u,Function.comp_def,signsEven] using rankTop.comp evenInc.tendsto_atTop
  exact ⟨bot_unique (partialBounds (x := u) oddInc (EReal.tendsto_coe_nhds_bot_iff.mpr a)).1,
    top_unique (partialBounds (x := u) evenInc (EReal.tendsto_coe_nhds_top_iff.mpr b)).2⟩

abbrev Subsequence := @definition_3_1_11
abbrev OddSelection := @p111_l104
abbrev BoundedSelection := @lemma_3_1_1
abbrev InfiniteLimits := @definition_3_1_12
abbrev EscapeNotConvergence := @p112_l33
abbrev IncreasingTailInfima := @p112_l42
abbrev InferiorLimit := @definition_3_1_13
abbrev SuperiorLimit := @definition_3_1_14
abbrev PartialLimit := @definition_3_1_15
abbrev ExtremePartialLimits := @proposition_3_1_1_prime
abbrev ExtendedOrder := @p114_l73
abbrev BoundedPartialLimits := @proposition_3_1_1
abbrev UnboundedTails := @p112_l49
abbrev UnboundedDirections := @p114_l69
abbrev GeneralSelection := @lemma_3_1_2
abbrev EqualExtrema := @corollary_3_1_3_ext
abbrev EndpointSqueeze := @p115_l06
abbrev AllSubsequences := @corollary_3_1_4
abbrev UniquePartialLimit := @corollary_3_1_5
abbrev EscapeFailure := @p112_l31
abbrev SignExtrema := @example_3_1_14
abbrev MixedExtrema := @example_3_1_15
abbrev RankExtrema := @example_3_1_16
abbrev AlternatingReciprocals := @example_3_1_17
abbrev NegativeSquares := @example_3_1_18
abbrev SignedRanks := @example_3_1_19

end
end Zorich.MathematicalAnalysis1.Chapter03
