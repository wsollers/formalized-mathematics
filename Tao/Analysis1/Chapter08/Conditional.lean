import Tao.Analysis1.Chapter08.Families
import Mathlib.Topology.Instances.EReal.Lemmas

/-! §8.2. No unordered value is attached to a merely conditional series. -/
noncomputable section
namespace Tao.Analysis1.Chapter08
open Chapter06 Chapter07 Chapter07.Greedy Function Filter Finset
open scoped Topology
variable {a : Stream}

def indices (a : Stream) (b : Bool) := {n | side a n = b}
def terms (a : Stream) (b : Bool) (i : indices a b) := a i

-- 210:7-9 Zero belongs on the positive side; the two sides partition all indices.
theorem p210_l08 (a : Stream) :
    indices a true = {i | 0 ≤ a i} ∧ indices a false = {i | a i < 0} ∧
    indices a true ∪ indices a false = Set.univ ∧ indices a true ∩ indices a false = ∅ := by
  simp [indices,side,Set.ext_iff,le_or_gt,not_le]
abbrev SignPartition := p210_l08

-- 211:33-34 Bounded mass on either sign would force absolute convergence by the limit laws.
theorem exercise_8_2_4_hint (h : OnlyConditional a) (b : Bool) :
    ¬ Summable (terms a b) := by
  intro s
  have q : Summable (part a b) := by
    have k : Summable (fun i : indices a b => |a i|) := s.abs
    have k := (summable_subtype_iff_indicator (s := indices a b) (f := fun i => |a i|)).mp k
    apply k.congr
    intro i
    by_cases hv : side a i = b <;> simp [part,indices,Set.indicator,hv]
  obtain ⟨n,hn⟩ := unbounded h b (∑' i, part a b i)
  exact hn.not_ge (q.sum_le_tsum (range (n+1)) fun i _ => pos a b i)
abbrev NeitherSignSummable := @exercise_8_2_4_hint

-- 211:33-34 Even ordinary convergence fails along every bijective listing of either sign.
theorem exercise_8_2_4 (h : OnlyConditional a) (b : Bool) (e : ℕ ≃ indices a b) :
    ¬ Conditional (terms a b ∘ e) ∧ ¬ Absolute (terms a b ∘ e) := by
  have na : ¬ Absolute (terms a b ∘ e) := fun k =>
    exercise_8_2_4_hint h b (e.summable_iff.mp ((AbsoluteSummabilityBridge _).mp k))
  refine ⟨fun ⟨L,t⟩ => na ?_,na⟩
  cases b
  · have eq : (fun i => |(terms a false ∘ e) i|) =
        (fun i => (-1:ℝ) * (terms a false ∘ e) i) := by
      funext i
      have hi : a (e i) < 0 := by
        have u := (e i).property
        simpa [indices,side] using u
      simp [terms,abs_of_neg hi]
    exact ⟨_,eq.symm ▸ ScaleOrderedSum t (-1)⟩
  · exact (NonnegativeConvergence (a := terms a true ∘ e) (fun i => by
      have u := (e i).property
      simpa [indices,side,terms] using u)).mpr ⟨L,t⟩
abbrev OneSignOrderedDivergence := @exercise_8_2_4

-- 210:4-14 Both sign subseries fail absolute and ordinary convergence.
theorem lemma_8_2_7 (h : OnlyConditional a) (b : Bool) :
    ¬ FamilyAbsolute (terms a b) ∧ ∀ e : ℕ ≃ indices a b,
      ¬ Conditional (terms a b ∘ e) ∧ ¬ Absolute (terms a b ∘ e) :=
  ⟨fun k => exercise_8_2_4_hint h b (FamilySummability.mp k),exercise_8_2_4 h b⟩
abbrev BothSignSeriesDiverge := @lemma_8_2_7

-- 210:26-35 Each sign occurs infinitely often and its increasing listing is still divergent.
theorem p210_l30 (h : OnlyConditional a) (b : Bool) :
    (indices a b).Infinite ∧ ∃ e : ℕ ≃o indices a b, ¬ Absolute (terms a b ∘ e) := by
  have inf : (indices a b).Infinite := by
    intro fin
    letI := fin.fintype
    exact exercise_8_2_4_hint h b (Summable.of_finite)
  letI := inf.to_subtype
  exact ⟨inf,Nat.Subtype.orderIsoOfNat _,(exercise_8_2_4 h b
    (Nat.Subtype.orderIsoOfNat _).toEquiv).2⟩
abbrev InfiniteSignListings := @p210_l30

-- 210:40-211:8 The next index is the least unused one on the requested side, including ties.
theorem p210_l40 (h : OnlyConditional a) (L : ℝ) (j : ℕ) :
    let b := decide (Prefix (a ∘ order h L 0) j < L)
    (unused (indices a b) (order h L 0) j).Nonempty ∧
      IsLeast (unused (indices a b) (order h L 0) j) (order h L 0 j) := by
  let b := decide (Prefix (a ∘ order h L 0) j < L)
  have s : side a (order h L 0 j) = b := by
    rw [chosen]
    have t : Prefix (a ∘ order h L 0) j = ∑ i ∈ used h L 0 j, a i := total h L 0 j
    simp [b,want,t]
  refine ⟨(p200_l26 (p210_l30 h b).1 _ j).nonempty,
    ⟨s,fun i hi eq => hi.ne (inj h L 0 eq).symm⟩,?_⟩
  intro i hi
  by_contra! lt
  have m := earlier h L 0 j i lt (hi.1.trans s.symm)
  rw [history] at m
  obtain ⟨k,hk,eq⟩ := mem_image.mp m
  exact hi.2 k (mem_range.mp hk) eq.symm
abbrev LeastUnusedSignRule := @p210_l40

-- 211:10 The greedy recursion never repeats an index.
theorem p211_l10 (h : OnlyConditional a) (L : ℝ) : Injective (order h L 0) := inj h L 0
abbrev GreedyInjective := @p211_l10

-- 211:11-12 Both sides of the target test occur after every cutoff.
theorem p211_l11 (h : OnlyConditional a) (L : ℝ) (N : ℕ) :
    (∃ n ≥ N, Prefix (a ∘ order h L 0) n < L) ∧
    ∃ n ≥ N, L ≤ Prefix (a ∘ order h L 0) n := by
  obtain ⟨i,hi,u⟩ := recurring h L 0 le_rfl true N
  obtain ⟨j,hj,v⟩ := recurring h L 0 le_rfl false N
  refine ⟨⟨i,hi,?_⟩,j,hj,?_⟩
  · simpa [balance] using (test h L 0 i).mp u
  · simpa [v,balance] using test h L 0 j
abbrev BothGreedyCasesRecur := @p211_l11

-- 211:13 No index can be passed over permanently.
theorem p211_l13 (h : OnlyConditional a) (L : ℝ) : Surjective (order h L 0) :=
  onto h L 0 le_rfl
abbrev GreedySurjective := @p211_l13

-- 211:14-15 The rearranged terms still tend to zero.
theorem p211_l14 (h : OnlyConditional a) (L : ℝ) : Approaches (a ∘ order h L 0) 0 :=
  (SingletonTailTest h.1).comp (escape h L 0)
abbrev GreedyTermsVanish := @p211_l14

-- 211:16-19 The vanishing overshoots trap the prefixes at the target.
theorem p211_l16 (h : OnlyConditional a) (L : ℝ) : SumsTo (a ∘ order h L 0) L :=
  (WeakLimitCriterion ..).mpr (trap h L)
abbrev GreedyReachesTarget := @p211_l16

-- 211:35 The actual recursive choice is a permutation with the claimed limit and no absolute sum.
theorem exercise_8_2_5 (h : OnlyConditional a) (L : ℝ) :
    Bijective (order h L 0) ∧ SumsTo (a ∘ order h L 0) L ∧ ¬ Absolute (a ∘ order h L 0) := by
  let e := permutation h L 0 le_rfl
  exact ⟨⟨p211_l10 h L,p211_l13 h L⟩,p211_l16 h L,fun k =>
    h.2 ((AbsoluteSummabilityBridge _).mpr (e.summable_iff.mp ((AbsoluteSummabilityBridge _).mp k)))⟩
abbrev VerifyGreedyRearrangement := @exercise_8_2_5

-- 210:19-24 A merely conditional series admits every real value by rearrangement.
theorem theorem_8_2_8 (h : OnlyConditional a) (L : ℝ) :
    ∃ f : ℕ → ℕ, Bijective f ∧ SumsTo (a ∘ f) L ∧ ¬ Absolute (a ∘ f) :=
  ⟨_,exercise_8_2_5 h L⟩
abbrev RiemannRearrangement := @theorem_8_2_8

-- 211:36-212:5 Raise the target with used negative mass; eventually even downward steps stay high.
theorem exercise_8_2_6_up (h : OnlyConditional a) :
    ∃ e : Equiv.Perm ℕ, Tendsto (Prefix (a ∘ e)) atTop atTop := by
  let e := permutation h 0 1 zero_le_one
  refine ⟨e,tendsto_atTop.2 fun M => ?_⟩
  obtain ⟨C,_,bound⟩ := ConvergentMajorant a ⟨0,SingletonTailTest h.1⟩
  obtain ⟨k,hk⟩ := unbounded h false (M+C)
  obtain ⟨N,H⟩ := CoverOriginalPrefix e k
  have high (n : ℕ) (hn : N+1 ≤ n) (down : side a (order h 0 1 n) = false) :
      M+C < balance h 0 1 n := by
    have sub : range (k+1) ⊆ used h 0 1 n := by
      rw [history]
      exact (H N le_rfl).trans (image_subset_image (range_mono hn))
    have v : Prefix (part a false) (k+1) ≤ ledger h 0 1 false n :=
      sum_le_sum_of_subset_of_nonneg sub fun i _ _ => pos a false i
    exact hk.trans_le (v.trans (by simpa [down] using test h 0 1 n))
  obtain ⟨j,hj,d⟩ := recurring h 0 1 zero_le_one false (N+1)
  refine eventually_atTop.2 ⟨j,fun n hn => ?_⟩
  change M ≤ balance h 0 1 n
  induction n, hn using Nat.le_induction with
  | base => linarith [high j hj d, (abs_nonneg _).trans (bound 0)]
  | succ n hn ih =>
    change M ≤ Prefix (a ∘ order h 0 1) (n+1)
    rw [prefix_succ]
    change M ≤ balance h 0 1 n + a (order h 0 1 n)
    cases u : side a (order h 0 1 n) with
    | false => linarith [high n (hj.trans hn) u,(abs_le.mp (bound (order h 0 1 n))).1]
    | true => exact ih.trans (le_add_of_nonneg_right (by simpa [side] using u))
abbrev DriftToPositiveInfinity := @exercise_8_2_6_up

-- 212:17 Apply the upward construction to the negated terms.
theorem exercise_8_2_6_down (h : OnlyConditional a) :
    ∃ e : Equiv.Perm ℕ, Tendsto (Prefix (a ∘ e)) atTop atBot := by
  have k : OnlyConditional (fun i => -a i) := by
    obtain ⟨L,t⟩ := h.1
    refine ⟨⟨-L,by simpa using ScaleOrderedSum t (-1)⟩,?_⟩
    simpa [Absolute,definition_7_2_8] using h.2
  obtain ⟨e,u⟩ := exercise_8_2_6_up k
  refine ⟨e,tendsto_atBot.2 fun M => ?_⟩
  filter_upwards [u.eventually (eventually_ge_atTop (-M))] with n hn
  simpa [Prefix,definition_7_2_2_prefix,sum_neg_distrib] using hn
abbrev DriftToNegativeInfinity := @exercise_8_2_6_down

-- 212:5-17 Both envelopes of the partial sums have the prescribed infinite endpoint.
theorem exercise_8_2_6 (h : OnlyConditional a) :
    (∃ e : Equiv.Perm ℕ, LowerLimit (Prefix (a ∘ e)) = ⊤ ∧ UpperLimit (Prefix (a ∘ e)) = ⊤) ∧
    (∃ e : Equiv.Perm ℕ, LowerLimit (Prefix (a ∘ e)) = ⊥ ∧ UpperLimit (Prefix (a ∘ e)) = ⊥) := by
  obtain ⟨e,u⟩ := exercise_8_2_6_up h
  obtain ⟨d,v⟩ := exercise_8_2_6_down h
  have t := EReal.tendsto_coe_atTop.comp u
  have b := EReal.tendsto_coe_atBot.comp v
  exact ⟨⟨e,(EnvelopeBridge _).2.trans t.liminf_eq,(EnvelopeBridge _).1.trans t.limsup_eq⟩,
    ⟨d,(EnvelopeBridge _).2.trans b.liminf_eq,(EnvelopeBridge _).1.trans b.limsup_eq⟩⟩
abbrev InfinitePrefixEnvelopes := @exercise_8_2_6

-- 212:5-17 Every fixed tail has the same extended divergence, not a real sum.
theorem exercise_8_2_6_tails (h : OnlyConditional a) :
    (∃ e : Equiv.Perm ℕ, ∀ N, Tendsto (fun k => Prefix (a ∘ e) k - Prefix (a ∘ e) N)
      atTop atTop) ∧
    (∃ e : Equiv.Perm ℕ, ∀ N, Tendsto (fun k => Prefix (a ∘ e) k - Prefix (a ∘ e) N)
      atTop atBot) := by
  obtain ⟨e,u⟩ := exercise_8_2_6_up h
  obtain ⟨d,v⟩ := exercise_8_2_6_down h
  constructor
  · refine ⟨e,fun N => tendsto_atTop.2 fun M => ?_⟩
    exact (u.eventually (eventually_ge_atTop (M + Prefix (a ∘ e) N))).mono fun _ x =>
      le_sub_iff_add_le.mpr x
  · refine ⟨d,fun N => tendsto_atBot.2 fun M => ?_⟩
    exact (v.eventually (eventually_le_atBot (M + Prefix (a ∘ d) N))).mono fun _ x =>
      sub_le_iff_le_add.mpr x
abbrev AllFixedTailsDiverge := @exercise_8_2_6_tails

-- 212:5-17 If all the displayed real tails exist, they tend to zero instead.
theorem exercise_8_2_6_obstruction (u : Stream) (t : ∀ N, SumsTo (fun i => a (N+i)) (u N)) :
    Approaches u 0 := by
  have s : SumsTo a (u 0) := by simpa using t 0
  have e : u = fun N => u 0 - Prefix a N := funext fun N =>
    UniqueOrderedSum (t N) ((exercise_7_2_5_hint a N (u 0)).mp s)
  have z : Approaches (fun N => u 0 - Prefix a N) 0 := by simpa using s.const_sub (u 0)
  exact e.symm ▸ z
abbrev RealTailsCannotEscape := @exercise_8_2_6_obstruction

end Tao.Analysis1.Chapter08
