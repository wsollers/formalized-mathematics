import Tao.Analysis1.Chapter07.Condensation
import Mathlib.NumberTheory.ZetaValues

noncomputable section
namespace Tao.Analysis1.Chapter07
open Chapter06 Finset Filter
variable {a : Stream} {x y : ℝ}

-- 191:21-25 The displayed five-term shuffle preserves the total.
theorem p191_l21 (a b c d e : ℝ) : a+b+c+d+e = d+c+e+a+b := by ring
abbrev ReorderFiveTerms := p191_l21

-- 191:41-53 The sum of nonnegative terms is the least upper bound of the prefixes.
theorem p191_l41 (p : ∀ i, 0 ≤ a i) (h : SumsTo a x) :
    IsLUB (Set.range (fun n => Prefix a (n+1))) x := by
  refine ⟨?_,fun b hb => le_of_tendsto ((ShiftLimit _ _ 1).mp h)
    (Eventually.of_forall fun n => hb ⟨n,rfl⟩)⟩
  rintro _ ⟨n,rfl⟩
  exact prefix_le_limit p h (n+1)
abbrev PrefixSupremum := @p191_l41

-- 191:54-66 An injective map sends a prefix sum to the sum on its finite image.
theorem p191_l54 (a : Stream) {f : ℕ → ℕ} (hf : Function.Injective f) (k : ℕ) :
    Prefix (a ∘ f) k = ∑ n ∈ (range k).image f, a n :=
  (sum_image hf.injOn).symm
abbrev SumOnPrefixImage := @p191_l54

def shiftPath : Equiv.Perm ℕ where
  toFun i := if i%2=0 then i+2 else i-2
  invFun i := if i=0 then 1 else if i%2=0 then i-2 else i+2
  left_inv i := by dsimp only; split_ifs <;> first | contradiction | omega
  right_inv i := by dsimp only; split_ifs <;> first | contradiction | omega

-- 192:4-7 A permutation can send some member of every initial segment beyond that segment.
theorem p192_l04_counterexample :
    Function.Bijective shiftPath ∧ ∀ N : ℕ, ∃ i ≤ N, N < shiftPath i := by
  refine ⟨shiftPath.bijective,fun N => ⟨N-N%2,by omega,?_⟩⟩
  change N < if (N-N%2)%2=0 then N-N%2+2 else N-N%2-2
  split <;> omega
abbrev NoInvariantInitialSegment := p192_l04_counterexample

-- 192:4-19 Bound the image of the fixed segment through M, not the segment through the new bound N.
theorem p192_l04_corrected (f : ℕ → ℕ) (M : ℕ) :
    ∃ N : ℕ, (∀ i ≤ M, f i ≤ N) ∧ (range (M+1)).image f ⊆ range (N+1) := by
  obtain ⟨N,h⟩ := exists_nat_subset_range ((range (M+1)).image f)
  exact ⟨N,fun i hi => (mem_range.mp (h (mem_image_of_mem f (mem_range.mpr
    (Nat.lt_succ_of_le hi))))).le,h.trans (range_mono (Nat.le_succ N))⟩
abbrev BoundFixedPrefixImage := p192_l04_corrected

-- 192:8-24 Every finite injective selection of nonnegative terms is bounded above by the original sum.
theorem p192_l08 (p : ∀ i, 0 ≤ a i) (h : SumsTo a x) {f : ℕ → ℕ}
    (hf : Function.Injective f) (M : ℕ) : Prefix (a ∘ f) (M+1) ≤ x := by
  obtain ⟨N,_,s⟩ := p192_l04_corrected f M
  rw [p191_l54 a hf]
  exact (sum_le_sum_of_subset_of_nonneg s (fun i _ _ => p i)).trans (prefix_le_limit p h _)
abbrev SelectedPrefixBound := @p192_l08

-- 192:25-27 Apply the bound to the inverse permutation as well.
theorem p192_l25 (p : ∀ i, 0 ≤ a i) (h : SumsTo a x) (e : Equiv.Perm ℕ)
    (t : SumsTo (a ∘ e) y) : x = y := by
  have l : ∀ᶠ n in atTop, Prefix a (n+1) ≤ y := by
    apply Eventually.of_forall
    intro n
    simpa [Function.comp_def] using p192_l08 (fun i => p (e i)) t e.symm.injective n
  exact le_antisymm (le_of_tendsto ((ShiftLimit _ _ 1).mp h) l)
    (le_of_tendsto ((ShiftLimit _ _ 1).mp t) (Eventually.of_forall (p192_l08 p h e.injective)))
abbrev CompareWithInverse := @p192_l25

-- 191:28-40 A bijection preserves the sum of every convergent nonnegative series.
theorem proposition_7_4_1 (p : ∀ i, 0 ≤ a i) (h : SumsTo a x) (e : Equiv.Perm ℕ) :
    SumsTo (a ∘ e) x := by
  obtain ⟨y,t⟩ := (proposition_7_3_1 (a := a ∘ e) (fun i => p (e i))).mpr
    ⟨x,p192_l08 p h e.injective⟩
  rwa [p192_l25 p h e t]
abbrev PermuteNonnegativeSeries := @proposition_7_4_1

-- 192:33-35 Exchange the two members of every adjacent pair, from offsets zero and one.
def example_7_4_2_swap : Equiv.Perm ℕ where
  toFun i := if i%2=0 then i+1 else i-1
  invFun i := if i%2=0 then i+1 else i-1
  left_inv i := by dsimp only; split_ifs <;> omega
  right_inv i := by dsimp only; split_ifs <;> omega
abbrev SwapAdjacentPairs := example_7_4_2_swap

-- 192:35-37 Remove the zero summand of the natural-index Basel identity.
theorem example_7_4_2_value : SumsTo invSquare (Real.pi^2/6) := by
  have h : SumsTo (fun n : ℕ => (1:ℝ)/(n:ℝ)^2) (Real.pi^2/6) :=
    hasSum_zeta_two.tendsto_sum_nat
  have t := (DropPrefixLimit _ 1 _).mp h
  unfold invSquare
  simpa [Prefix,definition_7_2_2_prefix,add_comm] using t
abbrev OneBasedBaselSum := example_7_4_2_value

-- 192:28-37 The original and pair-swapped square reciprocals have the same specified value.
theorem example_7_4_2 :
    (∀ k, SwapAdjacentPairs (2*k) = 2*k+1 ∧ SwapAdjacentPairs (2*k+1) = 2*k) ∧
    SumsTo invSquare (Real.pi^2/6) ∧ SumsTo (invSquare ∘ SwapAdjacentPairs) (Real.pi^2/6) := by
  refine ⟨?_,example_7_4_2_value,proposition_7_4_1 (fun i => by unfold invSquare; positivity)
    example_7_4_2_value _⟩
  intro k
  simp [SwapAdjacentPairs,example_7_4_2_swap,Nat.add_mod]
abbrev SwappedSquareReciprocals := example_7_4_2

-- 192:55-193:8 Rearranging an absolutely convergent series preserves its absolute total.
theorem p192_l55 (h : SumsTo (fun i => |a i|) x) (e : Equiv.Perm ℕ) :
    SumsTo (fun i => |a (e i)|) x :=
  proposition_7_4_1 (a := fun i => |a i|) (fun _ => abs_nonneg _) h e
abbrev RearrangeAbsoluteTotal := @p192_l55

-- 193:15-24 Choose a common cutoff for the signed approximation and all absolute tails.
theorem p193_l15 (h : Absolute a) (t : SumsTo a x) (ε : ℝ) (he : 0 < ε) :
    ∃ N, |Prefix a (N+1)-x| ≤ ε/2 ∧
      ∀ p ≥ N, ∀ q ≥ N, |window (fun i => |a i|) p q| ≤ ε/2 := by
  obtain ⟨b,H⟩ := (SmallTailCriterion (fun i => |a i|)).mp h _ (half_pos he)
  obtain ⟨c,T⟩ := (WeakLimitCriterion _ _).mp t _ (half_pos he)
  exact ⟨max b c,T _ (by omega),fun p hp q hq => H _ (by omega) _ (by omega)⟩
abbrev CommonHalfBudgetCutoff := @p193_l15

-- 193:25-29 Every sufficiently long rearranged prefix contains the entire chosen original prefix.
theorem p193_l25 (e : Equiv.Perm ℕ) (N : ℕ) :
    ∃ M, ∀ k ≥ M, range (N+1) ⊆ (range (k+1)).image e := by
  obtain ⟨M,b,_⟩ := p192_l04_corrected e.symm N
  refine ⟨M,fun k hk i hi => mem_image.mpr ⟨e.symm i,?_,e.apply_symm_apply i⟩⟩
  exact mem_range.mpr (Nat.lt_succ_of_le ((b _ (Nat.le_of_lt_succ (mem_range.mp hi))).trans hk))
abbrev CoverOriginalPrefix := p193_l25

-- 193:29-49 Split off the original prefix and confine every extra index to a finite later interval.
theorem p193_l29 (a : Stream) (e : Equiv.Perm ℕ) (N k : ℕ)
    (h : range (N+1) ⊆ (range (k+1)).image e) :
    ∃ (s : Finset ℕ) (q : ℕ), N ≤ q ∧ s ⊆ Ico (N+1) (q+1) ∧
      Prefix (a ∘ e) (k+1) = Prefix a (N+1) + ∑ i ∈ s, a i := by
  let s := (range (k+1)).image e \ range (N+1)
  obtain ⟨q,hq⟩ := exists_nat_subset_range s
  refine ⟨s,max N q,le_max_left ..,fun i hi => ?_,?_⟩
  · have b := mem_range.mp (hq hi)
    have c := (mem_sdiff.mp hi).2
    rw [mem_range] at c
    rw [mem_Ico]; omega
  · rw [p191_l54 a e.injective,add_comm (Prefix a (N+1))]
    exact (sum_sdiff h).symm
abbrev SplitRearrangedPrefix := p193_l29

-- 193:50-65 Bound the extra signed sum by the sum of the magnitudes over its enclosing interval.
theorem p193_l50 (a : Stream) (s : Finset ℕ) (N q : ℕ) (u : s ⊆ Ico (N+1) (q+1)) :
    |∑ i ∈ s, a i| ≤ |window (fun i => |a i|) (N+1) q| :=
  (abs_sum_le_sum_abs _ _).trans ((sum_le_sum_of_subset_of_nonneg u
    (fun _ _ _ => abs_nonneg _)).trans (le_abs_self _))
abbrev ExtraTermsBound := p193_l50

-- 193:65-67 The signed target is L′, with the two half budgets used separately.
theorem p193_l65_corrected (h : Absolute a) (t : SumsTo a x) (e : Equiv.Perm ℕ) :
    SumsTo (a ∘ e) x := by
  apply (ShiftLimit _ _ 1).mpr
  apply (WeakLimitCriterion _ _).mpr
  intro ε he
  obtain ⟨N,u,b⟩ := p193_l15 h t ε he
  obtain ⟨M,H⟩ := p193_l25 e N
  refine ⟨M,fun k hk => ?_⟩
  obtain ⟨s,q,hq,sub,eq⟩ := p193_l29 a e N k (H k hk)
  have w := (p193_l50 a s N q sub).trans (b _ (Nat.le_succ _) _ hq)
  rw [eq,add_sub_right_comm]
  exact (abs_add_le ..).trans (by linarith)
abbrev SignedTargetAfterPermutation := @p193_l65_corrected

-- 193:65-67 A negative singleton and the identity permutation separate the two target values.
theorem p193_l65_counterexample :
    ∃ a : Stream, SumsTo (fun i => |a i|) 1 ∧ SumsTo a (-1) ∧
    ¬SumsTo (a ∘ Equiv.refl ℕ) 1 ∧ ∀ k, 1 < |Prefix a (k+1)-1| := by
  let a : Stream := fun i => if i = 0 then -1 else 0
  have t : SumsTo a (-1) := (hasSum_ite_eq (0 : ℕ) (-1:ℝ)).tendsto_sum_nat
  refine ⟨a,?_,t,fun h => (by norm_num : (-1:ℝ) ≠ 1) (remark_7_2_3 t h),?_⟩
  · have e : (fun i => |a i|) = (fun i => if i = 0 then (1:ℝ) else 0) := by
      funext i; by_cases z : i = 0 <;> simp [a,z]
    rw [e]
    exact (hasSum_ite_eq (0 : ℕ) (1:ℝ)).tendsto_sum_nat
  · intro k; norm_num [Prefix,definition_7_2_2_prefix,a]
abbrev SignedVersusAbsoluteTarget := p193_l65_counterexample

-- 192:41-54 Both convergence of magnitudes and the signed value survive every permutation.
theorem proposition_7_4_3 (h : Absolute a) (e : Equiv.Perm ℕ) :
    Absolute (a ∘ e) ∧ ∃ L, SumsTo a L ∧ SumsTo (a ∘ e) L := by
  obtain ⟨k,_⟩ := proposition_7_2_9 h
  exact ⟨⟨_,p192_l55 (a := a) (valueSums h) e⟩,_,valueSums k,p193_l65_corrected h (valueSums k) e⟩
abbrev AbsoluteRearrangement := @proposition_7_4_3

-- 194:37-41 Compare the absolute prefix through M with the original one through f(M).
theorem exercise_7_4_1_hint (a : Stream) {f : ℕ → ℕ} (hf : StrictMono f) (M : ℕ) :
    Prefix (fun i => |a (f i)|) (M+1) ≤ Prefix (fun i => |a i|) (f M+1) := by
  rw [show (fun i => |a (f i)|) = (fun i => |a i|) ∘ f by rfl,p191_l54 _ hf.injective]
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => abs_nonneg _)
  intro j hj
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
  exact mem_range.mpr (Nat.lt_succ_of_le (hf.monotone (Nat.le_of_lt_succ (mem_range.mp hi))))
abbrev SubseriesPrefixBound := @exercise_7_4_1_hint

-- 194:33-41 Any strictly increasing selection preserves absolute convergence, not necessarily the value.
theorem exercise_7_4_1 (h : Absolute a) (f : ℕ → ℕ) (hf : ∀ i, f (i+1) > f i) :
    Absolute (a ∘ f) := by
  obtain ⟨M,H⟩ := (proposition_7_3_1 (a := fun i => |a i|) (fun _ => abs_nonneg _)).mp h
  exact (proposition_7_3_1 (a := fun i => |a (f i)|) (fun _ => abs_nonneg _)).mpr
    ⟨M,fun n => (exercise_7_4_1_hint a (strictMono_nat_of_lt_succ hf) n).trans (H _)⟩
abbrev AbsoluteSubseries := @exercise_7_4_1

end Tao.Analysis1.Chapter07
