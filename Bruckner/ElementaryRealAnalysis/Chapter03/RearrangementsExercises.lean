import Bruckner.ElementaryRealAnalysis.Chapter03.RearrangementsExamples
import Bruckner.ElementaryRealAnalysis.Chapter03.RearrangementsRiemann
import Mathlib.SetTheory.Cardinal.Continuum

/-! §3.7.3. Distinguish summing two subseries, contracting blocks, and
permuting positions within blocks. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter03

open Filter Finset Rearrange
open scoped Topology

namespace Rearrange

theorem pairPrefixes (a : ℕ → ℝ) (n : ℕ) :
    sums (fun k => a (2 * k + 1) + a (2 * k)) n = sums a (2 * n) := by
  induction n with
  | zero => simp [sums]
  | succ n ih =>
    rw [pair, ← ih]
    simp only [sums, sum_range_succ]
    ring

def flipAt (b : ℕ → Bool) (n : ℕ) : ℕ :=
  if b (n / 2) then (if n % 2 = 0 then n + 1 else n - 1) else n

theorem flipEven (b : ℕ → Bool) (k : ℕ) :
    flipAt b (2 * k) = if b k then 2 * k + 1 else 2 * k := by
  simp [flipAt]

theorem flipOdd (b : ℕ → Bool) (k : ℕ) :
    flipAt b (2 * k + 1) = if b k then 2 * k else 2 * k + 1 := by
  unfold flipAt
  rw [show (2 * k + 1) / 2 = k by omega, if_neg (show (2 * k + 1) % 2 ≠ 0 by omega)]
  simp

theorem flipTwice (b : ℕ → Bool) (n : ℕ) : flipAt b (flipAt b n) = n := by
  obtain ⟨k, hk | hk⟩ : ∃ k, n = 2 * k ∨ n = 2 * k + 1 := ⟨n / 2, by omega⟩
  · subst n; cases h : b k <;> simp [flipEven, flipOdd, h]
  · subst n; cases h : b k <;> simp [flipEven, flipOdd, h]

def flips (b : ℕ → Bool) : Equiv.Perm ℕ := ⟨flipAt b, flipAt b, flipTwice b, flipTwice b⟩

theorem swapPairs {a : ℕ → ℝ} {x : ℝ} (ha : OrderedSum a x) (b : ℕ → Bool) :
    OrderedSum (a ∘ flips b) x := by
  have e (n : ℕ) : sums (a ∘ flips b) (2 * n) = sums a (2 * n) := by
    induction n with
    | zero => simp [sums]
    | succ n ih =>
      rw [pair, pair a, ih]
      cases h : b n <;> simp [flips, flipEven, flipOdd, h, add_right_comm]
  apply (blocks (k := 2) (by decide) ((null ha).comp (flips b).injective.nat_tendsto_atTop)).mpr
  simp only [e]
  exact (blocks (k := 2) (by decide) (null ha)).mp ha

end Rearrange

theorem exercise_3_7_4 (a : ℕ → ℝ) (x : ℝ) :
    (OrderedSum a x ↔ Tendsto a atTop (𝓝 0) ∧
      OrderedSum (fun k => a (2 * k + 1) + a (2 * k)) x) ∧
    ¬ ∃ σ : Equiv.Perm ℕ, ∀ b : ℕ → ℝ, ∀ k, b (σ k) = b (2 * k + 1) + b (2 * k) := by
  constructor
  · change OrderedSum a x ↔ Tendsto a atTop (𝓝 0) ∧
      Tendsto (sums (fun k => a (2 * k + 1) + a (2 * k))) atTop (𝓝 x)
    rw [show sums (fun k => a (2 * k + 1) + a (2 * k)) = (fun n => sums a (2 * n)) from
      funext (pairPrefixes a)]
    exact ⟨fun h => ⟨null h, (blocks (by decide : 0 < 2) (null h)).mp h⟩,
      fun h => (blocks (by decide : 0 < 2) h.1).mpr h.2⟩
  · rintro ⟨σ, h⟩
    have he := h (fun _ => 1) 0
    norm_num at he

abbrev PairGroupingCriterion := exercise_3_7_4

theorem exercise_3_7_3 (a : ℕ → ℝ) :
    ((∃ x y, OrderedSum (fun k => a (2 * k + 1)) x ∧ OrderedSum (fun k => a (2 * k)) y ∧
      OrderedSum a (x + y)) ↔
     (∃ x, OrderedSum (fun k => a (2 * k + 1)) x) ∧ (∃ y, OrderedSum (fun k => a (2 * k)) y)) ∧
    ¬ ∃ σ : Equiv.Perm ℕ, ∀ i j, σ.symm (2 * i + 1) < σ.symm (2 * j) := by
  refine ⟨⟨fun ⟨x, y, hx, hy, _⟩ => ⟨⟨x, hx⟩, ⟨y, hy⟩⟩, ?_⟩, ?_⟩
  · rintro ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
    refine ⟨x, y, hx, hy, (exercise_3_7_4 a _).1.mpr ⟨?_, theorem_3_8 hx hy⟩⟩
    intro U hU
    obtain ⟨M, hM⟩ := eventually_atTop.mp (show ∀ᶠ n in atTop, a (2 * n + 1) ∈ U from null hx hU)
    obtain ⟨N, hN⟩ := eventually_atTop.mp (show ∀ᶠ n in atTop, a (2 * n) ∈ U from null hy hU)
    change ∀ᶠ n in atTop, a n ∈ U
    refine eventually_atTop.mpr ⟨2 * (M + N), fun n hn => ?_⟩
    rcases (show n = 2 * (n / 2) ∨ n = 2 * (n / 2) + 1 by omega) with e | e
    · rw [e]; exact hN (n / 2) (by omega)
    · rw [e]; exact hM (n / 2) (by omega)
  · rintro ⟨σ, h⟩
    have hu := σ.symm.injective.nat_tendsto_atTop.comp (stride (by decide : 0 < 2) 1)
    obtain ⟨i, hi⟩ := (hu.eventually (eventually_ge_atTop (σ.symm (2 * 0)))).exists
    exact (not_lt.mpr hi) (h i 0)

abbrev SplitParitySubseries := exercise_3_7_3

theorem exercise_3_7_5 :
    ∃ σ : Equiv.Perm ℕ, (∀ k, σ (2 * k) = 2 * k + 1 ∧ σ (2 * k + 1) = 2 * k) ∧
      ∀ (a : ℕ → ℝ) (x : ℝ), OrderedSum a x ↔ OrderedSum (a ∘ σ) x := by
  refine ⟨flips (fun _ => true), fun k => by simp [flips, flipEven, flipOdd], fun a x =>
    ⟨fun h => swapPairs h _, fun h => ?_⟩⟩
  simpa only [Function.comp_def, flips, Equiv.coe_fn_mk, flipTwice] using
    swapPairs h (fun _ => true)

abbrev ReverseAdjacentPairs := exercise_3_7_5

namespace Rearrange

noncomputable abbrev weighted (α β : ℝ) (n : ℕ) :=
  if n % 2 = 0 then α / (n + 1 : ℝ) else -(β / (n + 1 : ℝ))

theorem decompose (α β : ℝ) (n : ℕ) :
    weighted α β n = ((α + β) / 2) * H n + ((α - β) / 2) * (1 / (n + 1 : ℝ)) := by
  obtain ⟨k, hk | hk⟩ : ∃ k, n = 2 * k ∨ n = 2 * k + 1 := ⟨n / 2, by omega⟩
  · subst n
    simp [weighted, H, pow_mul]
    ring
  · subst n
    rw [weighted, if_neg (show (2 * k + 1) % 2 ≠ 0 by omega)]
    simp [H, pow_succ, pow_mul]
    ring

end Rearrange

theorem exercise_3_7_7 (α β : ℝ) : (∃ x, OrderedSum (weighted α β) x) ↔ α = β := by
  obtain ⟨s, hs, _⟩ := alternating
  constructor
  · rintro ⟨x, hx⟩
    by_contra he
    let c := (α - β) / 2
    have hc : c ≠ 0 := div_ne_zero (sub_ne_zero.mpr he) two_ne_zero
    have ht := theorem_3_9 (Rearrange.sub hx (theorem_3_9 hs ((α + β) / 2))) c⁻¹
    have e : (fun n => c⁻¹ * (weighted α β n - (α + β) / 2 * H n)) =
        (fun n : ℕ => (1 / (n + 1) : ℝ)) := by
      funext n
      rw [decompose, add_sub_cancel_left]
      exact inv_mul_cancel_left₀ hc _
    rw [e] at ht
    exact not_tendsto_atTop_of_tendsto_nhds ht Real.tendsto_sum_range_one_div_nat_succ_atTop
  · rintro rfl
    have e : weighted α α = fun n => α * H n := by
      funext n
      rw [decompose]
      ring
    rw [e]
    exact ⟨_, theorem_3_9 hs α⟩

abbrev WeightedAlternatingHarmonicCriterion := exercise_3_7_7

theorem exercise_3_7_8 {a b : ℕ → ℝ} {f : ℕ → ℕ} (hf : StrictMono f)
    (hin : ∀ i, b (f i) = a i) (hout : ∀ j ∉ Set.range f, b j = 0) (x : ℝ) :
    OrderedSum a x ↔ OrderedSum b x := by
  have hit (n : ℕ) : ∃ k, n ≤ f k := ⟨n, hf.id_le n⟩
  let count := fun n => Nat.find (hit n)
  have hcount (n : ℕ) : n ≤ f (count n) := Nat.find_spec (hit n)
  have hlt (i n : ℕ) : i < count n ↔ f i < n := by
    exact ⟨fun h => lt_of_not_ge (Nat.find_min (hit n) h),
      fun h => hf.lt_iff_lt.mp (h.trans_le (hcount n))⟩
  have he (n : ℕ) : sums b n = sums a (count n) := by
    have sub : (range (count n)).image f ⊆ range n := by
      intro j hj
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hj
      exact mem_range.mpr ((hlt _ _).mp (mem_range.mp hi))
    unfold sums
    rw [← sum_subset sub (f := b) (by
      intro j hj hn
      apply hout
      rintro ⟨i, rfl⟩
      exact hn (mem_image.mpr ⟨i, mem_range.mpr ((hlt i n).mpr (mem_range.mp hj)), rfl⟩)),
      sum_image hf.injective.injOn]
    simp only [hin]
  have tc : Tendsto count atTop atTop := by
    refine tendsto_atTop.mpr fun i => ?_
    filter_upwards [eventually_ge_atTop (f i)] with n hn
    exact hf.le_iff_le.mp (hn.trans (hcount n))
  have cf (i : ℕ) : count (f i) = i :=
    le_antisymm (Nat.find_min' (hit (f i)) le_rfl) (hf.le_iff_le.mp (hcount (f i)))
  change Tendsto (sums a) atTop (𝓝 x) ↔ Tendsto (sums b) atTop (𝓝 x)
  constructor
  · intro h
    exact (h.comp tc).congr fun n => (he n).symm
  · intro h
    exact (h.comp hf.tendsto_atTop).congr fun n => by rw [Function.comp_apply, he, cf]

abbrev InsertZerosAnywhere := @exercise_3_7_8

theorem exercise_3_7_9 {a : ℕ → ℝ} {x : ℝ} (h : OrderedSum a x)
    (hf : {i | a i < 0}.Finite) : ∀ σ : Equiv.Perm ℕ, OrderedSum (a ∘ σ) x := by
  have hs : Summable (neg a) := by
    refine summable_of_hasFiniteSupport (hf.subset fun i hi => ?_)
    by_contra hc
    exact hi (max_eq_right (neg_nonpos.mpr (le_of_not_gt hc)))
  have ha : ∃ t, OrderedSum (fun n => |a n|) t :=
    by_contra fun hn => (p198_l27 h hn).2.1 hs
  exact fun σ => ((p195_l55 _ σ x).2 ((theorem_3_50 a x).mpr ⟨ha, h⟩)).tendsto_sum_nat

abbrev FinitelyManyNegativeTerms := @exercise_3_7_9

theorem exercise_3_7_10 {a : ℕ → ℝ} {x y : ℝ} (h : OrderedSum a x)
    (hn : ¬ ∃ t, OrderedSum (fun n => |a n|) t) (σ : Equiv.Perm ℕ)
    (hy : OrderedSum (a ∘ σ) y) : ConditionallyConvergent (a ∘ σ) := by
  rw [p198_l13, absolute]
  exact ⟨⟨y, hy⟩, fun hs => hn ((absolute a).mpr (σ.summable_iff.mp hs))⟩

abbrev ConvergentPermutationRemainsConditional := @exercise_3_7_10

theorem exercise_3_7_11_a :
    ∃ (a : ℕ → ℝ) (σ : Equiv.Perm ℕ) (x : ℝ), (¬ ∃ y, OrderedSum a y) ∧
      OrderedSum (a ∘ σ) x := by
  obtain ⟨s, hs, _, _, hn, _⟩ := example_3_47
  obtain ⟨σ, ht⟩ := (theorem_3_49 hs hn).2.1
  refine ⟨H ∘ σ, σ.symm, s, fun ⟨_, hy⟩ => not_tendsto_atTop_of_tendsto_nhds hy ht, ?_⟩
  simpa only [Function.comp_def, Equiv.apply_symm_apply] using hs

abbrev DivergenceReversedByPermutation := exercise_3_7_11_a

theorem exercise_3_7_11_b :
    ∃ a : ℕ → ℝ, (¬ ∃ y, OrderedSum a y) ∧ ∀ σ : Equiv.Perm ℕ, ¬ ∃ x, OrderedSum (a ∘ σ) x := by
  have h : ¬ ∃ x, OrderedSum (fun _ => 1) x := by
    rintro ⟨x, hx⟩
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds (null hx) : (1 : ℝ) = 0)
  exact ⟨fun _ => 1, h, fun _ => h⟩

abbrev DivergesInEveryOrder := exercise_3_7_11_b

theorem exercise_3_7_11_c {a : ℕ → ℝ} (hd : ¬ ∃ x, OrderedSum a x)
    (ht : ¬ Tendsto (sums a) atTop atTop) (hb : ¬ Tendsto (sums a) atTop atBot) :
    ∃ σ : Equiv.Perm ℕ, Tendsto (sums (a ∘ σ)) atTop atTop := by
  have hn : ¬ Summable a := fun h => hd ⟨_, h.hasSum.tendsto_sum_nat⟩
  apply toTop
  · intro hp
    have hq := (not_summable_iff_tendsto_nat_atTop_of_nonneg
      (f := neg a) (fun _ => le_max_right _ _)).mp (fun h => hn (of_parts hp h))
    apply hb
    refine tendsto_atBot.mpr fun b => ?_
    let p := ∑' n, pos a n
    filter_upwards [hq.eventually (eventually_ge_atTop (p - b))] with n h
    have hle : sums (pos a) n ≤ p := hp.sum_le_tsum _ (fun _ _ => le_max_right _ _)
    change p - b ≤ sums (neg a) n at h
    rw [splitSums]; linarith
  · intro hq
    have hp := (not_summable_iff_tendsto_nat_atTop_of_nonneg
      (f := pos a) (fun _ => le_max_right _ _)).mp (fun h => hn (of_parts h hq))
    apply ht
    refine tendsto_atTop.mpr fun b => ?_
    let q := ∑' n, neg a n
    filter_upwards [hp.eventually (eventually_ge_atTop (b + q))] with n h
    have hle : sums (neg a) n ≤ q := hq.sum_le_tsum _ (fun _ _ => le_max_right _ _)
    change b + q ≤ sums (pos a) n at h
    rw [splitSums]; linarith

abbrev OscillationCanBeSentToInfinity := @exercise_3_7_11_c

open Cardinal in
theorem exercise_3_7_12 {a : ℕ → ℝ} {x : ℝ} (h : OrderedSum a x)
    (_hn : ¬ ∃ t, OrderedSum (fun n => |a n|) t) :
    Cardinal.mk {σ : Equiv.Perm ℕ // OrderedSum (a ∘ σ) x} = 𝔠 := by
  let T := {σ : Equiv.Perm ℕ // OrderedSum (a ∘ σ) x}
  let F : (ℕ → Bool) → T := fun b => ⟨flips b, swapPairs h b⟩
  have hi : Function.Injective F := by
    intro b c he
    funext k
    have hk : flipAt b (2 * k) = flipAt c (2 * k) :=
      congrArg (fun z : T => z.val (2 * k)) he
    rw [flipEven, flipEven] at hk
    cases hb : b k <;> cases hc : c k <;> simp [hb, hc] at hk ⊢ <;> omega
  have hj : Function.Injective (fun z : T => (z.val : ℕ → ℕ)) :=
    fun _ _ he => Subtype.ext (Equiv.ext (congrFun he))
  apply le_antisymm
  · simpa only [← power_def, mk_nat, aleph0_power_aleph0] using mk_le_of_injective hj
  · simpa only [← power_def, mk_nat, mk_bool, two_power_aleph0] using mk_le_of_injective hi

abbrev ContinuumManySumPreservingPermutations := @exercise_3_7_12

end Bruckner.ElementaryRealAnalysis.Chapter03
