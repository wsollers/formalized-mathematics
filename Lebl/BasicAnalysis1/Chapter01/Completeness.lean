import Lebl.BasicAnalysis1.Chapter01.OrderExercises
import Mathlib.Algebra.Order.Archimedean.Real.Hom
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Int.LeastGreatest
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Tactic.FieldSimp

noncomputable section
namespace Lebl.BasicAnalysis1.Chapter01
open Set

private theorem archOfComplete {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (hc : LeastUpperBoundProperty K) : Archimedean K := by
  apply archimedean_iff_nat_lt.mpr
  intro x
  by_contra! h
  have hb : BddAbove (range (Nat.cast : ℕ → K)) := by
    refine ⟨x, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact h n
  obtain ⟨b, hs⟩ := hc _ (range_nonempty _) hb
  have : b ≤ b - 1 := by
    apply hs.2
    rintro _ ⟨n, rfl⟩
    have hn : ((n + 1 : ℕ) : K) ≤ b := hs.1 ⟨n + 1, rfl⟩
    rw [Nat.cast_add, Nat.cast_one] at hn
    linarith
  linarith

theorem theorem_1_2_1 (K : Type*) [Field K] [LinearOrder K] [IsStrictOrderedRing K] :
    LeastUpperBoundProperty ℝ ∧ StrictMono (Rat.cast : ℚ → ℝ) ∧
    (LeastUpperBoundProperty K → ∃! e : K ≃+*o ℝ, ∀ q : ℚ, e q = q) := by
  refine ⟨p024_l32, fun _ _ h => by exact_mod_cast h, ?_⟩
  intro hc
  letI := archOfComplete hc
  obtain ⟨f⟩ := Real.nonemptyOrderRingHom K
  have hm : StrictMono f := by
    intro a b h
    exact lt_of_le_of_ne (f.monotone' h.le) (fun e => h.ne (f.toRingHom.injective e))
  have onto : Function.Surjective f := by
    intro y
    let A := {x : K | f x ≤ y}
    obtain ⟨p, hp⟩ := exists_rat_lt y
    obtain ⟨q, hq⟩ := exists_rat_gt y
    have hn : A.Nonempty := ⟨p, by change f (p : K) ≤ y; simpa using hp.le⟩
    have hb : BddAbove A := ⟨q, fun x hx => hm.le_iff_le.mp
      ((show f x ≤ y from hx).trans (by simpa using hq.le))⟩
    obtain ⟨b, hs⟩ := hc A hn hb
    refine ⟨b, le_antisymm ?_ ?_⟩
    · by_contra! h
      obtain ⟨r, hr, hr'⟩ := exists_rat_btwn h
      have ub : (r : K) ∈ upperBounds A := fun x hx => hm.le_iff_le.mp
        ((show f x ≤ y from hx).trans (by simpa using hr.le))
      exact hr'.not_ge (by simpa using hm.monotone (hs.2 ub))
    · by_contra! h
      obtain ⟨r, hr, hr'⟩ := exists_rat_btwn h
      have hrA : (r : K) ∈ A := by change f (r : K) ≤ y; simpa using hr'.le
      exact hr.not_ge (by simpa using hm.monotone (hs.1 hrA))
  let e : K ≃+*o ℝ := ⟨RingEquiv.ofBijective f.toRingHom ⟨hm.injective, onto⟩, hm.le_iff_le⟩
  exact ⟨e, fun q => map_ratCast e q, fun _ _ => Subsingleton.elim _ _⟩
abbrev CompleteOrderedFieldUniqueness := theorem_1_2_1

theorem p029_l15 (n : ℕ) (m k : ℚ) (h : m < k) :
    0 < (n : ℚ) + 1 ∧ 0 < 1 / ((n : ℚ) + 1) ∧ m / (n + 1) < k / (n + 1) := by
  have hn : 0 < (n : ℚ) + 1 := by
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.cast_succ]; linarith
  exact ⟨hn, one_div_pos.mpr hn, div_lt_div_of_pos_right h hn⟩
abbrev PositiveIndicesAndQuotients := p029_l15

theorem proposition_1_2_2 {x : ℝ} (h : ∀ ε : ℝ, 0 < ε → x ≤ ε) : x ≤ 0 := by
  by_contra! hx
  linarith [h (x / 2) (by positivity)]
abbrev NonpositiveByArbitraryTolerance := @proposition_1_2_2

theorem p029_l24 (x : ℝ) :
    (0 ≤ x → (∀ ε : ℝ, 0 < ε → x ≤ ε) → x = 0) ∧
    ((∀ ε : ℝ, 0 < ε → |x| ≤ ε) → x = 0) ∧
    ((∀ ε : ℝ, 0 < ε → -ε ≤ x) → 0 ≤ x) :=
  ⟨fun hx h => le_antisymm (proposition_1_2_2 h) hx,
    fun h => abs_eq_zero.mp (le_antisymm (proposition_1_2_2 h) (abs_nonneg _)),
    fun h => neg_nonpos.mp (proposition_1_2_2 (fun ε he => by linarith [h ε he]))⟩
abbrev ThreeToleranceTests := p029_l24

theorem p029_l29 {a b : ℝ} (h : a < b) :
    (a + b) / 2 ∈ Ioo a b ∧ (Ioo a b).Infinite :=
  ⟨⟨by linarith, by linarith⟩, Ioo_infinite h⟩
abbrev MidpointAndInfinitelyManyIntermediates := @p029_l29

theorem p030_l13 {s : ℝ} (hs : 0 < s) (h : s ^ 2 < 2) :
    ∃ d : ℝ, 0 < d ∧ d < 1 ∧ d < (2 - s ^ 2) / (2 * s + 1) ∧ (s + d) ^ 2 < 2 := by
  have hp : 0 < 2 * s + 1 := by positivity
  obtain ⟨d, hd, hd'⟩ := exists_between (lt_min zero_lt_one (div_pos (sub_pos.mpr h) hp))
  obtain ⟨h₁, h₂⟩ := lt_min_iff.mp hd'
  exact ⟨d, hd, h₁, h₂, by nlinarith [(lt_div_iff₀ hp).mp h₂]⟩
abbrev BelowSquareCutStep := @p030_l13

theorem p030_l28 {s : ℝ} (hs : 0 < s) (h : 2 < s ^ 2) :
    let d := (s ^ 2 - 2) / (2 * s)
    0 < d ∧ s - d = s / 2 + 1 / s ∧ 0 < s - d ∧ 2 < (s - d) ^ 2 ∧
      s - d ∈ upperBounds {x : ℝ | x ^ 2 < 2} := by
  intro d
  have hd : 0 < d := div_pos (sub_pos.mpr h) (by positivity)
  have he : s - d = s / 2 + 1 / s := by dsimp [d]; field_simp; ring
  have hp : 0 < s - d := by rw [he]; positivity
  have hh : d * (2 * s) = s ^ 2 - 2 := div_mul_cancel₀ _ (by positivity)
  have h' : 2 < (s - d) ^ 2 := by nlinarith [sq_pos_of_ne_zero hd.ne']
  refine ⟨hd, he, hp, h', ?_⟩
  intro x hx
  change x ^ 2 < 2 at hx
  nlinarith
abbrev AboveSquareCutStep := @p030_l28

theorem example_1_2_3 :
    (∃! r : ℝ, 0 < r ∧ r ^ 2 = 2) ∧
    IsLUB {x : ℝ | x ^ 2 < 2} (Real.sqrt 2) ∧ 1 ≤ Real.sqrt 2 := by
  let A := {x : ℝ | x ^ 2 < 2}
  have h1 : (1 : ℝ) ∈ A := by norm_num [A]
  obtain ⟨r, hr⟩ := p024_l32 A ⟨_, h1⟩ ⟨2, fun x hx => by
    change x ^ 2 < 2 at hx; nlinarith⟩
  have hle := hr.1 h1
  have hp : 0 < r := zero_lt_one.trans_le hle
  have he : r ^ 2 = 2 := by
    rcases lt_trichotomy (r ^ 2) 2 with h | h | h
    · obtain ⟨d, hd, _, _, hd'⟩ := p030_l13 hp h
      have : r + d ≤ r := hr.1 hd'
      linarith
    · exact h
    · obtain ⟨hd, _, _, _, hu⟩ := p030_l28 hp h
      linarith [hr.2 hu]
  have hu (s : ℝ) (h : 0 < s ∧ s ^ 2 = 2) : s = r := by nlinarith [h.1, h.2]
  have e := hu (Real.sqrt 2) ⟨by positivity, Real.sq_sqrt (by norm_num)⟩
  exact ⟨⟨r, ⟨hp, he⟩, hu⟩, e.symm ▸ hr, e.symm ▸ hle⟩
abbrev SquareRootTwoFromSupremum := example_1_2_3

theorem p030_l55 :
    {x : ℝ | Irrational x} = (range (Rat.cast : ℚ → ℝ))ᶜ ∧
    Irrational (Real.sqrt 2) ∧ {x : ℝ | Irrational x}.Nonempty :=
  ⟨rfl, irrational_sqrt_two, ⟨_, irrational_sqrt_two⟩⟩
abbrev IrrationalsComplement := p030_l55

theorem p030_l59 {x : ℝ} (hx : 0 < x) {n : ℕ} (hn : 0 < n) :
    ∃! r : ℝ, 0 < r ∧ r ^ n = x := by
  refine ⟨x ^ (n : ℝ)⁻¹, ⟨Real.rpow_pos_of_pos hx _, Real.rpow_inv_natCast_pow hx.le hn.ne'⟩, ?_⟩
  rintro r ⟨hr, he⟩
  rw [← he, ← Real.rpow_natCast, Real.rpow_rpow_inv hr.le (by positivity)]
abbrev UniquePositiveRoot := @p030_l59

theorem theorem_1_2_4_i {x : ℝ} (hx : 0 < x) (y : ℝ) :
    ∃ n : ℕ, 0 < n ∧ y < n * x := by
  obtain ⟨n, h⟩ := exists_nat_gt (max (y / x) 0)
  obtain ⟨h₁, h₂⟩ := max_lt_iff.mp h
  exact ⟨n, Nat.cast_pos.mp h₂, (div_lt_iff₀ hx).mp h₁⟩
abbrev PositiveMultipleAbove := @theorem_1_2_4_i

theorem theorem_1_2_4_ii {x y : ℝ} (h : x < y) : ∃ q : ℚ, x < q ∧ (q : ℝ) < y :=
  exists_rat_btwn h
abbrev RationalBetweenReals := @theorem_1_2_4_ii

theorem p031_l05 {x y : ℝ} (h : x < y) :
    {q : ℚ | x < q ∧ (q : ℝ) < y}.Infinite := by
  let A := {q : ℚ | x < q ∧ (q : ℝ) < y}
  intro hf
  obtain ⟨q, hq⟩ := exists_rat_btwn h
  obtain ⟨_, _, b, hb', hb''⟩ := exercise_1_1_2 A hf ⟨q, hq⟩
  have hb : IsGreatest A b := ⟨hb', hb''.1⟩
  obtain ⟨r, hr, hr'⟩ := exists_rat_btwn hb.1.2
  have hu : r ≤ b := hb.2 ⟨hb.1.1.trans hr, hr'⟩
  exact hr.not_ge (by exact_mod_cast hu)
abbrev InfinitelyManyRationalsBetween := @p031_l05

theorem p031_l07 (K : Type*) [Field K] [LinearOrder K] [IsStrictOrderedRing K] :
    (∀ x y : K, 0 < x → ∃ n : ℕ, 0 < n ∧ y < n * x) ↔
    (∀ x y : K, x < y → ∃ q : ℚ, x < q ∧ (q : K) < y) := by
  constructor
  · intro h
    haveI : Archimedean K := archimedean_iff_nat_lt.mpr fun t => by
      obtain ⟨n, _, hn⟩ := h 1 t one_pos
      exact ⟨n, by simpa using hn⟩
    exact fun _ _ hxy => exists_rat_btwn hxy
  · intro h x y hx
    haveI : Archimedean K := archimedean_iff_rat_lt.mpr fun t => by
      obtain ⟨q, hq, _⟩ := h t (t + 1) (by linarith)
      exact ⟨q, hq⟩
    obtain ⟨n, hn⟩ := exists_nat_gt (max (y / x) 0)
    exact ⟨n, Nat.cast_pos.mp (max_lt_iff.mp hn).2, (div_lt_iff₀ hx).mp (max_lt_iff.mp hn).1⟩
abbrev ArchimedeanIffRationalDensity := p031_l07

theorem p031_l18 : ¬ BddAbove (range fun n : ℕ => (n : ℝ) + 1) := by
  rintro ⟨b, hb⟩
  obtain ⟨n, hn⟩ := exists_nat_gt b
  have : (n : ℝ) + 1 ≤ b := hb ⟨n, rfl⟩
  linarith
abbrev UnboundedPositiveNaturals := p031_l18

theorem p031_l34 {x y : ℝ} (h : x < y) :
    ∃ (n : ℕ) (m : ℤ), 0 < n ∧ 1 / (n : ℝ) < y - x ∧
      IsLeast {k : ℤ | x < (k : ℝ) / n} m ∧
      ((m : ℝ) - 1) / n ≤ x ∧ (m : ℝ) / n < y := by
  obtain ⟨n, hn, he⟩ := theorem_1_2_4_i (sub_pos.mpr h) 1
  have hp : (0 : ℝ) < n := by exact_mod_cast hn
  let m := ⌊x * n⌋ + 1
  have hu : x * n < (m : ℝ) := by simpa [m] using Int.lt_floor_add_one (x * n)
  have hl : (m : ℝ) - 1 ≤ x * n := by simpa [m] using Int.floor_le (x * n)
  refine ⟨n, m, hn, (div_lt_iff₀ hp).mpr (by nlinarith), ⟨(lt_div_iff₀ hp).mpr hu, ?_⟩,
    (div_le_iff₀ hp).mpr hl, (div_lt_iff₀ hp).mpr (by nlinarith)⟩
  intro k hk
  have ht : (m : ℝ) - 1 < k := hl.trans_lt ((lt_div_iff₀ hp).mp hk)
  have : m - 1 < k := by exact_mod_cast ht
  omega
abbrev LeastGridNumerator := @p031_l34

def reciprocals := range fun n : ℕ => 1 / ((n : ℝ) + 1)

theorem corollary_1_2_5 : reciprocals.Nonempty ∧ (∀ x ∈ reciprocals, 0 < x) ∧
    IsGLB reciprocals 0 := by
  have hp : ∀ x ∈ reciprocals, 0 < x := by rintro _ ⟨n, rfl⟩; positivity
  refine ⟨range_nonempty _, hp, fun x hx => (hp x hx).le, ?_⟩
  intro b hb
  by_contra! h
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt h
  exact hn.not_ge (hb ⟨n, rfl⟩)
abbrev InfimumOfReciprocals := corollary_1_2_5

end Lebl.BasicAnalysis1.Chapter01
