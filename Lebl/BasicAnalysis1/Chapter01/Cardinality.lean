import Lebl.BasicAnalysis1.Chapter00.PowerSets
import Lebl.BasicAnalysis1.Chapter01.Bounds
import Mathlib.Algebra.AlgebraicCard
import Mathlib.Analysis.Real.Cardinality
import Mathlib.SetTheory.Cardinal.Rat
import Mathlib.Topology.Algebra.Order.Archimedean
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Topology.DenseEmbedding

noncomputable section
namespace Lebl.BasicAnalysis1.Chapter01
open Set Cardinal Function
open scoped Classical

abbrev Gap := {p : ℝ × ℝ // p.1 < p.2}
def inside (p : Gap) := Ioo p.val.1 p.val.2
def meetsGaps (x : ℕ → ℝ) := ∀ p : Gap, ∃ n, x n ∈ inside p

variable {x : ℕ → ℝ}

def firstHit (h : meetsGaps x) (p : Gap) := Nat.find (h p)
def narrow (h : meetsGaps x) (p : Gap) : Gap :=
  ⟨(x (firstHit h p), (x (firstHit h p) + p.val.2)/2),
    (p029_l29 (show x (firstHit h p) < p.val.2 from (Nat.find_spec (h p)).2)).1.1⟩

def gaps (h : meetsGaps x) : ℕ → Gap
  | 0 => ⟨(x 0, x 0 + 1), lt_add_one _⟩
  | n+1 => narrow h (gaps h n)

def leftEnd (h : meetsGaps x) (n : ℕ) := (gaps h n).val.1
def rightEnd (h : meetsGaps x) (n : ℕ) := (gaps h n).val.2

theorem p042_l19 (h : meetsGaps x) :
    leftEnd h 0 = x 0 ∧ rightEnd h 0 = x 0 + 1 ∧
    StrictMono (leftEnd h) ∧ StrictAnti (rightEnd h) ∧
    ∀ n, leftEnd h n < rightEnd h n := by
  refine ⟨rfl, rfl, strictMono_nat_of_lt_succ ?_, strictAnti_nat_of_succ_lt ?_,
    fun n => (gaps h n).property⟩
  · intro n
    exact (Nat.find_spec (h (gaps h n))).1
  · intro n
    exact (p029_l29 (show x (firstHit h (gaps h n)) < (gaps h n).val.2 from
      (Nat.find_spec (h (gaps h n))).2)).1.2
abbrev CantorNestedEndpoints := @p042_l19

theorem p042_l24 (h : meetsGaps x) (n : ℕ) :
    (∀ i ≤ n, x i ∉ inside (gaps h n)) ∧ n < firstHit h (gaps h n) := by
  induction n with
  | zero =>
    have avoid (i : ℕ) (hi : i ≤ 0) : x i ∉ inside (gaps h 0) := by
      obtain rfl : i = 0 := by omega
      exact fun hx => (lt_irrefl (x 0)) hx.1
    exact ⟨avoid, lt_of_not_ge fun he => avoid _ he (Nat.find_spec (h _))⟩
  | succ n ih =>
    have avoid (i : ℕ) (hi : i ≤ n+1) : x i ∉ inside (gaps h (n+1)) := by
      intro hx
      obtain ⟨_, _, ha, hb, _⟩ := p042_l19 h
      have hx' : x i ∈ inside (gaps h n) :=
        ⟨(ha (Nat.lt_succ_self n)).trans hx.1, hx.2.trans (hb (Nat.lt_succ_self n))⟩
      have e : i = firstHit h (gaps h n) :=
        le_antisymm (hi.trans ih.2) (Nat.find_min' (h _) hx')
      have he : x i = leftEnd h (n+1) := congrArg x e
      exact (show leftEnd h (n+1) < x i from hx.1).ne he.symm
    exact ⟨avoid, lt_of_not_ge fun he => avoid _ he (Nat.find_spec (h _))⟩
abbrev LeastHitExcludesInitialSegment := @p042_l24

theorem p042_l31 (h : meetsGaps x) (n m : ℕ) : leftEnd h n < rightEnd h m := by
  obtain ⟨_, _, ha, hb, hlt⟩ := p042_l19 h
  rcases le_total n m with he | he
  · exact (ha.monotone he).trans_lt (hlt m)
  · exact (hlt n).trans_le (hb.antitone he)
abbrev AllLeftEndpointsBelowAllRight := @p042_l31

theorem p042_l35 (h : meetsGaps x) :
    iSup (leftEnd h) ≤ iInf (rightEnd h) ∧
    (∀ n, iSup (leftEnd h) ∈ inside (gaps h n)) ∧ iSup (leftEnd h) ∉ range x := by
  obtain ⟨_, _, ha, hb, _⟩ := p042_l19 h
  have sep : ∀ a ∈ range (leftEnd h), ∀ b ∈ range (rightEnd h), a ≤ b := by
    rintro _ ⟨n, rfl⟩ _ ⟨m, rfl⟩
    exact (p042_l31 h n m).le
  obtain ⟨hu, hl, he⟩ := proposition_1_2_7 (range_nonempty _) (range_nonempty _) sep
  have hall (n : ℕ) : iSup (leftEnd h) ∈ inside (gaps h n) :=
    ⟨(ha (Nat.lt_succ_self n)).trans_le (le_ciSup hu _),
      (he.trans (ciInf_le hl (n+1))).trans_lt (hb (Nat.lt_succ_self n))⟩
  exact ⟨he, hall, fun ⟨n, hn⟩ => (p042_l24 h n).1 n le_rfl (hn.symm ▸ hall n)⟩
abbrev SupremumEscapesEnumeration := @p042_l35

theorem theorem_1_4_2 : Uncountable ℝ := by
  rw [← not_countable_univ_iff]
  intro hc
  letI : Countable ℝ := countable_univ_iff.mp hc
  obtain ⟨x, hx⟩ := exists_surjective_nat ℝ
  have hd : meetsGaps x := by
    intro p
    obtain ⟨z, hz⟩ := nonempty_Ioo.mpr p.property
    obtain ⟨n, rfl⟩ := hx z
    exact ⟨n, hz⟩
  exact (p042_l35 hd).2.2 (hx _)
abbrev CantorUncountability := theorem_1_4_2

theorem p042_l10 {X : Set ℝ} (h : X.Countable) : ∃ y, y ∉ X := by
  by_contra! he
  exact (not_countable_univ_iff.mpr theorem_1_4_2) ((eq_univ_of_forall he) ▸ h)
abbrev EveryCountableListMissesAReal := @p042_l10

theorem p042_l04 : Countable ℚ ∧ #ℚ < #{x : ℝ // Irrational x} := by
  refine ⟨inferInstance, ?_⟩
  rw [Cardinal.mkRat, aleph0_lt_mk_iff, ← not_countable_iff]
  change ¬ {x : ℝ | Irrational x}.Countable
  intro hc
  obtain ⟨x, hx⟩ := p042_l10 (hc.union (countable_range (Rat.cast : ℚ → ℝ)))
  by_cases h : x ∈ range (Rat.cast : ℚ → ℝ)
  · exact hx (.inr h)
  · exact hx (.inl h)
abbrev MoreIrrationalsThanRationals := p042_l04

theorem p042_l07 : #ℝ = #(Set ℕ) := by rw [mk_real, mk_set, mk_nat, two_power_aleph0]
abbrev ContinuumAsPowerset := p042_l07

theorem p043_l53 (x : ℝ) :
    IsAlgebraic ℤ x ↔ ∃ p : Polynomial ℤ, p ≠ 0 ∧ Polynomial.aeval x p = 0 := Iff.rfl
abbrev IntegerPolynomialCriterion := p043_l53

theorem p043_l58 (p : Polynomial ℤ) (_hp : p ≠ 0) :
    (p.rootSet ℝ).ncard ≤ p.natDegree := p.ncard_rootSet_le ℝ
abbrev DistinctRealRootBound := p043_l58

theorem exercise_1_4_9_a :
    {x : ℝ | IsAlgebraic ℤ x}.Countable ∧ {x : ℝ | IsAlgebraic ℤ x}.Infinite :=
  ⟨Algebraic.countable ℤ ℝ, Algebraic.infinite_of_charZero ℤ ℝ⟩
abbrev CountableRealAlgebraics := exercise_1_4_9_a

theorem exercise_1_4_9_b : ∃ x : ℝ, Transcendental ℤ x :=
  p042_l10 exercise_1_4_9_a.1
abbrev TranscendentalRealExists := exercise_1_4_9_b

theorem exercise_1_4_10 : #ℝ < #(ℝ → ℝ) := by
  let f : Set ℝ → ℝ → ℝ := fun A x => if x ∈ A then 1 else 0
  apply (Chapter00.theorem_0_3_34 ℝ).1.trans_le
  apply mk_le_of_injective (f := f)
  intro A B he
  ext x
  have := congrFun he x
  by_cases ha : x ∈ A <;> by_cases hb : x ∈ B <;> simp_all [f]
abbrev AllRealFunctionsOutnumberReals := exercise_1_4_10

theorem p043_l62 : #ℝ = #(C(ℝ, ℝ)) := by
  apply le_antisymm
  · exact mk_le_of_injective (f := fun x : ℝ => ContinuousMap.const ℝ x)
      (fun _ _ h => congrArg (fun g : C(ℝ, ℝ) => g 0) h)
  · let eval : C(ℝ, ℝ) → ℚ → ℝ := fun f q => f q
    have he : Injective eval := by
      intro f g h
      exact DFunLike.coe_injective (Rat.denseRange_cast.equalizer f.continuous g.continuous h)
    refine (mk_le_of_injective he).trans_eq ?_
    rw [← power_def, mk_real, Cardinal.mkRat, continuum_power_aleph0]
abbrev ContinuousMapsHaveContinuumSize := p043_l62

end Lebl.BasicAnalysis1.Chapter01
