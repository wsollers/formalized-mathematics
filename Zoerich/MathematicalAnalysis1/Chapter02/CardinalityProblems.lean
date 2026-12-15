import Zoerich.MathematicalAnalysis1.Chapter01.ComparisonExercises
import Zoerich.MathematicalAnalysis1.Chapter02.Countability
import Zoerich.MathematicalAnalysis1.Chapter02.Positional
import Mathlib.Order.Interval.Set.IsoIoo
import Mathlib.Combinatorics.Enumerative.InclusionExclusion
import Mathlib.Data.Fintype.Powerset

namespace Zoerich.MathematicalAnalysis1.Chapter02
noncomputable section
open Set Cardinal Function
open scoped Cardinal

-- 98:12-13 exercise RealOpenUnit | The map x ↦ x/(1+|x|) is an order isomorphism onto the symmetric open interval.
theorem exercise_2_4_1 : #ℝ = #(Ioo (-1 : ℝ) 1) := mk_congr (orderIsoIooNegOneOne ℝ).toEquiv

variable {a b c d : ℝ}

def openUnitMap (h : a < b) : Ioo a b ≃ Ioo (0 : ℝ) 1 where
  toFun x := ⟨((x : ℝ)-a)/(b-a),div_pos (sub_pos.mpr x.2.1) (sub_pos.mpr h),
    (div_lt_one (sub_pos.mpr h)).mpr (by linarith [x.2.2])⟩
  invFun t := ⟨a+t.val*(b-a),by
    constructor <;> nlinarith [t.2.1,t.2.2]⟩
  left_inv x := Subtype.ext (by dsimp; field_simp [sub_ne_zero.mpr h.ne'] <;> ring)
  right_inv t := Subtype.ext (by dsimp; field_simp [sub_ne_zero.mpr h.ne'] <;> ring)

def closedUnitMap (h : a < b) : Icc a b ≃ Icc (0 : ℝ) 1 where
  toFun x := ⟨((x : ℝ)-a)/(b-a),div_nonneg (sub_nonneg.mpr x.2.1) (sub_pos.mpr h).le,
    (div_le_one (sub_pos.mpr h)).mpr (by linarith [x.2.2])⟩
  invFun t := ⟨a+t.val*(b-a),by
    constructor <;> nlinarith [t.2.1,t.2.2]⟩
  left_inv x := Subtype.ext (by dsimp; field_simp [sub_ne_zero.mpr h.ne'] <;> ring)
  right_inv t := Subtype.ext (by dsimp; field_simp [sub_ne_zero.mpr h.ne'] <;> ring)

-- 98:14-15 exercise OpenAffineBijection | Affine normalization followed by rescaling.
def exercise_2_4_2_a_corrected (h : a < b) (k : c < d) : Ioo a b ≃ Ioo c d :=
  (openUnitMap h).trans (openUnitMap k).symm

-- 98:16-16 exercise ClosedAffineBijection | The same affine formula includes both endpoints.
def exercise_2_4_2_b_corrected (h : a < b) (k : c < d) : Icc a b ≃ Icc c d :=
  (closedUnitMap h).trans (closedUnitMap k).symm

def moveEndpoints : Icc (0 : ℝ) 1 ≃ Ioo (0 : ℝ) 1 :=
  let p := Chapter01.exercise_1_4_1_a_direct
  Equiv.ofBijective p.choose p.choose_spec.1

-- 98:17-17 exercise IntervalEndpointDisplacement | Between the two scalings insert the explicit Chapter 1 displacement, not a cardinality choice.
def exercise_2_4_2_c_corrected (h : a < b) (k : c < d) : Icc a b ≃ Ioo c d :=
  ((closedUnitMap h).trans moveEndpoints).trans (openUnitMap k).symm

-- 98:18-18 exercise ClosedUnitRealBijection | Displace the endpoints and undo the symmetric compression.
def exercise_2_4_2_d : Icc (0 : ℝ) 1 ≃ ℝ :=
  (exercise_2_4_2_c_corrected zero_lt_one (show (-1 : ℝ) < 1 by norm_num)).trans
    (orderIsoIooNegOneOne ℝ).toEquiv.symm

-- 98:14-17 counterexample DegenerateIntervals | Equal endpoints give an empty open interval and a singleton closed interval, not intervals of continuum size.
theorem p098_l14_obstruction :
    ¬ Nonempty (Ioo (0 : ℝ) 0 ≃ Ioo (0 : ℝ) 1) ∧
    ¬ Nonempty (Icc (0 : ℝ) 0 ≃ Icc (0 : ℝ) 1) ∧
    ¬ Nonempty (Icc (0 : ℝ) 0 ≃ Ioo (0 : ℝ) 1) := by
  have h : (1 : Cardinal.{0}) < 𝔠 := one_lt_aleph0.trans aleph0_lt_continuum
  rw [← Cardinal.eq,← Cardinal.eq,← Cardinal.eq,mk_Ioo_real zero_lt_one,
    mk_Icc_real zero_lt_one,Ioo_self,Icc_self]
  simp [h.ne,(zero_lt_one.trans h).ne]

-- 98:19-20 exercise CountablePart | Choose a denumerable subset of any infinite set.
theorem exercise_2_4_3_a {X : Type*} {S : Set X} (h : S.Infinite) :
    ∃ T ⊆ S, definition_2_4_1 T := by
  obtain ⟨T,t,q⟩ := h.exists_subset_countable_infinite
  exact ⟨T,t,(p095_l22 _).2.mpr q⟩

-- 98:21-22 exercise EvenIntegers | Doubling realizes the set of all even integers as an injective image.
theorem exercise_2_4_3_b : #{x : ℤ | Even x} = #ℕ := by
  have e : {x : ℤ | Even x} = range fun n : ℤ => n+n :=
    Set.ext fun _ => ⟨fun ⟨n,h⟩ => ⟨n,h.symm⟩,fun ⟨n,h⟩ => ⟨n,h.symm⟩⟩
  rw [e,mk_range_eq _ (by intro x y h; dsimp at h; omega),corollary_2_4_1_1]

-- 98:23-24 exercise AbsorbingUnion | Overlap is harmless; the extra summand is bounded by aleph-null.
theorem exercise_2_4_3_c {X : Type*} {A B : Set X} (h : A.Infinite) (k : B.Countable) :
    #(A ∪ B : Set X) = #A := by
  have p := Cardinal.infinite_iff.mp (infinite_coe_iff.mpr h)
  exact (mk_union_le A B).trans_eq (Cardinal.add_eq_left p (k.le_aleph0.trans p))
    |>.antisymm (mk_le_mk_of_subset subset_union_left)

-- 98:25-25 exercise IrrationalContinuum | Removing the rational image leaves continuum many reals.
theorem exercise_2_4_3_d : #{x : ℝ | Irrational x} = 𝔠 :=
  (mk_compl_of_infinite (range (Rat.cast : ℚ → ℝ))
    ((countable_range _).le_aleph0.trans_lt (aleph0_lt_continuum.trans_eq mk_real.symm))).trans mk_real

-- 98:26-26 exercise TranscendentalContinuum | Removing all algebraic numbers leaves continuum many reals.
theorem exercise_2_4_3_e : #{x : ℝ | Transcendental ℚ x} = 𝔠 :=
  (mk_compl_of_infinite {x : ℝ | IsAlgebraic ℚ x}
    (corollary_2_4_1_4.trans_lt (aleph0_lt_continuum.trans_eq mk_real.symm))).trans mk_real

-- 72:70-74 claim IrrationalNumbersDominate | Irrationals strictly outnumber rationals.
theorem p072_l70 : #ℚ < #{x : ℝ | Irrational x} := by
  rw [exercise_2_4_3_d,corollary_2_4_1_3,mk_nat]; exact aleph0_lt_continuum

-- 73:10-14 claim TranscendentalNumbersDominate | Algebraic reals are strictly fewer than transcendental reals.
theorem p073_l10 : #{x : ℝ | IsAlgebraic ℚ x} < #{x : ℝ | Transcendental ℚ x} := by
  rw [exercise_2_4_3_e,corollary_2_4_1_4]; exact aleph0_lt_continuum

def increasingCode (s : ℕ → Bool) : {u : ℕ → ℕ // StrictMono u ∧ 0 < u 0} :=
  ⟨fun n => 2*n+1+(s n).toNat,by
    refine ⟨strictMono_nat_of_lt_succ (fun n => ?_),by simp⟩
    dsimp
    cases s n <;> cases s (n+1) <;> simp <;> omega⟩

-- 98:27-29 exercise IncreasingSequenceCardinality | Encode a bit at each positive adjacent pair; all natural sequences give the reverse bound. Fractions use regular base-q words.
theorem exercise_2_4_4_a (q : ℕ) (h : 1 < q) :
    #{u : ℕ → ℕ // StrictMono u ∧ 0 < u 0} =
      #(Real.ofDigits '' {d : ℕ → Fin q | regularCode d}) := by
  letI : NeZero q := ⟨by omega⟩
  rw [(p085_l62 h).image_eq,mk_Ico_real zero_lt_one]
  apply le_antisymm
  · exact (mk_subtype_le _).trans_eq (by rw [← power_def,mk_nat,aleph0_power_aleph0])
  · have i : Injective increasingCode := by
      intro s t e
      funext n
      have k := congrFun (congrArg Subtype.val e) n
      dsimp [increasingCode] at k
      cases a : s n <;> cases b : t n <;> simp_all
    exact (show 𝔠 = #(ℕ → Bool) by rw [← power_def,mk_nat,mk_bool,two_power_aleph0]).trans_le
      (mk_le_of_injective i)

-- 98:30-30 exercise PowerOfDenumerable | The powerset of each denumerable set has continuum cardinality.
theorem exercise_2_4_4_b (X : Type*) (h : definition_2_4_1 X) : #(Set X) = 𝔠 := by
  rw [mk_set,denumerable_iff.mp h,two_power_aleph0]

-- 98:31-33 exercise CharacteristicFunctions | Set membership as a two-valued function, with inverse the true fiber.
def exercise_2_4_5_a (X : Type*) : Set X ≃ (X → Bool) := by
  classical
  exact ⟨fun S x => decide (x ∈ S),fun f => {x | f x = true},
    fun S => by ext; simp,fun f => by funext x; simp⟩

-- 98:34-34 exercise FinitePowerCardinality | Every member contributes two independent choices.
theorem exercise_2_4_5_b (X : Type*) [Fintype X] :
    Fintype.card (Set X) = 2^Fintype.card X := Fintype.card_set

-- 98:35-36 exercise PowerCardinality | General cardinal exponentiation, including the natural powerset.
theorem exercise_2_4_5_c (X : Type*) :
    #(Set X) = 2 ^ #X ∧ #(Set ℕ) = 2 ^ #ℕ ∧ 2 ^ #ℕ = #ℝ :=
  ⟨mk_set,mk_set,by rw [mk_nat,two_power_aleph0,mk_real]⟩

-- 98:37-42 exercise CantorPowerBound | Apply the Chapter 1 diagonal result and specialize to finite cardinalities.
theorem exercise_2_4_5_d (X : Type*) (n : ℕ) : #X < 2 ^ #X ∧ n < 2^n :=
  ⟨(Chapter01.theorem_1_4 X).trans_eq mk_set,Nat.lt_two_pow_self (n := n)⟩

-- 99:4-25 exercise InclusionExclusion | Use the same index set throughout; nonempty subsets list increasing tuples once. Shifting the sign exponent by two is immaterial.
theorem exercise_2_4_6 {X ι : Type*} [DecidableEq X] (s : Finset ι) (S : ι → Finset X) :
    ((s.biUnion S).card : ℤ) = ∑ t : s.powerset.filter (·.Nonempty),
      (-1 : ℤ) ^ (t.val.card+1) * (t.val.inf' (Finset.mem_filter.mp t.2).2 S).card :=
  Finset.inclusion_exclusion_card_biUnion _ _

abbrev RealOpenUnit := @exercise_2_4_1
abbrev OpenAffineBijection := @exercise_2_4_2_a_corrected
abbrev ClosedAffineBijection := @exercise_2_4_2_b_corrected
abbrev IntervalEndpointDisplacement := @exercise_2_4_2_c_corrected
abbrev ClosedUnitRealBijection := @exercise_2_4_2_d
abbrev DegenerateIntervals := @p098_l14_obstruction
abbrev CountablePart := @exercise_2_4_3_a
abbrev EvenIntegers := @exercise_2_4_3_b
abbrev AbsorbingUnion := @exercise_2_4_3_c
abbrev IrrationalContinuum := @exercise_2_4_3_d
abbrev TranscendentalContinuum := @exercise_2_4_3_e
abbrev IrrationalNumbersDominate := @p072_l70
abbrev TranscendentalNumbersDominate := @p073_l10
abbrev IncreasingSequenceCardinality := @exercise_2_4_4_a
abbrev PowerOfDenumerable := @exercise_2_4_4_b
abbrev CharacteristicFunctions := @exercise_2_4_5_a
abbrev FinitePowerCardinality := @exercise_2_4_5_b
abbrev PowerCardinality := @exercise_2_4_5_c
abbrev CantorPowerBound := @exercise_2_4_5_d
abbrev InclusionExclusion := @exercise_2_4_6

end
end Zoerich.MathematicalAnalysis1.Chapter02
