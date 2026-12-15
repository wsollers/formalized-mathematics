import Tao.Analysis1.Chapter05.Bounds
import Mathlib.Data.Nat.Find
import Mathlib.Data.EReal.Basic

/-! §5.5. Locate the first upper grid point by natural well-ordering.
No supremum operator enters the existence proof. -/

noncomputable section
namespace Tao.Analysis1.Chapter05

-- 133:29-31 Membership in the set of upper bounds is the universal comparison on the set.
abbrev definition_5_5_1 (E : Set ℝ) (M : ℝ) := M ∈ upperBounds E

abbrev Upper := definition_5_5_1

-- 133:32-38 Every bound of the unit interval is at least one and conversely.
theorem example_5_5_2 (M : ℝ) : Upper (Set.Icc 0 1) M ↔ 1 ≤ M :=
  ⟨fun h => h (show (1:ℝ) ∈ Set.Icc 0 1 from ⟨zero_le_one, le_rfl⟩),
    fun h _ hx => hx.2.trans h⟩

abbrev UnitIntervalBounds := example_5_5_2

-- 133:33-38 One and two are bounds; half beats zero but fails to bound the interval.
theorem example_5_5_2_half :
    Upper (Set.Icc 0 1) 1 ∧ Upper (Set.Icc 0 1) 2 ∧
    (∃ x ∈ Set.Icc (0:ℝ) 1, x < 0.5) ∧ ¬ Upper (Set.Icc 0 1) 0.5 := by
  simp only [UnitIntervalBounds]
  exact ⟨le_rfl,by norm_num,⟨0,⟨le_rfl,zero_le_one⟩,by norm_num⟩,by norm_num⟩

abbrev HalfInsufficient := example_5_5_2_half

-- 134:4-5 The positive ray has no real upper bound.
theorem example_5_5_3 : ¬ BddAbove (Set.Ioi (0:ℝ)) := by
  rintro ⟨M,h⟩
  have u : |M|+1 ≤ M := h (show (0:ℝ) < |M|+1 by positivity)
  linarith [le_abs_self M]

abbrev PositiveRayUnbounded := example_5_5_3

-- 134:34-36 The extra symbol at the top bounds the embedded positive ray.
theorem p134_l34 (x : ℝ) (_hx : 0<x) : (x:EReal) ≤ ⊤ := le_top

abbrev ExtendedUpperBound := p134_l34

-- 134:6-8 Every real bounds the empty set.
theorem example_5_5_4 (M : ℝ) : Upper ∅ M := fun _ h => False.elim h

abbrev EmptyUpper := example_5_5_4

-- 134:9-12 Increasing an upper bound preserves it.
theorem p134_l09 (E : Set ℝ) (M K : ℝ) (h : Upper E M) (u : M ≤ K) : Upper E K :=
  fun _ hx => (h hx).trans u

abbrev RaiseUpper := p134_l09

-- 134:13-16 A least upper bound is an upper bound below every other upper bound.
abbrev definition_5_5_5 (E : Set ℝ) (M : ℝ) := IsLUB E M

abbrev LeastUpper := definition_5_5_5

-- 134:23-29 Antisymmetry implies uniqueness, without existence assumptions.
theorem proposition_5_5_8 (E : Set ℝ) (x y : ℝ) (hx : IsLUB E x) (hy : IsLUB E y) :
    x=y := le_antisymm (hx.2 hy.1) (hy.2 hx.1)

abbrev UniqueLeastUpper := proposition_5_5_8

-- 134:17-20 The only least upper bound of the closed unit interval is one.
theorem example_5_5_6 (M : ℝ) : IsLUB (Set.Icc 0 1) M ↔ M=1 := by
  have h : IsLUB (Set.Icc (0:ℝ) 1) 1 :=
    ⟨(UnitIntervalBounds 1).mpr le_rfl,fun _ H => (UnitIntervalBounds _).mp H⟩
  exact ⟨fun k => UniqueLeastUpper _ _ _ k h,fun k => k.symm ▸ h⟩

abbrev UnitIntervalLeast := example_5_5_6

-- 134:21-22 Empty upper bounds have no least real member.
theorem example_5_5_7 : ¬∃ x : ℝ, IsLUB ∅ x := by
  rintro ⟨x,h⟩
  linarith [h.2 (EmptyUpper (x-1))]

abbrev NoRealEmptySupremum := example_5_5_7

def grid (n m : ℤ) : ℝ := (m:ℝ)/n
def crossing (E : Set ℝ) (n m : ℤ) := Upper E (grid n m) ∧ ¬Upper E (grid n (m-1))

-- 135:10-17 At every positive resolution choose grid points above the given bound and below a member.
theorem p135_l10 (E : Set ℝ) (M x : ℝ) (h : Upper E M) (hx : x ∈ E)
    (n : ℤ) (hn : 1 ≤ n) :
    ∃ L K : ℤ, L < K ∧ M ≤ grid n K ∧ grid n L < x ∧ Upper E (grid n K) ∧
      ¬Upper E (grid n L) := by
  have p : (0:ℝ) < n := by exact_mod_cast (show 0<n by omega)
  obtain ⟨K,u⟩ := exists_int_ge (M * n)
  obtain ⟨L,v⟩ := exists_int_lt (x * n)
  have a : M ≤ grid n K := (le_div_iff₀ p).mpr u
  have b : grid n L < x := (div_lt_iff₀ p).mpr v
  have t : (L:ℝ) < K := v.trans_le ((mul_le_mul_of_nonneg_right (h hx) p.le).trans u)
  exact ⟨L,K,by exact_mod_cast t,a,b,RaiseUpper _ _ _ h a,fun k => b.not_ge (k hx)⟩

abbrev StraddleGrid := p135_l10

-- 138:14-19 Find the first successful natural offset above L without real completeness.
theorem exercise_5_5_2 (E : Set ℝ) (_hE : E.Nonempty) (n : ℤ) (_hn : 1 ≤ n)
    (L K : ℤ) (hlt : L<K) (hk : Upper E (grid n K)) (hl : ¬Upper E (grid n L)) :
    ∃ m : ℤ, L < m ∧ m ≤ K ∧ crossing E n m := by
  classical
  let P (i : ℕ) := Upper E (grid n (L+i))
  have z : ¬P 0 := by simpa [P] using hl
  have endp : P (K-L).toNat := by
    unfold P
    rwa [show L + ((K-L).toNat : ℤ) = K by omega]
  have existsP : ∃ i, P i := ⟨_,endp⟩
  let r := Nat.find existsP
  have b : r ≤ (K-L).toNat := Nat.find_min' existsP endp
  have ok : P r := Nat.find_spec existsP
  have nz : r ≠ 0 := fun e => z (e ▸ ok)
  have bad : ¬P (r-1) := Nat.find_min existsP (show r-1 < r by omega)
  refine ⟨L+r,by omega,by omega,ok,?_⟩
  rwa [show L+(r:ℤ)-1 = L+((r-1 : ℕ):ℤ) by omega]

abbrev FirstGridCrossing := exercise_5_5_2

-- 138:20-24 Two integer crossings at the same resolution cannot differ.
theorem exercise_5_5_3 (E : Set ℝ) (_hE : E.Nonempty) (n : ℤ) (hn : 1 ≤ n)
    (m m' : ℤ) (h : crossing E n m) (k : crossing E n m') : m=m' := by
  have p : (0:ℝ) ≤ n := by exact_mod_cast (show 0≤n by omega)
  have side (i j : ℤ) (u : crossing E n i) (v : crossing E n j) : j ≤ i := by
    by_contra! t
    exact v.2 (RaiseUpper _ _ _ u.1 (div_le_div_of_nonneg_right
      (by exact_mod_cast (show i ≤ j-1 by omega)) p))
  exact le_antisymm (side _ _ k h) (side _ _ h k)

abbrev UniqueGridCrossing := exercise_5_5_3

-- 135:18-24 There is a unique sequence of crossing numerators, offset i representing denominator i+1.
theorem p135_l18 (E : Set ℝ) (ne : E.Nonempty) (bd : BddAbove E) :
    ∃! m : ℕ → ℤ, ∀ i : ℕ, crossing E (i+1) (m i) := by
  obtain ⟨x,hx⟩ := ne
  obtain ⟨M,hM⟩ := bd
  have ex (i : ℕ) : ∃ m, crossing E (i+1) m := by
    obtain ⟨L,K,h,_,_,a,b⟩ := StraddleGrid E M x hM hx (i+1) (by omega)
    obtain ⟨m,_,_,t⟩ := FirstGridCrossing E ⟨x,hx⟩ _ (by omega) L K h a b
    exact ⟨m,t⟩
  choose m H using ex
  exact ⟨m,H,fun f hf => funext fun i =>
    UniqueGridCrossing E ⟨x,hx⟩ (i+1) (by omega) _ _ (hf i) (H i)⟩

abbrev NumeratorSequence := p135_l18

def gridStream (m : ℕ → ℤ) (i : ℕ) : ℚ := (m i : ℚ)/((i:ℚ)+1)

theorem gridValues (m : ℕ → ℤ) (i : ℕ) :
    (gridStream m i : ℝ) = grid (i+1) (m i) ∧
    ((gridStream m i - harmonic i : ℚ):ℝ) = grid (i+1) (m i-1) := by
  unfold gridStream harmonic grid
  push_cast
  exact ⟨rfl,(sub_div _ _ _).symm⟩

-- 135:25-36 The preceding point at any resolution lies strictly below every upper bound.
theorem p135_l25 (E : Set ℝ) (m : ℕ → ℤ) (h : ∀ i : ℕ, crossing E (i+1) (m i))
    (j : ℕ) (y : ℝ) (hy : Upper E y) : ((gridStream m j - harmonic j : ℚ):ℝ) < y := by
  rw [(gridValues m j).2]
  exact lt_of_not_ge (fun le => (h j).2 (RaiseUpper E _ _ hy le))

abbrev PreviousPointBelow := p135_l25

-- 135:25-42 Compare the two grid points in both directions with their respective step sizes.
theorem p135_l27 (E : Set ℝ) (m : ℕ → ℤ) (h : ∀ i : ℕ, crossing E (i+1) (m i))
    (i j : ℕ) : -harmonic j < gridStream m i - gridStream m j ∧
      gridStream m i - gridStream m j < harmonic i := by
  have s (r t : ℕ) : gridStream m r - harmonic r < gridStream m t := by
    have u := PreviousPointBelow E m h r _ (h t).1
    rw [← (gridValues m t).1] at u
    exact_mod_cast u
  constructor <;> linarith [s i j,s j i]

abbrev TwoGridErrors := p135_l27

-- 135:43-48 The grid ratios have tail diameter at most the reciprocal of the starting label.
theorem p135_l43 (E : Set ℝ) (m : ℕ → ℤ) (h : ∀ i : ℕ, crossing E (i+1) (m i))
    (N i j : ℕ) (hi : N ≤ i) (hj : N ≤ j) :
    |gridStream m i - gridStream m j| ≤ harmonic N := by
  obtain ⟨l,u⟩ := TwoGridErrors E m h i j
  exact abs_le.mpr ⟨(neg_le_neg (ReciprocalTailBound N j hj).2).trans l.le,
    u.le.trans (ReciprocalTailBound N i hi).2⟩

abbrev GridDiameter := p135_l43

-- 138:25-29 A reciprocal tail diameter implies the Cauchy criterion.
theorem exercise_5_5_4_cauchy (q : StreamQ)
    (h : ∀ M i j, M ≤ i → M ≤ j → |q i - q j| ≤ harmonic M) : RationalCauchy q := by
  intro e he
  obtain ⟨N,H⟩ := SmallMeshes e he
  exact ⟨he,N,fun i hi j hj => (h N i j hi hj).trans (H N le_rfl).1.le⟩

abbrev ReciprocalRateCauchy := exercise_5_5_4_cauchy

-- 138:29-32 Repair the prefix to pass the tail estimate at each M to the formal limit.
theorem exercise_5_5_4_error (q : StreamQ)
    (h : ∀ M i j, M ≤ i → M ≤ j → |q i - q j| ≤ harmonic M) (M : ℕ) :
    |(q M:ℝ) - FormalLimit (pack q (ReciprocalRateCauchy q h))| ≤ (harmonic M:ℝ) := by
  obtain ⟨a,H,k⟩ := RepairPrefix (pack q (ReciprocalRateCauchy q h)) M (q M)
  have p : 0 < (harmonic M:ℝ) := by exact_mod_cast (ReciprocalTailBound M M le_rfl).1
  have b (i) : |(a i:ℝ) - q M| ≤ (harmonic M:ℝ) := by
    rw [H]
    split
    · simpa using p.le
    · change |(q i:ℝ) - q M| ≤ (harmonic M:ℝ)
      exact_mod_cast h M i M (by omega) le_rfl
  rw [← k,abs_sub_comm,WeakErrorInterval _ _ _ p]
  exact ⟨ClassLowerBound a _ (fun i => ((WeakErrorInterval _ _ _ p).mp (b i)).1),
    ClassUpperBound a _ (fun i => ((WeakErrorInterval _ _ _ p).mp (b i)).2)⟩

abbrev ReciprocalRateError := exercise_5_5_4_error

-- 135:49-56 The upper stream defines the candidate supremum.
def p135_l49 (E : Set ℝ) (m : ℕ → ℤ) (h : ∀ i : ℕ, crossing E (i+1) (m i)) : Rep :=
  pack (gridStream m) (ReciprocalRateCauchy _ (GridDiameter E m h))

abbrev UpperStream := p135_l49

-- 136:4-8 Subtracting the reciprocal stream yields the preceding points without changing the class.
theorem p136_l04 (a : Rep) : FormalLimit (a-reciprocals) = FormalLimit a := by
  rw [← (SubtractClasses _ _).2,HarmonicClassZero,sub_zero]

abbrev AdjacentGridClass := p136_l04

-- 136:9-13 The upper points dominate each member, so their class does too.
theorem p136_l09 (E : Set ℝ) (m : ℕ → ℤ) (h : ∀ i : ℕ, crossing E (i+1) (m i)) :
    Upper E (FormalLimit (UpperStream E m h)) := by
  intro x hx
  apply ClassLowerBound
  intro i
  change x ≤ (gridStream m i:ℝ)
  rw [(gridValues m i).1]
  exact (h i).1 hx

abbrev GridClassBounds := p136_l09

-- 136:14-20 The preceding points put the common class below every upper bound.
theorem p136_l14 (E : Set ℝ) (m : ℕ → ℤ) (h : ∀ i : ℕ, crossing E (i+1) (m i)) :
    IsLUB E (FormalLimit (UpperStream E m h)) := by
  refine ⟨GridClassBounds E m h,fun y hy => ?_⟩
  rw [← AdjacentGridClass]
  exact ClassUpperBound _ _ (fun i => (PreviousPointBelow E m h i y hy).le)

abbrev GridClassLeast := p136_l14

-- 134:31-136:20 Every inhabited bounded-above set has exactly one real least upper bound.
theorem theorem_5_5_9 (E : Set ℝ) (ne : E.Nonempty) (bd : BddAbove E) : ∃! x, IsLUB E x := by
  obtain ⟨m,H,_⟩ := NumeratorSequence E ne bd
  have h := GridClassLeast E m H
  exact ⟨_,h,fun y hy => UniqueLeastUpper E _ _ hy h⟩

abbrev ConstructLeastUpper := theorem_5_5_9

-- 112:37-42 Only after existence, identify the constructed least upper bound with Mathlib's sSup.
theorem p112_l37 (E : Set ℝ) (ne : E.Nonempty) (bd : BddAbove E) :
    (ConstructLeastUpper E ne bd).exists.choose = sSup E :=
  UniqueLeastUpper _ _ _ (ConstructLeastUpper E ne bd).exists.choose_spec (isLUB_csSup ne bd)

abbrev ConstructedSupremumBridge := p112_l37

end Tao.Analysis1.Chapter05
