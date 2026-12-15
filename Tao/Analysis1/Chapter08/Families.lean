import Tao.Analysis1.Chapter08.Products
import Tao.Analysis1.Chapter07.Greedy
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-! §8.2. Introduce sums first through a sequence, then through finite subfamilies. -/
noncomputable section
namespace Tao.Analysis1.Chapter08
open Chapter06 Chapter07 Function Finset Filter
open scoped Topology
variable {X Y : Type*} {f g : X → ℝ}

-- 205:30-35 Require absolute convergence along some bijective enumeration starting at zero.
def definition_8_2_1 (f : X → ℝ) := ∃ e : ℕ ≃ X, Absolute (f ∘ e)
abbrev ListAbsolute := @definition_8_2_1

-- 205:36-45 The value is the ordered sum for the chosen enumeration.
def definition_8_2_1_value (e : ℕ ≃ X) (h : Absolute (f ∘ e)) :=
  SeriesValue (f ∘ e) (AbsoluteSeriesTriangle h).1
abbrev ListedTotal := @definition_8_2_1_value

-- 205:46-47 The change of enumeration is a permutation preserving the magnitude test and sum.
theorem p205_l46 (e d : ℕ ≃ X) (h : Absolute (f ∘ e)) :
    Absolute (f ∘ d) ∧ SumsTo (f ∘ d) (ListedTotal e h) := by
  obtain ⟨ha,L,he,hd⟩ := AbsoluteRearrangement h (d.trans e.symm)
  have eq : (f ∘ e) ∘ (d.trans e.symm) = f ∘ d := by ext; simp
  rw [eq] at ha hd
  have v : SumsTo (f ∘ e) (ListedTotal e h) := valueSums _
  rw [UniqueOrderedSum v he]
  exact ⟨ha,hd⟩
abbrev IndependentOfListing := @p205_l46

-- 205:30-47 For real terms, absolute ordered convergence amounts to unconditional summability.
theorem definition_8_2_1_bridge (a : Stream) : Absolute a ↔ Summable a := by
  rw [← summable_abs_iff]
  change (∃ L, SumsTo (fun n => |a n|) L) ↔ ∃ L, HasSum (fun n => |a n|) L
  exact exists_congr fun L => PositiveSumBridge (fun i => abs_nonneg (a i)) L
abbrev AbsoluteSummabilityBridge := definition_8_2_1_bridge

-- 205:30-47 On a denumerable set this condition is precisely summability.
theorem definition_8_2_1_iff (hx : Enumerable X) : ListAbsolute f ↔ Summable f := by
  constructor
  · rintro ⟨e,h⟩
    exact e.summable_iff.mp ((AbsoluteSummabilityBridge _).mp h)
  · obtain ⟨e⟩ := hx
    exact fun h => ⟨e,(AbsoluteSummabilityBridge _).mpr (e.summable_iff.mpr h)⟩
abbrev ListedSummability := @definition_8_2_1_iff

-- 205:36-47 The enumerated sum agrees with the unordered total.
theorem definition_8_2_1_tsum (e : ℕ ≃ X) (h : Absolute (f ∘ e)) :
    ListedTotal e h = ∑' x, f x :=
  (UniqueOrderedSum (valueSums (AbsoluteSeriesTriangle h).1)
    ((AbsoluteSummabilityBridge _).mp h).hasSum.tendsto_sum_nat).trans (e.tsum_eq f)
abbrev ListedTotalBridge := @definition_8_2_1_tsum

-- 208:19-28 Bounded finite magnitude sums express finiteness of their supremum.
def definition_8_2_4 (f : X → ℝ) :=
  BddAbove (Set.range (fun s : Finset X => ∑ x ∈ s, |f x|))
abbrev FamilyAbsolute := @definition_8_2_4

-- 208:19-28 This finite-subset condition agrees with summability on every domain.
theorem definition_8_2_4_iff : FamilyAbsolute f ↔ Summable f := by
  constructor
  · rintro ⟨M,h⟩
    exact (summable_of_sum_le (f := fun i => |f i|) (fun i => abs_nonneg _)
      (c := M) fun s => h ⟨s,rfl⟩).of_abs
  · intro h
    refine ⟨∑' x, |f x|,?_⟩
    rintro _ ⟨s,rfl⟩
    exact h.abs.sum_le_tsum s fun _ _ => abs_nonneg _
abbrev FamilySummability := @definition_8_2_4_iff

-- 211:21-22 The indices of any finite selection lie inside one initial segment.
theorem exercise_8_2_1_hint (e : ℕ ≃ X) (s : Finset X) :
    ∃ M, ∀ x ∈ s, e.symm x ≤ M := by
  obtain ⟨M,h⟩ := Chapter03.exercise_3_6_3_subset _ (s.finite_toSet.image e.symm)
  exact ⟨M,fun x hx => h _ ⟨x,hx,rfl⟩⟩
abbrev BoundSelectedIndices := @exercise_8_2_1_hint

-- 211:21-22 Include ordinary finite sums as well as infinite enumerations.
theorem exercise_8_2_1 [Countable X] (f : X → ℝ) :
    (Finite X ∨ ListAbsolute f) ↔ FamilyAbsolute f := by
  rw [FamilySummability]
  rcases finite_or_infinite X with h | h
  · exact ⟨fun _ => Summable.of_finite,fun _ => .inl h⟩
  · rw [or_iff_right (not_finite_iff_infinite.mpr h),ListedSummability
      ((CountableInfiniteBridge _).mpr ⟨inferInstance,h⟩)]
abbrev CountableMassCriterionProof := @exercise_8_2_1

-- 208:5-15 Characterize absolute convergence for at most countable domains.
theorem lemma_8_2_3 [Countable X] (f : X → ℝ) :
    (Finite X ∨ ListAbsolute f) ↔ FamilyAbsolute f := exercise_8_2_1 f
abbrev CountableMassCriterion := @lemma_8_2_3

def massBound (f : X → ℝ) := sSup (Set.range fun s : Finset X => ∑ x ∈ s, |f x|)
def largeTerms (f : X → ℝ) (n : ℕ) := {x | 1/(n:ℝ) < |f x|}

-- 211:23-29 Above 1/n only finitely many terms occur, at most n times the supremum.
theorem exercise_8_2_2_hint (h : FamilyAbsolute f) (n : ℕ) (hn : 0 < n) :
    (largeTerms f n).Finite ∧ ((largeTerms f n).ncard : ℝ) ≤ massBound f * n := by
  classical
  have np : (0:ℝ) < n := by exact_mod_cast hn
  have u := (FamilySummability.mp h).abs.tendsto_cofinite_zero.eventually_le_const
    (show (0:ℝ) < 1/n by positivity)
  have fin : (largeTerms f n).Finite := by
    have k : ({x | |f x| ≤ 1/(n:ℝ)}ᶜ : Set X).Finite := u
    apply k.subset
    intro x hx
    exact not_le.mpr (show 1/(n:ℝ) < |f x| from hx)
  refine ⟨fin,?_⟩
  rw [Set.ncard_eq_toFinset_card _ fin,← div_le_iff₀ np]
  calc
    _ = ∑ _x ∈ fin.toFinset, (1:ℝ)/n := by simp [div_eq_mul_inv]
    _ ≤ ∑ x ∈ fin.toFinset, |f x| := sum_le_sum fun x hx =>
      le_of_lt (show x ∈ largeTerms f n from fin.mem_toFinset.mp hx)
    _ ≤ massBound f := le_csSup h ⟨fin.toFinset,rfl⟩
abbrev LargeTermCardinality := @exercise_8_2_2_hint

-- 211:28-30 The positive thresholds exhaust exactly the nonzero terms.
theorem exercise_8_2_2_hint_union (f : X → ℝ) :
    support f = ⋃ n : ℕ, largeTerms f (n+1) := by
  ext x
  rw [Set.mem_iUnion]
  constructor
  · intro hx
    obtain ⟨n,hn⟩ := exists_nat_one_div_lt (abs_pos.mpr (show f x ≠ 0 from hx))
    exact ⟨n,by simpa [largeTerms] using hn⟩
  · rintro ⟨n,hn⟩
    exact abs_pos.mp (lt_trans (show (0:ℝ) < 1/((n+1:ℕ):ℝ) by positivity) hn)
abbrev SupportByThresholds := @exercise_8_2_2_hint_union

-- 211:23-30 Use countable choice on the finite threshold sets.
theorem exercise_8_2_2 (h : FamilyAbsolute f) : (support f).Countable := by
  rw [exercise_8_2_2_hint_union]
  exact exercise_8_1_9 _ fun n => (exercise_8_2_2_hint h (n+1) (Nat.succ_pos _)).1.countable
abbrev CountSupportProof := @exercise_8_2_2

-- 208:32-37 Absolute convergence implies at most countable support.
theorem lemma_8_2_5 (h : FamilyAbsolute f) : (support f).Countable := exercise_8_2_2 h
abbrev CountSupport := @lemma_8_2_5

-- 208:47-48 On an uncountable domain the zero family has empty rather than denumerable support.
theorem p208_l48_counterexample {T : Type*} [Uncountable T] :
    FamilyAbsolute (fun _ : T => (0:ℝ)) ∧ ¬ Enumerable ↥(support (fun _ : T => (0:ℝ))) := by
  refine ⟨FamilySummability.mpr summable_zero,?_⟩
  rintro ⟨e⟩
  exact (e 0).property rfl
abbrev EmptySupportNotDenumerable := @p208_l48_counterexample

-- 208:38-46 Sum on the nonzero support, with a proof of absolute convergence.
def p208_l38 (f : X → ℝ) (_h : FamilyAbsolute f) := ∑' x : support f, f x
abbrev SupportTotal := @p208_l38

-- 208:47-51 Restriction is summable and gives the original total.
theorem p208_l48 (h : FamilyAbsolute f) :
    FamilyAbsolute (fun x : support f => f x) ∧ SupportTotal f h = ∑' x, f x :=
  ⟨FamilySummability.mpr ((FamilySummability.mp h).subtype _),tsum_subtype_support f⟩
abbrev SupportTotalBridge := @p208_l48

-- 208:49-51 On finite sets this agrees with the ordinary finite sum.
theorem p208_l50 [Fintype X] (h : FamilyAbsolute f) :
    SupportTotal f h = ∑ x, f x := (p208_l48 h).2.trans (tsum_fintype _)
abbrev FiniteSupportTotal := @p208_l50

-- 211:31-32 Chapter 7 applies on a common countable support for both summands.
theorem exercise_8_2_3_hint (h : FamilyAbsolute f) (k : FamilyAbsolute g) :
    (support f ∪ support g).Countable ∧ support (fun x => f x + g x) ⊆ support f ∪ support g := by
  refine ⟨(lemma_8_2_5 h).union (lemma_8_2_5 k),?_⟩
  intro x hx
  by_contra hn
  simp [support] at hn
  exact hx (by simp [hn.1,hn.2])
abbrev CommonCountableSupport := @exercise_8_2_3_hint

-- 211:31-32 Addition preserves the condition and adds totals.
theorem exercise_8_2_3_a (h : FamilyAbsolute f) (k : FamilyAbsolute g) :
    FamilyAbsolute (fun x => f x + g x) ∧
    ∑' x, (f x + g x) = (∑' x, f x) + ∑' x, g x :=
  ⟨FamilySummability.mpr ((FamilySummability.mp h).add (FamilySummability.mp k)),
    (FamilySummability.mp h).tsum_add (FamilySummability.mp k)⟩
abbrev FamilyAdditionProof := @exercise_8_2_3_a

-- 209:11-21 Sum of two absolutely convergent families.
theorem proposition_8_2_6_a (h : FamilyAbsolute f) (k : FamilyAbsolute g) :
    FamilyAbsolute (fun x => f x + g x) ∧
    ∑' x, (f x + g x) = (∑' x, f x) + ∑' x, g x := exercise_8_2_3_a h k
abbrev FamilyAddition := @proposition_8_2_6_a

-- 211:31-32 Pull out a real scalar, including zero.
theorem exercise_8_2_3_b (h : FamilyAbsolute f) (c : ℝ) :
    FamilyAbsolute (fun x => c * f x) ∧ ∑' x, c * f x = c * ∑' x, f x :=
  ⟨FamilySummability.mpr ((FamilySummability.mp h).mul_left c),tsum_mul_left⟩
abbrev FamilyScalingProof := @exercise_8_2_3_b

-- 209:22-30 Homogeneity of the sum.
theorem proposition_8_2_6_b (h : FamilyAbsolute f) (c : ℝ) :
    FamilyAbsolute (fun x => c * f x) ∧ ∑' x, c * f x = c * ∑' x, f x :=
  exercise_8_2_3_b h c
abbrev FamilyScaling := @proposition_8_2_6_b

-- 211:31-32 A disjoint exhaustive pair is a set and its complement.
theorem exercise_8_2_3_c (f : X → ℝ) {s t : Set X} (d : Disjoint s t) (u : s ∪ t = Set.univ) :
    (FamilyAbsolute f ↔ FamilyAbsolute (fun x : s => f x) ∧
      FamilyAbsolute (fun x : t => f x)) ∧
    (FamilyAbsolute f → ∑' x, f x = (∑' x : s, f x) + ∑' x : t, f x) := by
  have e : t = sᶜ := by
    ext x
    constructor
    · exact fun h hs => Set.disjoint_left.mp d hs h
    · intro h
      exact (show x ∈ s ∪ t by rw [u]; trivial).resolve_left h
  subst t
  simp only [FamilySummability]
  exact ⟨summable_subtype_and_compl.symm,fun h => (h.tsum_subtype_add_tsum_subtype_compl s).symm⟩
abbrev ComplementPartitionProof := @exercise_8_2_3_c

-- 209:31-43 Split across disjoint exhaustive pieces, allowing empty pieces.
theorem proposition_8_2_6_c (h : FamilyAbsolute f) {s t : Set X} (d : Disjoint s t)
    (u : s ∪ t = Set.univ) :
    (FamilyAbsolute (fun x : s => f x) ∧ FamilyAbsolute (fun x : t => f x)) ∧
    ∑' x, f x = (∑' x : s, f x) + ∑' x : t, f x :=
  ⟨(exercise_8_2_3_c f d u).1.mp h,(exercise_8_2_3_c f d u).2 h⟩
abbrev SplitAbsoluteFamily := @proposition_8_2_6_c

-- 209:44-62 Conversely the two restrictions suffice.
theorem proposition_8_2_6_c_converse {s t : Set X} (d : Disjoint s t) (u : s ∪ t = Set.univ)
    (h : FamilyAbsolute (fun x : s => f x)) (k : FamilyAbsolute (fun x : t => f x)) :
    FamilyAbsolute f ∧ ∑' x, f x = (∑' x : s, f x) + ∑' x : t, f x := by
  have m := (exercise_8_2_3_c f d u).1.mpr ⟨h,k⟩
  exact ⟨m,(exercise_8_2_3_c f d u).2 m⟩
abbrev JoinAbsoluteFamilies := @proposition_8_2_6_c_converse

-- 211:31-32 Transport summability and total by an equivalence.
theorem exercise_8_2_3_d (h : FamilyAbsolute f) (e : Y ≃ X) :
    FamilyAbsolute (f ∘ e) ∧ ∑' y, f (e y) = ∑' x, f x :=
  ⟨FamilySummability.mpr (e.summable_iff.mpr (FamilySummability.mp h)),e.tsum_eq f⟩
abbrev FamilyReindexingProof := @exercise_8_2_3_d

-- 209:63-76 Every bijection preserves the absolute sum.
theorem proposition_8_2_6_d (h : FamilyAbsolute f) (φ : Y → X) (b : Bijective φ) :
    FamilyAbsolute (f ∘ φ) ∧ ∑' y, f (φ y) = ∑' x, f x :=
  exercise_8_2_3_d h (Equiv.ofBijective φ b)
abbrev FamilyReindexing := @proposition_8_2_6_d

end Tao.Analysis1.Chapter08
