import Wilansky.TopologyForAnalysis.Chapter03.Preorders
import Mathlib.Data.List.Lex

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter03
open Set Filter Topology
variable {X Y : Type*}

abbrev p057_l29 := ℝ ×ₗ ℝ
abbrev LexPlane := p057_l29
theorem problem_3_3_8 (p q : ℝ × ℝ) :
    (toLex p ≤ toLex q ↔ p.1 < q.1 ∨ p.1 = q.1 ∧ p.2 ≤ q.2) ∧
      ReflexiveLaw (X := LexPlane) (· ≥ ·) ∧ TransitiveLaw (X := LexPlane) (· ≥ ·) :=
  ⟨Prod.Lex.toLex_le_toLex,orderLaws _⟩
abbrev LexicographicComparison := problem_3_3_8

def p057_l34 (r : BinaryRelation X) :=
  ReflexiveLaw r ∧ TransitiveLaw r ∧ AntisymmetricLaw r ∧ ∀ x y, r x y ∨ r y x
abbrev TotalOrderLaw := @p057_l34

theorem problem_3_3_9 : TotalOrderLaw (X := LexPlane) (· ≤ ·) :=
  ⟨fun _ => le_rfl,fun _ _ _ => le_trans,fun _ _ => le_antisymm,le_total⟩
abbrev LexicographicTotalOrder := problem_3_3_9

-- Strict comparison here rules out distinct mutually comparable ties in a preorder.
abbrev p057_l37 [Preorder X] (S : Set X) := IsChain (· < ·) S
abbrev Chain := @p057_l37

theorem linearChain [LinearOrder X] (S : Set X) : Chain S :=
  fun _ _ _ _ different => lt_or_gt_of_ne different

theorem problem_3_3_10 (S : Set ℝ) : Chain S := linearChain S
abbrev EveryRealSubsetChain := problem_3_3_10

theorem problem_3_3_11 [Countable X] [Preorder X] : ∃ S : Set X, IsMaxChain (· < ·) S := by
  obtain ⟨S,maximal,_⟩ := (show IsChain (· < ·) (∅ : Set X) from IsChain.empty).exists_maxChain
  exact ⟨S,maximal⟩
abbrev CountableMaximalChain := @problem_3_3_11

theorem problem_3_3_104 : ∃ family : Set (Set ℚ), ¬ family.Countable ∧
    Chain family ∧ (⋃₀ family).Countable := by
  let cut := fun r : ℝ => {q : ℚ | (q : ℝ) < r}
  have growth : StrictMono cut := by
    intro a b before
    obtain ⟨q,left,right⟩ := exists_rat_btwn before
    exact lt_of_le_not_ge (fun _ lower => lt_trans lower before)
      (fun back => left.not_ge (le_of_lt (back (show q ∈ cut b from right))))
  refine ⟨range cut,fun small => ?_,?_,to_countable _⟩
  · letI : Countable (range cut) := countable_coe_iff.2 small
    have embedding : Function.Injective (fun x => (⟨cut x,mem_range_self x⟩ : range cut)) :=
      fun _ _ equal => growth.injective (congrArg Subtype.val equal)
    exact not_countable_univ (α := ℝ) (countable_univ_iff.2 embedding.countable)
  · rintro _ ⟨a,rfl⟩ _ ⟨b,rfl⟩ different
    exact (lt_or_gt_of_ne (mt (congrArg cut) different)).imp (fun h => growth h) (fun h => growth h)
abbrev UncountableRationalCutChain := problem_3_3_104

theorem problem_3_3_105 : ∃ S : Set LexPlane, S.Infinite ∧ Chain S := by
  let axis := fun x : ℝ => toLex (x,(0 : ℝ))
  have injective : Function.Injective axis := fun _ _ same =>
    congrArg (fun p : LexPlane => (ofLex p).1) same
  exact ⟨range axis,infinite_range_of_injective injective,linearChain _⟩
abbrev LexicographicInfiniteAxis := problem_3_3_105

theorem problem_3_3_106_a (S : Set X) : (letI := DiscreteOrder X; Chain S) ↔ S.Subsingleton := by
  letI := DiscreteOrder X
  constructor
  · intro chain a left b right
    by_contra different
    exact (chain left right different).elim (fun h => different h.le)
      (fun h => different (show b = a from h.le).symm)
  · exact fun small _ left _ right different => (different (small left right)).elim
abbrev DiscreteChainsSubsingleton := @problem_3_3_106_a

theorem problem_3_3_106_b (S : Set X) : (letI := IndiscreteOrder X; Chain S) ↔ S.Subsingleton := by
  letI := IndiscreteOrder X
  constructor
  · intro chain a left b right
    by_contra different
    exact (chain left right different).elim (fun h => h.not_ge trivial) (fun h => h.not_ge trivial)
  · exact fun small _ left _ right different => (different (small left right)).elim
abbrev UniversalChainsSubsingleton := @problem_3_3_106_b

abbrev p058_l15 := List (Fin 26)
abbrev Word := p058_l15

theorem p058_l17 {a b : Fin 26} (different : a ≠ b) (tail : Word) :
    (a :: b :: tail) ≠ (b :: a :: tail) := fun equal => different (List.cons.inj equal).1
abbrev LetterOrderMatters := @p058_l17

theorem problem_3_3_107_counterexample : ([1] : Word) < [1,0] ∧
    ¬ ∃ w : Word, [1] < w ∧ w < [1,0] := by
  refine ⟨by decide,?_⟩
  rintro ⟨w,larger,smaller⟩
  cases w with
  | nil => exact (by decide : ¬ ([1] : Word) < []) larger
  | cons a rest =>
    have equal := le_antisymm (List.head_le_of_lt smaller) (List.head_le_of_lt larger)
    subst a
    cases rest with
    | nil => exact lt_irrefl _ larger
    | cons b tail =>
      have shorter : (b :: tail) < ([0] : Word) := (List.lex_cons_iff).mp smaller
      have zero : b = 0 := le_antisymm (List.head_le_of_lt shorter) (Fin.zero_le _)
      subst b
      have impossible : tail < ([] : Word) := List.lex_cons_iff.mp shorter
      change List.Lex (· < ·) tail [] at impossible
      cases impossible
abbrev ImmediateWordSuccessor := problem_3_3_107_counterexample

-- `v` is not `u` followed by the first letter because of Errata Wilansky-010.
theorem problem_3_3_107_corrected (u v : Word) (ordered : u < v) (notNext : v ≠ u ++ [0]) :
    ∃ w, u < w ∧ w < v := by
  refine ⟨u ++ [0],?_,?_⟩
  · simpa using List.Lex.append_left (· < ·) (show List.Lex (· < ·) ([] : Word) [0] from .nil) u
  change List.Lex (· < ·) u v at ordered
  induction ordered with
  | @nil a tail =>
    cases a using Fin.cases with
    | zero =>
      cases tail with
      | nil => exact (notNext rfl).elim
      | cons => exact List.Lex.cons List.Lex.nil
    | succ a => exact List.Lex.rel (Fin.succ_pos _)
  | rel smaller => exact List.Lex.rel smaller
  | cons _ ih => exact List.Lex.cons (ih fun equal => notNext (by simp [equal]))
abbrev WordGapCriterion := problem_3_3_107_corrected

theorem p058_l20 : StrictMono (fun n : ℕ => (1 :: List.replicate (n+1) 2 : Word)) := by
  apply strictMono_nat_of_lt_succ
  intro n
  apply List.Lex.cons
  induction n with
  | zero => exact List.Lex.cons List.Lex.nil
  | succ n ih => simpa only [List.replicate_succ] using List.Lex.cons (a := (2 : Fin 26)) ih
abbrev IncreasingRepeatedLetter := p058_l20

theorem problem_3_3_108 : StrictAnti (fun n : ℕ => (List.replicate n 0 ++ [1] : Word)) := by
  apply strictAnti_nat_of_succ_lt
  intro n
  induction n with
  | zero => exact List.Lex.rel (by decide)
  | succ n ih =>
    simp only [List.replicate_succ,List.cons_append] at ih ⊢
    exact List.Lex.cons ih
abbrev DecreasingInitialLetters := problem_3_3_108

abbrev p058_l27 [Preorder X] (S : Set X) := IsCofinal S
abbrev Cofinal := @p058_l27

theorem problem_3_3_110 : ∃ C : Set (ℝ × ℝ), IsMaxChain (· ≤ ·) C ∧ ¬ IsCofinal C := by
  let line : Set (ℝ × ℝ) := {p | p.2 = 0}
  refine ⟨line,⟨?_,?_⟩,?_⟩
  · intro a left b right _
    have same : a.2 = b.2 := (show a.2 = 0 from left).trans (show b.2 = 0 from right).symm
    exact (le_total a.1 b.1).imp (fun h => ⟨h,same.le⟩) (fun h => ⟨h,same.ge⟩)
  · intro C chain contains
    apply Subset.antisymm contains
    intro p inside
    have compare (r : ℝ) (different : p.1 ≠ r) :=
      chain inside (contains (show (r,0) ∈ line from rfl)) (fun same => different (congrArg Prod.fst same))
    change p.2 = 0
    rcases compare (p.1+1) (by linarith) with below | above
    · rcases compare (p.1-1) (by linarith) with tooLow | higher
      · exact False.elim (by linarith [show p.1 ≤ p.1-1 from tooLow.1])
      · exact le_antisymm below.2 higher.2
    · exact False.elim (by linarith [show p.1+1 ≤ p.1 from above.1])
  · intro cofinal
    obtain ⟨p,onLine,above⟩ := cofinal (0,1)
    linarith [show p.2 = 0 from onLine,show 1 ≤ p.2 from above.2]
abbrev MaximalHorizontalChainNotCofinal := problem_3_3_110

abbrev p058_l30 [Preorder X] [Preorder Y] [IsDirectedOrder X] [IsDirectedOrder Y]
    [Nonempty X] [Nonempty Y] (f : X → Y) := Tendsto f atTop atTop
abbrev Finalizing := @p058_l30
abbrev p058_l32 [Preorder X] [Preorder Y] (f : X → Y) := Monotone f
abbrev Isotone := @p058_l32

theorem problem_3_3_111 [Preorder X] [Preorder Y] [IsDirectedOrder X] [IsDirectedOrder Y]
    [Nonempty X] [Nonempty Y] {f : X → Y} (increasing : Monotone f) :
    Finalizing f ↔ IsCofinal (range f) := by
  rw [Finalizing,p058_l30,increasing.tendsto_atTop_atTop_iff]
  simp [IsCofinal]
abbrev MonotoneFinalizingCriterion := @problem_3_3_111

theorem problem_3_3_112 (f : Ioc (0 : ℝ) 1 → Ioo (0 : ℝ) 1) : ¬ Tendsto f atTop atTop := by
  let last : Ioc (0 : ℝ) 1 := ⟨1,zero_lt_one,le_rfl⟩
  intro finalizing
  obtain ⟨greater,larger⟩ := exists_gt (f last)
  obtain ⟨start,tail⟩ := tendsto_atTop_atTop.1 finalizing greater
  exact larger.not_ge (tail last start.property.2)
abbrev LastIndexObstructsFinalizing := problem_3_3_112

theorem problem_3_3_202 :
    IsDirectedOrder (Finset ℝ) ∧ ¬ ∃ C : Set (Finset ℝ), Chain C ∧ IsCofinal C := by
  refine ⟨inferInstance,?_⟩
  rintro ⟨C,chain,cofinal⟩
  have small : C.Countable := by
    apply countable_iff_exists_injOn.mpr
    refine ⟨Finset.card,fun A left B right equal => ?_⟩
    by_contra different
    rcases chain left right different with less | more
    · exact different (Finset.eq_of_subset_of_card_le less.le equal.ge)
    · exact different (Finset.eq_of_subset_of_card_le more.le equal.le).symm
  letI : Countable C := countable_coe_iff.2 small
  apply not_countable_univ (α := ℝ)
  apply (countable_iUnion (fun i : C => i.val.finite_toSet.countable)).mono
  intro r _
  obtain ⟨A,member,contains⟩ := cofinal {r}
  exact mem_iUnion.mpr ⟨⟨A,member⟩,contains (Finset.mem_singleton_self r)⟩
abbrev FiniteSubsetsNoCofinalChain := problem_3_3_202

def p058_l51 [Preorder X] [Preorder Y] (u : X → Y) := Function.Injective u ∧ Monotone u
abbrev InjectiveIsotone := @p058_l51

theorem problem_3_3_203 (X : Type*) [LinearOrder X] [Countable X] [DenselyOrdered X]
    [Nonempty X] [NoMinOrder X] [NoMaxOrder X] : Nonempty (X ≃o ℚ) :=
  Order.iso_of_countable_dense X ℚ
abbrev CountableDenseOrderIsRational := problem_3_3_203

def p058_l52 := {q : ℚ | ∃ (m : ℤ) (k : ℕ), q = (m : ℚ) / 2^k}
abbrev DyadicRationals := p058_l52

theorem problem_3_3_203_hint (X : Type*) [LinearOrder X] [Countable X] [DenselyOrdered X]
    [Nonempty X] [NoMinOrder X] [NoMaxOrder X] :
    Nonempty (X ≃o DyadicRationals) ∧ Nonempty (ℚ ≃o DyadicRationals) := by
  have integral (n : ℤ) : (n : ℚ) ∈ DyadicRationals := ⟨n,0,by simp⟩
  letI : Nonempty DyadicRationals := ⟨⟨_,integral 0⟩⟩
  letI : NoMinOrder DyadicRationals := ⟨fun x => by
    obtain ⟨n,smaller⟩ := exists_int_lt x.val
    exact ⟨⟨_,integral n⟩,smaller⟩⟩
  letI : NoMaxOrder DyadicRationals := ⟨fun x => by
    obtain ⟨n,larger⟩ := exists_int_gt x.val
    exact ⟨⟨_,integral n⟩,larger⟩⟩
  letI : DenselyOrdered DyadicRationals := ⟨fun x y before => by
    have between : x.val < y.val := before
    refine ⟨⟨(x.val+y.val)/2,?_⟩,show x.val < (x.val+y.val)/2 by linarith,
      show (x.val+y.val)/2 < y.val by linarith⟩
    obtain ⟨a,i,first⟩ := x.property
    obtain ⟨b,j,second⟩ := y.property
    refine ⟨a*2^j+b*2^i,i+j+1,?_⟩
    rw [first,second,pow_succ,pow_add]
    push_cast
    field_simp
    <;> ring⟩
  exact ⟨Order.iso_of_countable_dense X DyadicRationals,
    Order.iso_of_countable_dense ℚ DyadicRationals⟩
abbrev DyadicIntermediateOrder := problem_3_3_203_hint

end Wilansky.TopologyForAnalysis.Chapter03
