import Tao.Analysis1.Chapter07.Finite

/-! §7.1. Enumeration uses the one-based labels of Chapter 3. -/

noncomputable section
namespace Tao.Analysis1.Chapter07
open Finset Chapter03
variable {X Y : Type*} {n : ℕ}

-- 174:71-175:12 Evaluate f along a chosen enumeration, with label i+1 at position i.
def definition_7_1_6 (g : Set.Icc 1 n ≃ X) (f : X → ℝ) :=
  ∑ i : Fin n, f (g (ShiftCountingLabels n i))
abbrev EnumeratedSum := @definition_7_1_6

-- 175:4-5 Counting X gives an enumeration in the required direction.
theorem definition_7_1_6_exists (h : HasCardinality X n) : Nonempty (Set.Icc 1 n ≃ X) := by
  obtain ⟨e⟩ := (EquinumerosityViaEquivalences X (Set.Icc 1 n)).mp h
  exact ⟨e.symm⟩
abbrev EnumerationFromCount := @definition_7_1_6_exists

-- 180:50-52 Pull a function back to the labels and extend by zero outside the enumeration.
theorem exercise_7_1_2_hint [Fintype X] (g : Set.Icc 1 n ≃ X) (f : X → ℝ) :
    (∑ x, f x) = EnumeratedSum g f ∧
    EnumeratedSum g f = IntervalTotal 1 n (fun j =>
      if h : 1 ≤ j ∧ (j-1).toNat < n then f (g (ShiftCountingLabels n ⟨_,h.2⟩)) else 0) := by
  constructor
  · exact (((ShiftCountingLabels n).trans g).sum_comp f).symm
  · unfold EnumeratedSum definition_7_1_6 IntervalTotal definition_7_1_1
    rw [show ((n:ℤ)+1-1).toNat = n by omega,Finset.sum_range]
    refine sum_congr rfl fun i _ => ?_
    have h : 1 ≤ (1:ℤ)+i.val ∧ ((1:ℤ)+i.val-1).toNat < n := by omega
    dsimp only
    rw [dif_pos h]
    exact congrArg (fun t => f (g (ShiftCountingLabels n t))) (Fin.ext (by dsimp only; omega))
abbrev EnumerationIntervalBridge := @exercise_7_1_2_hint

def tripleWeights (i : Fin 3) : ℝ := if i = 0 then 2 else if i = 1 then 5 else -1

-- 175:13-25 In the given order the three distinct positions carry 2, 5 and −1.
theorem example_7_1_7 : (∑ i, tripleWeights i) = 6 := by
  norm_num [Fin.sum_univ_three,tripleWeights, show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide]
abbrev ThreeElementTotal := example_7_1_7

-- 175:26-34 Repeating the last object omits the first and gives three rather than six.
theorem example_7_1_7_counterexample :
    let h : Fin 3 → Fin 3 := fun i => if i = 1 then 1 else 2
    h 0 = 2 ∧ h 1 = 1 ∧ h 2 = 2 ∧ ¬Function.Injective h ∧
    ¬Function.Surjective h ∧ (∑ i, tripleWeights (h i)) = 3 ∧ (3 : ℝ) ≠ 6 := by
  refine ⟨rfl,rfl,rfl,fun he => (by decide : (0 : Fin 3) ≠ 2) (he rfl),?_,?_,by norm_num⟩
  · intro hs; obtain ⟨i,hi⟩ := hs 0
    fin_cases i <;> norm_num at hi <;> exact (by decide : (2 : Fin 3) ≠ 0) hi
  · norm_num [Fin.sum_univ_three,tripleWeights, show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide]
abbrev RepeatedLastObject := example_7_1_7_counterexample

-- 175:26-34 Swapping the first and third positions is the intended second enumeration.
theorem example_7_1_7_corrected :
    let h := Equiv.swap (0 : Fin 3) 2
    h 0 = 2 ∧ h 1 = 1 ∧ h 2 = 0 ∧ (∑ i, tripleWeights (h i)) = 6 := by
  intro h
  refine ⟨?_,?_,?_,(Equiv.sum_comp h tripleWeights).trans example_7_1_7⟩
  all_goals norm_num [h,Equiv.swap_apply_def] <;> decide
abbrev ReverseThreeObjects := example_7_1_7_corrected

-- 176:90-177:19 Delete j, closing its gap. For j last this just restricts the original map.
def p176_l90 (e : Fin (n+1) ≃ X) (j : Fin (n+1)) (x : X) (h : e j = x) :
    Fin n ≃ {y : X // y ≠ x} :=
  (finSuccAboveEquiv j).trans (e.subtypeEquiv (p := fun i => i ≠ j) (q := fun y => y ≠ x)
    (fun i => by rw [← h,e.injective.ne_iff]))
abbrev DeleteEnumerationEntry := @p176_l90

-- 176:24-114 Isolating a selected term leaves the sum over the compressed enumeration.
theorem p176_l24 (e : Fin (n+1) ≃ X) (j : Fin (n+1)) (x : X) (h : e j = x) (f : X → ℝ) :
    (∑ i, f (e i)) = (∑ i, f (DeleteEnumerationEntry e j x h i)) + f x := by
  rw [Fin.sum_univ_succAbove (fun i => f (e i)) j,h]
  exact add_comm (f x) _
abbrev SplitEnumerationEntry := @p176_l24

-- 176:6-10 The empty enumeration has zero total.
theorem p176_l06 (f : X → ℝ) (e : Fin 0 ≃ X) : (∑ i, f (e i)) = 0 := by simp
abbrev EmptyEnumerationSum := @p176_l06

-- 176:11-177:19 For the induction step match the final object, delete it in both lists and recurse.
theorem p176_l11 (f : X → ℝ) (g h : Fin n ≃ X) : (∑ i, f (g i)) = ∑ i, f (h i) := by
  induction n generalizing X with
  | zero => rw [p176_l06 f g,p176_l06 f h]
  | succ n ih =>
    let x := g (Fin.last n)
    obtain ⟨j,hj⟩ := h.surjective x
    rw [p176_l24 g (Fin.last n) x rfl f,p176_l24 h j x hj f]
    exact congrArg (· + f x) (ih (fun z : {y : X // y ≠ x} => f z)
      (DeleteEnumerationEntry g (Fin.last n) x rfl) (DeleteEnumerationEntry h j x hj))
abbrev MatchAndDeleteFinalEntry := @p176_l11

-- 175:35-51 Any two enumerations of the same set give the same total.
theorem proposition_7_1_8 (f : X → ℝ) (g h : Set.Icc 1 n ≃ X) :
    EnumeratedSum g f = EnumeratedSum h f :=
  p176_l11 f ((ShiftCountingLabels n).trans g) ((ShiftCountingLabels n).trans h)
abbrev EnumerationIndependentSum := @proposition_7_1_8

-- 177:20-29 A restricted sum only needs values on the subtype satisfying the predicate.
abbrev remark_7_1_10 (P : X → Prop) [Fintype {x // P x}] (f : {x // P x} → ℝ) :=
  ∑ x, f x
abbrev SumOnPredicate := @remark_7_1_10

-- 177:29-33 With n as the bound variable, the indicated interval has exactly three terms.
theorem remark_7_1_10_example (f : ℕ → ℝ) :
    (∑ n ∈ Icc 2 4, f n) = f 2 + f 3 + f 4 := by
  rw [show Icc 2 4 = ({2,3,4} : Finset ℕ) by decide]
  simp [add_assoc]
abbrev SumFromTwoToFour := remark_7_1_10_example

-- 177:37-41 No terms give zero.
theorem proposition_7_1_11_a [Fintype X] [IsEmpty X] (f : X → ℝ) : (∑ x, f x) = 0 := by simp
abbrev EmptyTypeTotal := @proposition_7_1_11_a

-- 177:42-46 One term gives its value.
theorem proposition_7_1_11_b [Fintype X] [Subsingleton X] (x : X) (f : X → ℝ) :
    (∑ y, f y) = f x := by
  have : (univ : Finset X) = {x} := by
    ext y
    simp [Subsingleton.elim y x]
  rw [this,sum_singleton]
abbrev OnePointTotal := @proposition_7_1_11_b

-- 177:47-54 Substitute by a bijection from the new domain.
theorem proposition_7_1_11_c [Fintype X] [Fintype Y] (f : X → ℝ) (g : Y ≃ X) :
    (∑ x, f x) = ∑ y, f (g y) := (g.sum_comp f).symm
abbrev SubstituteFiniteSum := @proposition_7_1_11_c

-- 178:14-29 A disjoint union contributes each summand once.
theorem proposition_7_1_11_e [DecidableEq X] (s t : Finset X) (hd : Disjoint s t) (f : X → ℝ) :
    (∑ x ∈ s ∪ t, f x) = (∑ x ∈ s, f x) + ∑ x ∈ t, f x := sum_union hd
abbrev DisjointUnionTotal := @proposition_7_1_11_e

-- 178:14-29 An assignment on the union alone suffices, by restricting the two smaller sums.
theorem proposition_7_1_11_e_domain [DecidableEq X] (s t : Finset X) (hd : Disjoint s t)
    (f : ↥(s ∪ t : Finset X) → ℝ) :
    (∑ x, f x) = (∑ x : ↥s, f ⟨x,mem_union.mpr (.inl x.property)⟩) +
      ∑ x : ↥t, f ⟨x,mem_union.mpr (.inr x.property)⟩ := by
  let F (x : X) := if h : x ∈ s ∪ t then f ⟨x,h⟩ else 0
  have e (u : Finset X) (hu : u ⊆ s ∪ t) :
      (∑ x ∈ u, F x) = ∑ x : ↥u, f ⟨x,hu x.property⟩ := by
    rw [← sum_coe_sort u F]
    exact sum_congr rfl fun x _ => dif_pos (hu x.property)
  have eq := proposition_7_1_11_e s t hd F
  rw [e (s ∪ t) (fun _ h => h),e s (fun _ h => mem_union.mpr (.inl h)),
    e t (fun _ h => mem_union.mpr (.inr h))] at eq
  exact eq
abbrev DisjointUnionOnOwnDomain := @proposition_7_1_11_e_domain

-- 178:30-40 A sum over a finite set preserves addition.
theorem proposition_7_1_11_f (s : Finset X) (f g : X → ℝ) :
    (∑ x ∈ s, (f x+g x)) = (∑ x ∈ s, f x) + ∑ x ∈ s, g x := sum_add_distrib
abbrev AddSetTotals := @proposition_7_1_11_f

-- 178:41-48 Finite summation commutes with scalar multiplication.
theorem proposition_7_1_11_g (s : Finset X) (f : X → ℝ) (c : ℝ) :
    (∑ x ∈ s, c*f x) = c*∑ x ∈ s, f x := (mul_sum ..).symm
abbrev ScaleSetTotal := @proposition_7_1_11_g

-- 178:49-57 Pointwise order on the set passes to its total.
theorem proposition_7_1_11_h (s : Finset X) (f g : X → ℝ) (h : ∀ x ∈ s, f x ≤ g x) :
    (∑ x ∈ s, f x) ≤ ∑ x ∈ s, g x := sum_le_sum h
abbrev CompareSetTotals := @proposition_7_1_11_h

-- 178:58-67 Magnitudes bound a finite set sum.
theorem proposition_7_1_11_i (s : Finset X) (f : X → ℝ) :
    |∑ x ∈ s, f x| ≤ ∑ x ∈ s, |f x| := abs_sum_le_sum_abs f s
abbrev SetTotalTriangle := @proposition_7_1_11_i

-- 180:50-52 Collect the nine finite summation laws, including the degenerate sets.
theorem exercise_7_1_2 [DecidableEq X] [Fintype X] [Fintype Y]
    (s t : Finset X) (x : X) (f g : X → ℝ) (e : Y ≃ X)
    (n m : ℤ) (a : ℤ → ℝ) (c : ℝ) :
    (∑ y ∈ (∅ : Finset X), f y) = 0 ∧ (∑ y ∈ ({x} : Finset X), f y) = f x ∧
    (∑ y, f y) = (∑ y, f (e y)) ∧
    (n ≤ m → IntervalTotal n m a = ∑ i ∈ Icc n m, a i) ∧
    (Disjoint s t → (∑ y ∈ s ∪ t, f y) = (∑ y ∈ s, f y) + ∑ y ∈ t, f y) ∧
    (∑ y ∈ s, (f y+g y)) = (∑ y ∈ s, f y) + (∑ y ∈ s, g y) ∧
    (∑ y ∈ s, c*f y) = c*(∑ y ∈ s, f y) ∧
    ((∀ y ∈ s, f y ≤ g y) → (∑ y ∈ s, f y) ≤ ∑ y ∈ s, g y) ∧
    |∑ y ∈ s, f y| ≤ ∑ y ∈ s, |f y| :=
  ⟨sum_empty, sum_singleton .., proposition_7_1_11_c f e, proposition_7_1_11_d n m a,
    fun h => proposition_7_1_11_e s t h f, proposition_7_1_11_f s f g,
    proposition_7_1_11_g s f c, proposition_7_1_11_h s f g, proposition_7_1_11_i s f⟩
abbrev AllFiniteSetSumRules := @exercise_7_1_2

-- 178:68-179:4 Two copies of one point overcount; a single visit to two points undercounts.
theorem remark_7_1_12 :
    let g : Fin 2 → Fin 1 := fun _ => 0
    let h : Fin 1 → Fin 2 := fun _ => 0
    (Function.Surjective g ∧ ¬Function.Injective g ∧
      (∑ i : Fin 2, (fun _ : Fin 1 => (1:ℝ)) (g i)) ≠ ∑ _i : Fin 1, (1:ℝ)) ∧
    (Function.Injective h ∧ ¬Function.Surjective h ∧
      (∑ i : Fin 1, (fun _ : Fin 2 => (1:ℝ)) (h i)) ≠ ∑ _i : Fin 2, (1:ℝ)) := by
  refine ⟨⟨fun y => ⟨0,Subsingleton.elim _ _⟩,fun hi => (by decide : (0:Fin 2) ≠ 1)
    (hi rfl),by norm_num⟩,fun _ _ _ => Subsingleton.elim _ _,?_,by norm_num⟩
  intro hs
  exact (by decide : (0:Fin 2) ≠ 1) (hs 1).choose_spec
abbrev SubstitutionNeedsBothDirections := remark_7_1_12

-- 179:4-16 Any permutation of the interval preserves the total.
theorem remark_7_1_12_perm (n m : ℤ) (a : Set.Icc n m → ℝ) (e : Equiv.Perm (Set.Icc n m)) :
    (∑ i, a i) = ∑ i, a (e i) := proposition_7_1_11_c a e
abbrev PermuteIntegerInterval := remark_7_1_12_perm

-- 179:19-31 The sum over a rectangle agrees with summing row totals.
theorem lemma_7_1_13 (s : Finset X) (t : Finset Y) (f : X × Y → ℝ) :
    (∑ x ∈ s, ∑ y ∈ t, f (x,y)) = ∑ z ∈ s ×ˢ t, f z := (sum_product s t f).symm
abbrev SumRectangleByRows := @lemma_7_1_13

-- 179:37-38 Both sides of the empty-row case vanish.
theorem p179_l37 (t : Finset Y) (f : X × Y → ℝ) :
    (∑ x ∈ (∅ : Finset X), ∑ y ∈ t, f (x,y)) = 0 ∧
    (∑ z ∈ (∅ : Finset X) ×ˢ t, f z) = 0 := by simp
abbrev EmptyRowRectangle := @p179_l37

-- 179:39-180:8 The added row has its own disjoint rectangle and contributes precisely its row sum.
theorem p179_l39 [DecidableEq X] (s : Finset X) (t : Finset Y) (x : X)
    (hx : x ∉ s) (f : X × Y → ℝ) :
    Disjoint (s ×ˢ t) (({x} : Finset X) ×ˢ t) ∧
    (∑ z ∈ insert x s ×ˢ t, f z) = (∑ z ∈ s ×ˢ t, f z) + ∑ y ∈ t, f (x,y) := by
  refine ⟨disjoint_left.mpr ?_,?_⟩
  · rintro ⟨a,b⟩ ha hb
    simp only [mem_product,mem_singleton] at ha hb
    exact hx (hb.1 ▸ ha.1)
  · rw [sum_product,sum_insert hx,sum_product,add_comm]
abbrev InsertDisjointRow := @p179_l39

-- 180:41-43 Swapping coordinates is invertible and reindexes the product sum.
theorem p180_l41 [Fintype X] [Fintype Y] (f : X × Y → ℝ) :
    Function.Bijective (@Prod.swap X Y) ∧
    (∑ z, f z) = ∑ w : Y × X, f w.swap :=
  ⟨(Equiv.prodComm X Y).bijective,proposition_7_1_11_c f (Equiv.prodComm Y X)⟩
abbrev SwapProductSummation := @p180_l41

-- 180:9-33 Both orders of iteration give the corresponding product sum and these are equal.
theorem corollary_7_1_14 [Fintype X] [Fintype Y] (f : X × Y → ℝ) :
    (∑ x, ∑ y, f (x,y)) = (∑ z, f z) ∧
    (∑ z, f z) = (∑ w : Y × X, f w.swap) ∧
    (∑ w : Y × X, f w.swap) = ∑ y, ∑ x, f (x,y) :=
  ⟨(Fintype.sum_prod_type f).symm,(p180_l41 f).2,Fintype.sum_prod_type (fun w : Y × X => f w.swap)⟩
abbrev FiniteFubiniEqualities := @corollary_7_1_14

end Tao.Analysis1.Chapter07
