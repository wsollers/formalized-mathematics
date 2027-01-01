import Laures.ABasicCourseInTopology.Chapter05.SymmetricCircle
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Data.Fin.Tuple.Sort

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter05
open Chapter02 Chapter07 Set Topology

lemma samePower {n : ℕ} {X : Type*} {x y : Fin n → X} (σ : Equiv.Perm (Fin n)) (equal : permute x σ = y) :
    Quotient.mk (symRel n X) x = Quotient.mk (symRel n X) y := Quotient.sound ⟨σ,equal⟩

-- The finite permutation quotient of a Hausdorff space is Hausdorff.
instance symmetricPowerHausdorff (n : ℕ) (X : Type*) [TopologicalSpace X] [T2Space X] :
    T2Space (SymmetricPower n X) := by
  let q : (Fin n → X) → SymmetricPower n X := Quotient.mk (symRel n X)
  have quotient : IsQuotientMap q := isQuotientMap_quotient_mk' (s := symRel n X)
  have shift (σ : Equiv.Perm (Fin n)) : Continuous fun x : Fin n → X => permute x σ :=
    continuous_pi fun i => continuous_apply (σ i)
  have opens : IsOpenMap q := by
    intro U hU
    apply quotient.isCoinducing.isOpen_preimage.mp
    have equal : q ⁻¹' (q '' U) = ⋃ σ : Equiv.Perm (Fin n), (fun x => permute x σ) ⁻¹' U := by
      ext x
      simp only [mem_preimage,mem_image,mem_iUnion]
      constructor
      · rintro ⟨y,member,same⟩
        obtain ⟨σ,rfl⟩ := Quotient.exact same.symm
        exact ⟨σ,member⟩
      · rintro ⟨σ,member⟩
        exact ⟨_,member,(samePower σ rfl).symm⟩
    rw [equal]
    exact isOpen_iUnion fun σ => hU.preimage (shift σ)
  apply (t2Space_iff_of_isOpenQuotientMap
    (show IsOpenQuotientMap q from ⟨quotient.surjective,quotient.continuous,opens⟩)).mpr
  have equal : {p : (Fin n → X) × (Fin n → X) | q p.1 = q p.2} =
      ⋃ σ : Equiv.Perm (Fin n), {p | permute p.1 σ = p.2} := by
    ext p
    simp only [mem_setOf_eq,mem_iUnion]
    exact ⟨fun same => Quotient.exact same,fun same => Quotient.sound same⟩
  rw [equal]
  exact isClosed_iUnion_of_finite fun σ => isClosed_eq ((shift σ).comp continuous_fst) continuous_snd

namespace SymmetricCircle

def turn (t : ℝ) : RealProjective 1 := projectivePhase.choose.symm (Circle.exp (2*Real.pi*t))

lemma continuousTurn : Continuous turn :=
  projectivePhase.choose.symm.continuous.comp (Circle.exp.continuous.comp (by fun_prop))

lemma sameAngle (s t : ℝ) : Circle.exp (2*Real.pi*s) = Circle.exp (2*Real.pi*t) ↔ ∃ k : ℤ, s = t+k := by
  rw [Circle.exp_eq_exp]
  refine exists_congr fun k => ?_
  have positive := Real.pi_pos
  constructor
  · intro equal
    apply mul_left_cancel₀ (show 2*Real.pi ≠ 0 by positivity)
    linear_combination equal
  · rintro rfl
    ring

lemma sameTurn (s t : ℝ) : turn s = turn t ↔ ∃ k : ℤ, s = t+k :=
  projectivePhase.choose.symm.injective.eq_iff.trans (sameAngle s t)

lemma angleOf (z : Circle) : ∃ t : ℝ, Circle.exp (2*Real.pi*t) = z := by
  refine ⟨Complex.arg z/(2*Real.pi),?_⟩
  rw [mul_div_cancel₀ _ (by positivity)]
  exact Circle.exp_arg z

lemma turnSurjective (l : RealProjective 1) : ∃ t : ℝ, turn t = l := by
  obtain ⟨t,equal⟩ := angleOf (projectivePhase.choose l)
  exact ⟨t,by rw [turn,equal,Homeomorph.symm_apply_apply]⟩

variable {m : ℕ}

def unordered (x : Fin (m+1) → ℝ) : Power (m+1) := Quotient.mk (symRel (m+1) (RealProjective 1)) fun i => turn (x i)

lemma productTurns (x : Fin (m+1) → ℝ) : product (m+1) (unordered x) = Circle.exp (2*Real.pi*∑ i, x i) := by
  have partialProducts (s : Finset (Fin (m+1))) :
      ∏ i ∈ s, Circle.exp (2*Real.pi*x i) = Circle.exp (2*Real.pi*∑ i ∈ s, x i) := by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s outside earlier => rw [Finset.prod_insert outside,Finset.sum_insert outside,earlier,mul_add,Circle.exp_add]
  refine Eq.trans ?_ (partialProducts Finset.univ)
  change ∏ i, projectivePhase.choose (turn (x i)) = _
  exact Finset.prod_congr rfl fun i _ => projectivePhase.choose.apply_symm_apply _

-- Points listed in order around the circle, starting anywhere and covering at most one turn.
structure Ordered (x : Fin (m+1) → ℝ) : Prop where
  monotone : Monotone x
  window : x (Fin.last m) ≤ x 0+1

-- The sum of floors does not see the order or an integral change of sum zero.
-- It recovers each coordinate of an ordered list.
lemma orderedCompare {x y : Fin (m+1) → ℝ} (left : Ordered x) (right : Ordered y)
    (sum : ∑ i, x i = ∑ i, y i) (σ : Equiv.Perm (Fin (m+1))) (k : Fin (m+1) → ℤ)
    (lift : ∀ i, y i = x (σ i)+k i) (j : Fin (m+1)) : x j ≤ y j := by
  by_contra! earlier
  have total : ∑ i, k i = 0 := by
    have real : ∑ i, x i = ∑ i, x i+∑ i, (k i : ℝ) := by
      calc
        _ = ∑ i, y i := sum
        _ = ∑ i, (x (σ i)+k i) := Finset.sum_congr rfl fun i _ => lift i
        _ = _ := by rw [Finset.sum_add_distrib,Equiv.sum_comp σ x]
    exact_mod_cast (left_eq_add.mp real)
  have counts : ∑ i, ⌊y j-y i⌋ = ∑ i, ⌊y j-x i⌋ := by
    calc
      _ = ∑ i, (⌊y j-x (σ i)⌋-k i) := Finset.sum_congr rfl fun i _ => by
        rw [lift i,← sub_sub,Int.floor_sub_intCast]
      _ = _ := by rw [Finset.sum_sub_distrib,total,sub_zero,Equiv.sum_comp σ fun i => ⌊y j-x i⌋]
  have lower : ∑ i, (if i ≤ j then (0:ℤ) else -1) ≤ ∑ i, ⌊y j-y i⌋ := by
    apply Finset.sum_le_sum
    intro i _
    apply Int.le_floor.mpr
    split_ifs with before
    · rw [Int.cast_zero,sub_nonneg]
      exact right.monotone before
    · have first := right.monotone (Fin.zero_le j)
      have last := right.monotone (Fin.le_last i)
      have window := right.window
      push_cast
      linarith
  have upper : ∑ i, ⌊y j-x i⌋ ≤ ∑ i, (if i < j then (0:ℤ) else -1) := by
    apply Finset.sum_le_sum
    intro i _
    apply Int.lt_add_one_iff.mp
    apply Int.floor_lt.mpr
    split_ifs with before
    · have first := left.monotone (Fin.zero_le i)
      have last := left.monotone (Fin.le_last j)
      have window := left.window
      push_cast
      linarith
    · have after := left.monotone (not_lt.mp before)
      push_cast
      linarith
  have strict : ∑ i, (if i < j then (0:ℤ) else -1) < ∑ i, (if i ≤ j then (0:ℤ) else -1) := by
    apply Finset.sum_lt_sum
    · intro i _
      by_cases before : i < j
      · rw [if_pos before,if_pos before.le]
      · rw [if_neg before]
        split_ifs <;> norm_num
    · exact ⟨j,Finset.mem_univ j,by simp⟩
  omega

lemma orderedUnique {x y : Fin (m+1) → ℝ} (left : Ordered x) (right : Ordered y)
    (sum : ∑ i, x i = ∑ i, y i) (same : unordered x = unordered y) : x = y := by
  have compare {x y : Fin (m+1) → ℝ} (left : Ordered x) (right : Ordered y)
      (sum : ∑ i, x i = ∑ i, y i) (same : unordered x = unordered y) (j) : x j ≤ y j := by
    obtain ⟨σ,equal⟩ := Quotient.exact same
    have shifts (i) : ∃ k : ℤ, y i = x (σ i)+k := (sameTurn _ _).mp (congrFun equal i).symm
    choose k lift using shifts
    exact orderedCompare left right sum σ k lift j
  exact funext fun j => le_antisymm (compare left right sum same j) (compare right left sum.symm same.symm j)

-- Moving the first point once around the circle keeps the list ordered.
lemma advance {x : Fin (m+1) → ℝ} (ordered : Ordered x) :
    ∃ y, Ordered y ∧ ∑ i, y i = ∑ i, x i+1 ∧ unordered y = unordered x := by
  let y : Fin (m+1) → ℝ := Fin.snoc (Fin.tail x) (x 0+1)
  have inner (i : Fin m) : y i.castSucc = x i.succ := Fin.snoc_castSucc (α := fun _ => ℝ) _ _ i
  have outer : y (Fin.last m) = x 0+1 := Fin.snoc_last (α := fun _ => ℝ) _ _
  have later (i) : x 0 ≤ y i := by
    refine Fin.lastCases ?_ (fun i => ?_) i
    · rw [outer]
      linarith
    · rw [inner]
      exact ordered.monotone (Fin.zero_le _)
  refine ⟨y,⟨?_,by rw [outer]; linarith [later 0]⟩,?_,?_⟩
  · intro i j
    refine Fin.lastCases ?_ (fun j => ?_) j
    · intro _
      refine Fin.lastCases le_rfl (fun i => ?_) i
      rw [inner,outer]
      exact (ordered.monotone (Fin.le_last _)).trans ordered.window
    · refine Fin.lastCases (fun impossible => ?_) (fun i before => ?_) i
      · exact (impossible.not_gt (Fin.castSucc_lt_last j)).elim
      · rw [inner,inner]
        exact ordered.monotone (Fin.succ_le_succ_iff.mpr (Fin.castSucc_le_castSucc_iff.mp before))
  · rw [Fin.sum_univ_castSucc,outer,Fin.sum_univ_succ x]
    simp only [inner]
    ring
  · refine (samePower (finRotate (m+1)) (funext fun i => ?_)).symm
    change turn (x (finRotate (m+1) i)) = turn (y i)
    refine Fin.lastCases ?_ (fun i => ?_) i
    · rw [finRotate_last,outer]
      exact (sameTurn _ _).mpr ⟨-1,by push_cast; ring⟩
    · rw [inner,finRotate_apply,Fin.coeSucc_eq_succ]

lemma advanceMany {x : Fin (m+1) → ℝ} (ordered : Ordered x) (k : ℕ) :
    ∃ y, Ordered y ∧ ∑ i, y i = ∑ i, x i+k ∧ unordered y = unordered x := by
  induction k with
  | zero => exact ⟨x,ordered,by simp,rfl⟩
  | succ k earlier =>
    obtain ⟨y,order,sum,same⟩ := earlier
    obtain ⟨z,order,sum',same'⟩ := advance order
    exact ⟨z,order,by rw [sum',sum]; push_cast; ring,same'.trans same⟩

lemma orderedExists (p : Power (m+1)) (c : ℝ) (value : product (m+1) p = Circle.exp (2*Real.pi*c)) :
    ∃ x, Ordered x ∧ ∑ i, x i = c ∧ unordered x = p := by
  obtain ⟨z,rfl⟩ := Quotient.exists_rep p
  choose t lift using fun i => turnSurjective (z i)
  let a : ℤ := ⌊c/(m+1)⌋-1
  let y (i : Fin (m+1)) : ℝ := Int.fract (t i)+a
  have turns (i) : turn (y i) = z i := by
    rw [← lift i]
    refine (sameTurn _ _).mpr ⟨a-⌊t i⌋,?_⟩
    simp only [y,Int.fract]
    push_cast
    ring
  let x := y ∘ Tuple.sort y
  have ordered : Ordered x := by
    refine ⟨Tuple.monotone_sort y,?_⟩
    have high := Int.fract_lt_one (t (Tuple.sort y (Fin.last m)))
    have low := Int.fract_nonneg (t (Tuple.sort y 0))
    simp only [x,y,Function.comp_apply] at *
    linarith
  have same : unordered x = Quotient.mk (symRel (m+1) (RealProjective 1)) z :=
    (samePower (Tuple.sort y) (funext fun i => (turns (Tuple.sort y i)).symm)).symm
  have small : ∑ i, x i ≤ c := by
    have bound (i) : y i ≤ c/(m+1) := by
      have high := Int.fract_lt_one (t i)
      have floor := Int.floor_le (c/(m+1))
      simp only [y,a]
      push_cast
      linarith
    refine (Finset.sum_le_sum fun i _ => bound (Tuple.sort y i)).trans (le_of_eq ?_)
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    push_cast
    field_simp
  obtain ⟨k,equal⟩ := (sameAngle c (∑ i, x i)).mp (by rw [← value,← same,productTurns])
  have nonnegative : 0 ≤ k := by
    have : (0:ℝ) ≤ k := by linarith
    exact_mod_cast this
  obtain ⟨N,rfl⟩ := Int.eq_ofNat_of_zero_le nonnegative
  obtain ⟨w,order,sum,same'⟩ := advanceMany ordered N
  exact ⟨w,order,by rw [sum,equal]; push_cast; rfl,same'.trans same⟩

-- Barycentric coordinates are the gaps between successive points, the last
-- one being the gap back to the start.
def offsets (s : stdSimplex ℝ (Fin (m+1))) : Fin (m+1) → ℝ := Fin.partialSum fun i : Fin m => s.val i.castSucc

def place (c : ℝ) (s : stdSimplex ℝ (Fin (m+1))) (j : Fin (m+1)) : ℝ :=
  (c-∑ i, offsets s i)/(m+1)+offsets s j

lemma offsetsZero (s : stdSimplex ℝ (Fin (m+1))) : offsets s 0 = 0 := Fin.partialSum_zero _

lemma offsetsSucc (s : stdSimplex ℝ (Fin (m+1))) (i : Fin m) :
    offsets s i.succ = offsets s i.castSucc+s.val i.castSucc := Fin.partialSum_succ _ i

lemma partialLast (f : Fin m → ℝ) : Fin.partialSum f (Fin.last m) = ∑ i, f i := by
  rw [Fin.partialSum,Fin.val_last,List.take_of_length_le (by simp),List.sum_ofFn]

lemma continuousOffsets (j : Fin (m+1)) : Continuous fun s : stdSimplex ℝ (Fin (m+1)) => offsets s j := by
  induction j using Fin.induction with
  | zero => simpa only [offsetsZero] using continuous_const
  | succ i earlier =>
    simp only [offsetsSucc]
    exact earlier.add ((continuous_apply i.castSucc).comp continuous_subtype_val)

lemma continuousPlace (c : ℝ) : Continuous (place (m := m) c) :=
  continuous_pi fun j => ((continuous_const.sub (continuous_finsetSum _ fun i _ => continuousOffsets i)).div_const _).add
    (continuousOffsets j)

lemma placeOrdered (c : ℝ) (s : stdSimplex ℝ (Fin (m+1))) : Ordered (place c s) := by
  constructor
  · apply Fin.monotone_iff_le_succ.mpr
    intro i
    have positive := s.property.1 i.castSucc
    simp only [place,offsetsSucc]
    linarith
  · have total := s.property.2
    have positive := s.property.1 (Fin.last m)
    rw [Fin.sum_univ_castSucc] at total
    have last : offsets s (Fin.last m) = ∑ i : Fin m, s.val i.castSucc := partialLast _
    simp only [place,offsetsZero,last]
    linarith

lemma placeSum (c : ℝ) (s : stdSimplex ℝ (Fin (m+1))) : ∑ j, place c s j = c := by
  simp only [place,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  push_cast
  field_simp
  ring

lemma placeInjective (c : ℝ) : Function.Injective (place (m := m) c) := by
  intro s t same
  have first := congrFun same 0
  simp only [place,offsetsZero,add_zero] at first
  have offset (j) : offsets s j = offsets t j := by
    have entry := congrFun same j
    simp only [place] at entry
    linarith
  have inner (i : Fin m) : s.val i.castSucc = t.val i.castSucc := by
    have successor := offset i.succ
    rw [offsetsSucc,offsetsSucc,offset] at successor
    exact add_left_cancel successor
  apply Subtype.ext
  funext j
  refine Fin.lastCases ?_ inner j
  have left := s.property.2
  have right := t.property.2
  rw [Fin.sum_univ_castSucc] at left right
  simp only [inner] at left
  linarith

lemma placeSurjective {x : Fin (m+1) → ℝ} (ordered : Ordered x) :
    ∃ s, place (∑ i, x i) s = x := by
  let gaps (i : Fin m) := x i.succ-x i.castSucc
  have telescope (j : Fin (m+1)) : Fin.partialSum gaps j = x j-x 0 := by
    induction j using Fin.induction with
    | zero => rw [Fin.partialSum_zero,sub_self]
    | succ i earlier =>
      rw [Fin.partialSum_succ,earlier]
      simp only [gaps]
      ring
  let s : Fin (m+1) → ℝ := Fin.snoc gaps (1-(x (Fin.last m)-x 0))
  have inner (i : Fin m) : s i.castSucc = gaps i := Fin.snoc_castSucc (α := fun _ => ℝ) _ _ i
  have outer : s (Fin.last m) = 1-(x (Fin.last m)-x 0) := Fin.snoc_last (α := fun _ => ℝ) _ _
  have member : s ∈ stdSimplex ℝ (Fin (m+1)) := by
    constructor
    · intro j
      refine Fin.lastCases ?_ (fun i => ?_) j
      · rw [outer]
        linarith [ordered.window]
      · rw [inner]
        exact sub_nonneg.mpr (ordered.monotone (Fin.castSucc_lt_succ).le)
    · rw [Fin.sum_univ_castSucc,outer]
      simp only [inner]
      rw [← partialLast,telescope]
      ring
  have offset (j) : offsets ⟨s,member⟩ j = x j-x 0 := by
    rw [← telescope j]
    exact congrArg (fun f : Fin m → ℝ => Fin.partialSum f j) (funext inner)
  refine ⟨⟨s,member⟩,funext fun j => ?_⟩
  simp only [place,offset,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  push_cast
  field_simp
  ring

def fiberMap (c : ℝ) (s : stdSimplex ℝ (Fin (m+1))) :
    ↥(product (m+1) ⁻¹' {Circle.exp (2*Real.pi*c)}) :=
  ⟨unordered (place c s),by
    rw [mem_preimage,productTurns,placeSum]
    rfl⟩

lemma continuousFiberMap (c : ℝ) : Continuous (fiberMap (m := m) c) :=
  ((isQuotientMap_quotient_mk' (s := symRel (m+1) (RealProjective 1))).continuous.comp
    (continuous_pi fun j => continuousTurn.comp ((continuous_apply j).comp (continuousPlace c)))).subtype_mk _

lemma fiberMapBijective (c : ℝ) : Function.Bijective (fiberMap (m := m) c) := by
  constructor
  · intro s t same
    exact placeInjective c (orderedUnique (placeOrdered c s) (placeOrdered c t)
      ((placeSum c s).trans (placeSum c t).symm) (congrArg Subtype.val same))
  · rintro ⟨p,value⟩
    obtain ⟨x,ordered,rfl,same⟩ := orderedExists p c value
    obtain ⟨s,equal⟩ := placeSurjective ordered
    exact ⟨s,Subtype.ext ((congrArg unordered equal).trans same)⟩

end SymmetricCircle

open SymmetricCircle in
-- The fibers are simplices of dimension `n - 1`, for positive `n`.
theorem p103_l26 (m : ℕ) : ∃ f : C(SymmetricPower (m+1) (RealProjective 1),Circle),
    Function.Surjective f ∧ ∀ z, Nonempty (stdSimplex ℝ (Fin (m+1)) ≃ₜ ↥(f ⁻¹' {z})) := by
  refine ⟨product (m+1),fun z => ⟨insertPhase 0 z,DFunLike.congr_fun (retract 0) z⟩,fun z => ?_⟩
  obtain ⟨c,rfl⟩ := angleOf z
  letI : T2Space (RealProjective 1) := projectivePhase.choose.symm.t2Space
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ (fiberMapBijective c)) (continuousFiberMap c)⟩
abbrev SymmetricPowerCircleFibers := @p103_l26

end Laures.ABasicCourseInTopology.Chapter05
