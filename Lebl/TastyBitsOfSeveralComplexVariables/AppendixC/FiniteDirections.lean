import Lebl.TastyBitsOfSeveralComplexVariables.AppendixC.ConsecutiveArcs
import Mathlib.SetTheory.Cardinal.Order

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.AppendixC.Curve
open Set Function

variable {n : ℕ} {M K : Set (R n)}
abbrev Node (n : ℕ) := R n × R n

def turn (x : Node n) : Node n := (x.1,-x.2)
@[simp] lemma turn_turn (x : Node n) : turn (turn x) = x := by simp [turn]

/-- Follow an unmarked arc and continue forward at the next mark. -/
def nextMark (M K : Set (R n)) (x y : Node n) := joins M K x (turn y)

variable {x y z : Node n}

lemma uniqueNext (h : nextMark M K x y) (g : nextMark M K x z) : y = z :=
  (show Involutive (turn (n := n)) from turn_turn).injective ((p218_l38_arcs M K).2 h g)

lemma turnNext (h : nextMark M K x y) : nextMark M K (turn y) (turn x) := by
  unfold nextMark
  rw [turn_turn]
  exact (p218_l38_arcs M K).1 h

lemma distinctNext (h : nextMark M K x y) : x.1 ≠ y.1 := by
  obtain ⟨A,rfl,last⟩ := h
  exact fun eq => A.endsDistinct (eq.trans (congrArg Prod.fst last).symm)

lemma nextNonzero (h : nextMark M K x y) : turn y ≠ y := by
  obtain ⟨A,_,last⟩ := h
  intro fixed
  have reflected : turn A.finish = A.finish := by rw [last,turn_turn,fixed]
  have e := congrArg Prod.snd reflected
  change - -direction A.c (A.path A.b) = -direction A.c (A.path A.b) at e
  rw [neg_neg] at e
  exact opposite A.c (A.within (right_mem_Icc.mpr A.lt.le)) e

/-- Count steps so that we can remove the first and last from a
hypothetical return to the starting mark in the opposite direction. -/
def chain (M K : Set (R n)) : ℕ → Node n → Node n → Prop
  | 0, x, y => x = y
  | k+1, x, y => ∃ z, nextMark M K x z ∧ chain M K k z y

lemma appendStep {k : ℕ} (h : chain M K k x y) (step : nextMark M K y z) :
    chain M K (k+1) x z := by
  induction k generalizing x with
  | zero =>
    rw [chain] at h
    subst x
    exact ⟨z,step,rfl⟩
  | succ k ih =>
    obtain ⟨w,first,tail⟩ := h
    exact ⟨w,first,ih tail⟩

lemma lastStep {k : ℕ} (h : chain M K (k+1) x y) :
    ∃ w, chain M K k x w ∧ nextMark M K w y := by
  induction k generalizing x with
  | zero =>
    obtain ⟨w,step,tail⟩ := h
    rw [chain] at tail
    subst w
    exact ⟨x,rfl,step⟩
  | succ k ih =>
    obtain ⟨z,first,tail⟩ := h
    obtain ⟨w,rest,last⟩ := ih tail
    exact ⟨w,⟨z,first,rest⟩,last⟩

lemma noReturn (k : ℕ) (nz : turn x ≠ x) : ¬ chain M K k x (turn x) := by
  induction k using Nat.strong_induction_on generalizing x with
  | h k ih =>
    intro path
    match k with
    | 0 => exact nz (Eq.symm path)
    | 1 =>
      obtain ⟨y,step,eq⟩ := path
      rw [chain] at eq
      have same := congrArg Prod.fst eq.symm
      exact distinctNext step same
    | k+2 =>
      obtain ⟨y,step,tail⟩ := path
      obtain ⟨z,middle,last⟩ := lastStep tail
      have returning := turnNext last
      rw [turn_turn] at returning
      have eq : z = turn y := by rw [uniqueNext step returning,turn_turn]
      rw [eq] at middle
      exact ih k (by omega) (nextNonzero step) middle

/-- A track consists of the directed marks ahead or behind. It is
unchanged when we advance one step, since at either end there is
at most one next direction. -/
def track (M K : Set (R n)) (x : Node n) : Set (Node n) :=
  {y | ∃ k, chain M K k x y ∨ chain M K k y x}

lemma trackNext (step : nextMark M K x y) : track M K x = track M K y := by
  ext z
  constructor
  · rintro ⟨k,forward|back⟩
    · cases k with
      | zero =>
        rw [chain] at forward
        subst z
        exact ⟨1,Or.inr ⟨y,step,rfl⟩⟩
      | succ k =>
        obtain ⟨w,first,tail⟩ := forward
        rw [uniqueNext first step] at tail
        exact ⟨k,Or.inl tail⟩
    exact ⟨k+1,Or.inr (appendStep back step)⟩
  rintro ⟨k,forward|back⟩
  · exact ⟨k+1,Or.inl ⟨y,step,forward⟩⟩
  cases k with
  | zero =>
    rw [chain] at back
    subst z
    exact ⟨1,Or.inl ⟨y,step,rfl⟩⟩
  | succ k =>
    obtain ⟨w,rest,last⟩ := lastStep back
    have rev := uniqueNext (turnNext last) (turnNext step)
    have eq : w = x := (show Involutive (turn (n := n)) from turn_turn).injective rev
    rw [eq] at rest
    exact ⟨k,Or.inr rest⟩

lemma trackDistinct (M K : Set (R n)) (nz : turn x ≠ x) :
    track M K x ≠ track M K (turn x) := by
  intro eq
  have mem : turn x ∈ track M K x := by
    rw [eq]
    exact ⟨0,Or.inl rfl⟩
  obtain ⟨k,forward|back⟩ := mem
  · exact noReturn k nz forward
  have ne : turn (turn x) ≠ turn x := by rw [turn_turn]; exact Ne.symm nz
  exact noReturn k ne (by rwa [turn_turn])

open Classical in
def preferred (u v : Set (Node n)) : Bool := decide (WellOrderingRel u v)

/-- Choose one of the two opposite tracks. The well-order is used
only to choose between distinct sets of marked directions. -/
def selected (M K : Set (R n)) (x : Node n) : Bool :=
  preferred (track M K x) (track M K (turn x))

lemma selectedTurn (M K : Set (R n)) (nz : turn x ≠ x) :
    selected M K (turn x) = !(selected M K x) := by
  classical
  have distinct := trackDistinct M K nz
  unfold selected
  rw [turn_turn]
  rcases trichotomous_of WellOrderingRel (track M K x) (track M K (turn x)) with h|h|h
  · simp [preferred,h,asymm_of WellOrderingRel h]
  · exact (distinct h).elim
  · simp [preferred,h,asymm_of WellOrderingRel h]

lemma selectedNext (step : nextMark M K x y) : selected M K x = selected M K y := by
  unfold selected
  simp only [trackNext step,trackNext (turnNext step)]

def node (c : Patch M 1) (t : ℝ) : Node n :=
  (c.φ (param t),direction c (c.φ (param t)))

lemma consecutive (A : Step M K) : selected M K (node A.c A.a) = selected M K (node A.c A.b) :=
  selectedNext (show nextMark M K (node A.c A.a) (node A.c A.b) from ⟨A,rfl,rfl⟩)

/-- Split a parameter interval at its interior marks until only
consecutive pairs remain. -/
lemma alongInterval (c : Patch M 1) (finite : K.Finite) (a b : ℝ)
    (lt : a < b) (valid : ∀ t ∈ Icc a b, param t ∈ source c)
    (first : c.φ (param a) ∈ K) (last : c.φ (param b) ∈ K) :
    selected M K (node c a) = selected M K (node c b) := by
  let marks (u v : ℝ) := {t ∈ Ioo u v | c.φ (param t) ∈ K}
  generalize count : (marks a b).ncard = m
  induction m using Nat.strong_induction_on generalizing a b with
  | h m ih =>
    have fin : (marks a b).Finite := by
      apply (finite.image (fun p => c.back p 0)).subset
      rintro t ⟨ht,mem⟩
      refine ⟨_,mem,?_⟩
      change c.back (c.φ (param t)) 0 = t
      rw [c.left (valid _ (Ioo_subset_Icc_self ht))]
      rfl
    by_cases inside : (marks a b).Nonempty
    · obtain ⟨t,ht,mem⟩ := inside
      have left : marks a t ⊂ marks a b := by
        refine ⟨fun s h => ⟨⟨h.1.1,h.1.2.trans ht.2⟩,h.2⟩,fun sub => ?_⟩
        exact lt_irrefl t (sub (show t ∈ marks a b from ⟨ht,mem⟩)).1.2
      have right : marks t b ⊂ marks a b := by
        refine ⟨fun s h => ⟨⟨ht.1.trans h.1.1,h.1.2⟩,h.2⟩,fun sub => ?_⟩
        exact lt_irrefl t (sub (show t ∈ marks a b from ⟨ht,mem⟩)).1.1
      have leftValue := ih _ ((ncard_lt_ncard left fin).trans_eq count) a t ht.1
        (fun s h => valid s ⟨h.1,h.2.trans ht.2.le⟩) first mem rfl
      have rightValue := ih _ ((ncard_lt_ncard right fin).trans_eq count) t b ht.2
        (fun s h => valid s ⟨ht.1.le.trans h.1,h.2⟩) mem last rfl
      exact leftValue.trans rightValue
    exact consecutive (M := M) (K := K)
      ⟨c,a,b,lt,valid,first,last,fun t ht mem => inside ⟨t,ht,mem⟩⟩

end Lebl.TastyBitsOfSeveralComplexVariables.AppendixC.Curve

namespace Lebl.TastyBitsOfSeveralComplexVariables.AppendixC
open Set Curve

/-- For every finite set of marks one can select exactly one of each
opposite pair of nonzero directions, consistently along every chart
interval between marks. No direction is prescribed at a component
until one of the two orders has been chosen. -/
theorem p218_l38_finite {n : ℕ} (M : Set (R n)) {K : Set (R n)} (finite : K.Finite) :
    ∃ choose : Node n → Bool,
      (∀ x, turn x ≠ x → choose (turn x) = !(choose x)) ∧
      ∀ (c : Patch M 1) (a b : ℝ), a < b →
        (∀ t ∈ Icc a b, param t ∈ source c) →
        c.φ (param a) ∈ K → c.φ (param b) ∈ K →
        choose (node c a) = choose (node c b) :=
  ⟨selected M K,fun _ h => selectedTurn M K h,fun c => alongInterval c finite⟩

abbrev FiniteCurveDirections := @p218_l38_finite

end Lebl.TastyBitsOfSeveralComplexVariables.AppendixC
