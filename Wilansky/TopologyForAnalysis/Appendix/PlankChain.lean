import Wilansky.TopologyForAnalysis.Chapter14.PlankEdges

/-! A chain of Tychonoff planks indexed by the integers, with a point added at
each end. Consecutive planks share alternately their top and right edges. An
interior point of a plank has an even index, a top edge point has index 1 mod 4,
and a right edge point has index 3 mod 4. -/

noncomputable section
namespace Wilansky.TopologyForAnalysis.Appendix
open Set Filter Topology TopologicalSpace OnePoint Chapter04 Chapter07 Chapter08 Chapter14
local notation "W" => CountableOrdinals
local instance : LocallyCompactSpace W := p339_l50.1
local instance : NoncompactSpace W := not_compactSpace_iff.mp p339_l50.2.2

namespace PlankChain

def Near (i j : ℤ) : Prop := j = i ∨ (i % 2 = 1 ∧ (j = i + 1 ∨ j = i - 1))

def Fits (i : ℤ) (p : Plank) : Prop :=
  (p.val.1 = ∞ → i % 4 = 1) ∧ (p.val.2 = ∞ → i % 4 = 3) ∧
    (p.val.1 ≠ ∞ → p.val.2 ≠ ∞ → i % 2 = 0)

inductive Chain : Type 1
  | lo | hi
  | mid (i : ℤ) (p : Plank) (fits : Fits i p)
open Chain

def Opened (U : Set Chain) : Prop :=
  (∀ i p h, mid i p h ∈ U → ∀ᶠ q in 𝓝 p, ∀ j k, Near i j → mid j q k ∈ U) ∧
  (hi ∈ U → ∃ n : ℤ, ∀ i p h, n ≤ i → mid i p h ∈ U) ∧
  (lo ∈ U → ∃ n : ℤ, ∀ i p h, i ≤ n → mid i p h ∈ U)

instance : TopologicalSpace Chain where
  IsOpen := Opened
  isOpen_univ := ⟨fun _ _ _ _ => by simp, fun _ => ⟨0, by simp⟩, fun _ => ⟨0, by simp⟩⟩
  isOpen_inter U V hU hV := by
    refine ⟨fun i p h hit => ?_, fun hit => ?_, fun hit => ?_⟩
    · filter_upwards [hU.1 i p h hit.1, hV.1 i p h hit.2] with q a b j k near
      exact ⟨a j k near, b j k near⟩
    · obtain ⟨m, a⟩ := hU.2.1 hit.1
      obtain ⟨n, b⟩ := hV.2.1 hit.2
      exact ⟨max m n, fun i p h le => ⟨a i p h (by omega), b i p h (by omega)⟩⟩
    · obtain ⟨m, a⟩ := hU.2.2 hit.1
      obtain ⟨n, b⟩ := hV.2.2 hit.2
      exact ⟨min m n, fun i p h le => ⟨a i p h (by omega), b i p h (by omega)⟩⟩
  isOpen_sUnion S hS := by
    refine ⟨fun i p h ⟨U, inS, hit⟩ => ?_, fun ⟨U, inS, hit⟩ => ?_, fun ⟨U, inS, hit⟩ => ?_⟩
    · filter_upwards [(hS U inS).1 i p h hit] with q a j k near
      exact ⟨U, inS, a j k near⟩
    · obtain ⟨n, a⟩ := (hS U inS).2.1 hit
      exact ⟨n, fun i p h le => ⟨U, inS, a i p h le⟩⟩
    · obtain ⟨n, a⟩ := (hS U inS).2.2 hit
      exact ⟨n, fun i p h le => ⟨U, inS, a i p h le⟩⟩

theorem opened {U : Set Chain} : IsOpen U ↔ Opened U := Iff.rfl

theorem topClosed : IsClosed {p : Plank | p.val.1 = ∞} := problem_14_6_201.1
theorem rightClosed : IsClosed {p : Plank | p.val.2 = ∞} := problem_14_6_2.1

theorem notBoth (p : Plank) (a : p.val.1 = ∞) (b : p.val.2 = ∞) : False :=
  p.property (Prod.ext a b)

theorem fitsCases {i : ℤ} {p : Plank} (h : Fits i p) :
    (p.val.1 = ∞ ∧ p.val.2 ≠ ∞ ∧ i % 4 = 1) ∨ (p.val.1 ≠ ∞ ∧ p.val.2 = ∞ ∧ i % 4 = 3) ∨
      (p.val.1 ≠ ∞ ∧ p.val.2 ≠ ∞ ∧ i % 2 = 0) := by
  by_cases a : p.val.1 = ∞
  · exact .inl ⟨a, notBoth p a, h.1 a⟩
  by_cases b : p.val.2 = ∞
  · exact .inr (.inl ⟨a, b, h.2.1 b⟩)
  exact .inr (.inr ⟨a, b, h.2.2 a b⟩)

def box (i : ℤ) (C : Set Plank) : Set Chain := {x | ∃ j p h, x = mid j p h ∧ Near i j ∧ p ∈ C}

theorem mem_box {i j : ℤ} {C : Set Plank} {p : Plank} {h : Fits j p} :
    mid j p h ∈ box i C ↔ Near i j ∧ p ∈ C := by
  constructor
  · rintro ⟨_, _, _, same, rest⟩
    cases same
    exact rest
  exact fun rest => ⟨j, p, h, rfl, rest⟩

theorem boxOpen (i : ℤ) {O : Set Plank} (o : IsOpen O) : IsOpen (box i O) := by
  refine ⟨fun j p h hit => ?_, fun hit => ?_, fun hit => ?_⟩
  · obtain ⟨near, inside⟩ := mem_box.mp hit
    filter_upwards [o.mem_nhds inside] with q inO k hk next
    refine mem_box.mpr ⟨?_, inO⟩
    unfold Near at *
    omega
  all_goals
    obtain ⟨_, _, _, same, _⟩ := hit
    cases same

def above (n : ℤ) : Set Chain := {x | x = hi ∨ ∃ j p h, x = mid j p h ∧ n ≤ j}
def below (n : ℤ) : Set Chain := {x | x = lo ∨ ∃ j p h, x = mid j p h ∧ j ≤ n}

@[simp] theorem mid_above {n j : ℤ} {p : Plank} {h : Fits j p} : mid j p h ∈ above n ↔ n ≤ j := by
  constructor
  · rintro (same | ⟨_, _, _, same, rest⟩) <;> cases same
    exact rest
  exact fun rest => .inr ⟨j, p, h, rfl, rest⟩
@[simp] theorem mid_below {n j : ℤ} {p : Plank} {h : Fits j p} : mid j p h ∈ below n ↔ j ≤ n := by
  constructor
  · rintro (same | ⟨_, _, _, same, rest⟩) <;> cases same
    exact rest
  exact fun rest => .inr ⟨j, p, h, rfl, rest⟩
@[simp] theorem hi_above (n : ℤ) : hi ∈ above n := .inl rfl
@[simp] theorem lo_below (n : ℤ) : lo ∈ below n := .inl rfl
@[simp] theorem lo_above (n : ℤ) : lo ∉ above n := by rintro (h | ⟨_, _, _, h, _⟩) <;> cases h
@[simp] theorem hi_below (n : ℤ) : hi ∉ below n := by rintro (h | ⟨_, _, _, h, _⟩) <;> cases h

theorem aboveOpen {n : ℤ} (even : n % 2 = 0) : IsOpen (above n) := by
  refine ⟨fun i p h hit => .of_forall fun q j k near => ?_, fun _ => ⟨n, by simp⟩, by simp⟩
  simp only [mid_above, Near] at *
  omega
theorem belowOpen {n : ℤ} (even : n % 2 = 0) : IsOpen (below n) := by
  refine ⟨fun i p h hit => .of_forall fun q j k near => ?_, by simp, fun _ => ⟨n, by simp⟩⟩
  simp only [mid_below, Near] at *
  omega
theorem aboveClosed {n : ℤ} (odd : n % 2 = 1) : IsClosed (above n) := by
  refine ⟨⟨fun i p h hit => .of_forall fun q j k near => ?_, by simp, fun _ =>
    ⟨n - 1, fun i p h le => ?_⟩⟩⟩ <;> simp only [mem_compl_iff, mid_above, Near] at * <;> omega
theorem belowClosed {n : ℤ} (odd : n % 2 = 1) : IsClosed (below n) := by
  refine ⟨⟨fun i p h hit => .of_forall fun q j k near => ?_, fun _ =>
    ⟨n + 1, fun i p h le => ?_⟩, by simp⟩⟩ <;>
    simp only [mem_compl_iff, mid_below, Near] at * <;> omega

theorem boxClosed (i : ℤ) {C : Set Plank} (closed : IsClosed C)
    (top : i % 4 ≠ 1 → ∀ p ∈ C, p.val.1 ≠ ∞) (right : i % 4 ≠ 3 → ∀ p ∈ C, p.val.2 ≠ ∞) :
    IsClosed (box i C) := by
  refine ⟨⟨fun j p h miss => ?_, fun _ => ⟨i + 2, fun j p h le => ?_⟩, fun _ =>
    ⟨i - 2, fun j p h le => ?_⟩⟩⟩
  · by_cases inside : p ∈ C
    · refine .of_forall fun q k hk near hit => miss (mem_box.mpr ⟨?_, inside⟩)
      have other := (mem_box.mp hit).1
      have a := fun w => top w p inside
      have b := fun w => right w p inside
      unfold Near at *
      rcases fitsCases h with ⟨t, r, m⟩ | ⟨t, r, m⟩ | ⟨t, r, m⟩
      · have : i % 4 = 1 := by_contra fun w => a w t
        omega
      · have : i % 4 = 3 := by_contra fun w => b w r
        omega
      · omega
    · filter_upwards [closed.isOpen_compl.mem_nhds inside] with q out k hk _ hit
      exact out (mem_box.mp hit).2
  all_goals
    intro hit
    have := (mem_box.mp hit).1
    unfold Near at this
    omega

instance : T1Space Chain := ⟨fun x => by
  refine ⟨⟨fun i p h miss => ?_, fun _ => ?_, fun _ => ?_⟩⟩
  · cases x with
    | lo => exact .of_forall fun _ _ _ _ same => by cases same
    | hi => exact .of_forall fun _ _ _ _ same => by cases same
    | mid j q k =>
      by_cases same : p = q
      · subst q
        refine .of_forall fun r l hl near eq => miss ?_
        cases eq
        have : i = j := by
          unfold Near at near
          rcases fitsCases h with ⟨t, r, m⟩ | ⟨t, r, m⟩ | ⟨t, r, m⟩ <;>
          rcases fitsCases k with ⟨t', r', m'⟩ | ⟨t', r', m'⟩ | ⟨t', r', m'⟩ <;>
          first | omega | exact absurd t t' | exact absurd t' t | exact absurd r r'
        subst j
        rfl
      · filter_upwards [isOpen_compl_singleton.mem_nhds same] with r away l hl _ eq
        cases eq
        exact away rfl
  · cases x with
    | lo => exact ⟨0, fun _ _ _ _ same => by cases same⟩
    | hi => exact ⟨0, fun _ _ _ _ same => by cases same⟩
    | mid j q k => exact ⟨j + 1, fun _ _ _ le same => by cases same; omega⟩
  · cases x with
    | lo => exact ⟨0, fun _ _ _ _ same => by cases same⟩
    | hi => exact ⟨0, fun _ _ _ _ same => by cases same⟩
    | mid j q k => exact ⟨j - 1, fun _ _ _ le same => by cases same; omega⟩⟩

instance : RegularSpace Chain := .of_exists_mem_nhds_isClosed_subset fun x S near => by
  obtain ⟨U, inside, o, hit⟩ := mem_nhds_iff.mp near
  cases x with
  | lo =>
    obtain ⟨n, tail⟩ := o.2.2 hit
    refine ⟨below (-2 * |n| - 1), mem_of_superset
      ((belowOpen (n := -2 * |n| - 2) (by omega)).mem_nhds (lo_below _)) ?_,
      belowClosed (by omega), Subset.trans ?_ inside⟩
    · rintro _ (rfl | ⟨j, p, h, rfl, le⟩)
      · simp
      · simp only [mid_below]; omega
    · rintro _ (rfl | ⟨j, p, h, rfl, le⟩)
      · exact hit
      · exact tail j p h (by have := neg_abs_le n; have := abs_nonneg n; omega)
  | hi =>
    obtain ⟨n, tail⟩ := o.2.1 hit
    refine ⟨above (2 * |n| + 1), mem_of_superset
      ((aboveOpen (n := 2 * |n| + 2) (by omega)).mem_nhds (hi_above _)) ?_,
      aboveClosed (by omega), Subset.trans ?_ inside⟩
    · rintro _ (rfl | ⟨j, p, h, rfl, le⟩)
      · simp
      · simp only [mid_above]; omega
    · rintro _ (rfl | ⟨j, p, h, rfl, le⟩)
      · exact hit
      · exact tail j p h (by have := le_abs_self n; have := abs_nonneg n; omega)
  | mid i p h =>
    have a : ∀ᶠ q in 𝓝 p, i % 4 ≠ 1 → q.val.1 ≠ ∞ := by
      by_cases m : i % 4 = 1
      · exact .of_forall fun _ w => (w m).elim
      · filter_upwards [topClosed.isOpen_compl.mem_nhds fun w => m (h.1 w)] with q w _ using w
    have b : ∀ᶠ q in 𝓝 p, i % 4 ≠ 3 → q.val.2 ≠ ∞ := by
      by_cases m : i % 4 = 3
      · exact .of_forall fun _ w => (w m).elim
      · filter_upwards [rightClosed.isOpen_compl.mem_nhds fun w => m (h.2.1 w)] with q w _ using w
    obtain ⟨C, around, closed, small⟩ :=
      exists_mem_nhds_isClosed_subset (o.1 i p h hit |>.and (a.and b))
    refine ⟨box i C, mem_of_superset ((boxOpen i isOpen_interior).mem_nhds
      (mem_box.mpr ⟨.inl rfl, mem_interior_iff_mem_nhds.mpr around⟩)) ?_,
      boxClosed i closed (fun w q inC => (small inC).2.1 w) (fun w q inC => (small inC).2.2 w),
      Subset.trans ?_ inside⟩
    · rintro _ ⟨j, q, k, rfl, rest, inC⟩
      exact mem_box.mpr ⟨rest, interior_subset inC⟩
    · rintro _ ⟨j, q, k, rfl, rest, inC⟩
      exact (small inC).1 j k rest

instance : T3Space Chain where

open Classical in
def index (k : ℤ) (p : Plank) : ℤ :=
  if p.val.1 = ∞ then (if k % 2 = 0 then 2 * k + 1 else 2 * k - 1)
  else if p.val.2 = ∞ then (if k % 2 = 0 then 2 * k - 1 else 2 * k + 1)
  else 2 * k

theorem indexFits (k : ℤ) (p : Plank) : Fits (index k p) p := by
  refine ⟨fun a => ?_, fun b => ?_, fun a b => ?_⟩
  · simp only [index, a, if_true]; split <;> omega
  · simp only [index, b, if_true, if_neg fun a => notBoth p a b]; split <;> omega
  · simp only [index, a, b, if_false]; omega

def leaf (k : ℤ) (p : Plank) : Chain := mid (index k p) p (indexFits k p)

theorem indexRange (k : ℤ) (p : Plank) : 2 * k - 1 ≤ index k p ∧ index k p ≤ 2 * k + 1 := by
  unfold index; split_ifs <;> omega

theorem leafContinuous (k : ℤ) : Continuous (leaf k) := by
  refine continuous_def.mpr fun U o => isOpen_iff_mem_nhds.mpr fun p hit => ?_
  have a : ∀ᶠ q in 𝓝 p, p.val.1 ≠ ∞ → q.val.1 ≠ ∞ := by
    by_cases m : p.val.1 = ∞
    · exact .of_forall fun _ w => (w m).elim
    · filter_upwards [topClosed.isOpen_compl.mem_nhds m] with q w _ using w
  have b : ∀ᶠ q in 𝓝 p, p.val.2 ≠ ∞ → q.val.2 ≠ ∞ := by
    by_cases m : p.val.2 = ∞
    · exact .of_forall fun _ w => (w m).elim
    · filter_upwards [rightClosed.isOpen_compl.mem_nhds m] with q w _ using w
  filter_upwards [o.1 _ _ _ hit, a, b] with q near a b
  refine near _ _ ?_
  have := notBoth p
  unfold Near index
  split_ifs <;> first | omega | (exfalso; tauto)

theorem covered (i : ℤ) (p : Plank) (h : Fits i p) : mid i p h = leaf (i / 2) p := by
  have : i = index (i / 2) p := by
    unfold index
    rcases fitsCases h with ⟨t, r, m⟩ | ⟨t, r, m⟩ | ⟨t, r, m⟩ <;> simp only [t, r, if_true, if_false]
    · rw [if_pos (by omega)]; omega
    · rw [if_neg (by omega)]; omega
    · omega
  unfold leaf
  congr

def top (k : ℤ) (a : W) : Chain := leaf k (atHeight a ∞)
def right (k : ℤ) (n : ℕ) : Chain := leaf k (rim n)

theorem topShared {k : ℤ} (even : k % 2 = 0) : top k = top (k + 1) := by
  funext a
  have : index k (atHeight a ∞) = index (k + 1) (atHeight a ∞) := by
    simp only [index, atHeight, if_true, even, if_neg (show ¬ (k + 1) % 2 = 0 by omega)]
    omega
  unfold top leaf
  congr
theorem rightShared {k : ℤ} (odd : k % 2 = 1) : right k = right (k + 1) := by
  funext n
  have : index k (rim n) = index (k + 1) (rim n) := by
    simp only [index, rim, OnePoint.coe_ne_infty, if_true, if_false,
      if_neg (show ¬ k % 2 = 0 by omega), if_pos (show (k + 1) % 2 = 0 by omega)]
    omega
  unfold right leaf
  congr

end PlankChain
end Wilansky.TopologyForAnalysis.Appendix
