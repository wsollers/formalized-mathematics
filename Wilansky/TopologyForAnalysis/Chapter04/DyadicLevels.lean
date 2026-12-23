import Wilansky.TopologyForAnalysis.Chapter04.RealFunctions
import Mathlib.Algebra.Order.Floor.Ring

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter04
open Set Filter Topology
variable {X : Type*} [TopologicalSpace X]

def p075_l45 : Set ℝ :=
  {d | d ∈ Icc (0 : ℝ) 1 ∧ ∃ n k : ℕ, d = k / (2 : ℝ)^n}
abbrev DyadicLevels := p075_l45
theorem p075_l53 {a b : ℝ} (left : 0 ≤ a) (right : b ≤ 1) (gap : a < b) :
    ∃ d ∈ DyadicLevels, a < d ∧ d < b := by
  obtain ⟨n,small⟩ := exists_pow_lt_of_lt_one (sub_pos.2 gap) (by norm_num : (1:ℝ)/2 < 1)
  rw [div_pow,one_pow,div_lt_iff₀ (by positivity)] at small
  let k := ⌊a * 2^n⌋₊ + 1
  have above : a < (k : ℝ) / 2^n := by
    rw [lt_div_iff₀ (by positivity)]
    simpa [k] using Nat.lt_floor_add_one (a * 2^n)
  have below : (k : ℝ) / 2^n < b := by
    rw [div_lt_iff₀ (by positivity)]
    unfold k
    push_cast
    linarith [Nat.floor_le (by positivity : 0 ≤ a * 2^n)]
  exact ⟨_,⟨⟨left.trans above.le,below.le.trans right⟩,n,k,rfl⟩,above,below⟩
abbrev IntermediateDyadic := @p075_l53

-- First obtain a continuous separating coordinate, then pull back all
-- intermediate cuts at once. This realizes the nesting without recursion.
theorem p075_l54 [NormalSpace X] {A G : Set X} (closed : IsClosed A)
    (opened : IsOpen G) (inside : A ⊆ G) :
    ∃ levels : ℝ → Set X, levels 1 = G ∧
      (∀ d ∈ DyadicLevels, IsOpen (levels d) ∧ A ⊆ levels d) ∧
      ∀ a ∈ DyadicLevels, ∀ b ∈ DyadicLevels, a < b → closure (levels a) ⊆ levels b := by
  obtain ⟨f,zero,one,_⟩ := theorem_4_2_11 closed opened.isClosed_compl
    (disjoint_left.2 fun _ member outside => outside (inside member))
  let levels (d : ℝ) := if d = 1 then G else {x | f x < (d+1)/3}
  refine ⟨levels,if_pos rfl,?_,?_⟩
  · intro d member
    unfold levels
    split
    · exact ⟨opened,inside⟩
    · refine ⟨problem_4_2_5_a f.continuous _,fun x belongs => ?_⟩
      change f x < (d+1)/3
      have atZero : f x = 0 := zero belongs
      linarith [member.1.1]
  · intro a first b second less
    have strict := less.trans_le second.1.2
    have bound : closure (levels a) ⊆ {x | f x ≤ (a+1)/3} := by
      apply closure_minimal _ (problem_4_2_5_d f.continuous _)
      unfold levels
      rw [if_neg strict.ne]
      intro x belowCut
      change f x < (a+1)/3 at belowCut
      exact belowCut.le
    intro x member
    have small : f x ≤ (a+1)/3 := bound member
    unfold levels
    split
    · by_contra outside
      have atOne : f x = 1 := one outside
      linarith
    · change f x < (b+1)/3; linarith
abbrev NestedDyadicNeighborhoods := @p075_l54

open Classical in
def p076_l04 (levels : ℝ → Set X) (x : X) :=
  if x ∈ levels 1 then sInf {d ∈ DyadicLevels | x ∈ levels d} else 1
abbrev DyadicEntryValue := @p076_l04

theorem p076_l05 {levels : ℝ → Set X}
    (nested : ∀ a ∈ DyadicLevels, ∀ b ∈ DyadicLevels, a < b → closure (levels a) ⊆ levels b)
    (x : X) : DyadicEntryValue levels x ∈ Icc (0:ℝ) 1 ∧
      ∀ d ∈ DyadicLevels, (DyadicEntryValue levels x < d → x ∈ levels d) ∧
        (d < DyadicEntryValue levels x → x ∉ closure (levels d)) := by
  have last : (1 : ℝ) ∈ DyadicLevels := ⟨⟨zero_le_one,le_rfl⟩,0,1,by norm_num⟩
  let cuts := {d ∈ DyadicLevels | x ∈ levels d}
  have bounded : BddBelow cuts := ⟨0,fun _ member => member.1.1.1⟩
  have upper (d : ℝ) (member : d ∈ DyadicLevels) (inside : x ∈ levels d) :
      DyadicEntryValue levels x ≤ d := by
    rcases member.1.2.eq_or_lt with rfl | before
    · unfold DyadicEntryValue p076_l04
      rw [if_pos inside]
      exact csInf_le bounded ⟨last,inside⟩
    · unfold DyadicEntryValue p076_l04
      rw [if_pos (nested d member 1 last before (subset_closure inside))]
      exact csInf_le bounded ⟨member,inside⟩
  have bounds : DyadicEntryValue levels x ∈ Icc (0:ℝ) 1 := by
    by_cases inside : x ∈ levels 1
    · refine ⟨?_,upper 1 last inside⟩
      unfold DyadicEntryValue p076_l04
      rw [if_pos inside]
      exact le_csInf (show cuts.Nonempty from ⟨1,last,inside⟩) fun _ member => member.1.1.1
    · simp [DyadicEntryValue,p076_l04,inside]
  refine ⟨bounds,fun d member => ⟨fun above => ?_,fun below adherent => ?_⟩⟩
  · unfold DyadicEntryValue p076_l04 at above
    split at above
    next inside =>
      obtain ⟨a,⟨first,belongs⟩,before⟩ := exists_lt_of_csInf_lt
        (show cuts.Nonempty from ⟨1,last,inside⟩) above
      exact nested a first d member before (subset_closure belongs)
    next => exact (member.1.2.not_gt above).elim
  · obtain ⟨b,second,later,earlier⟩ := p075_l53 member.1.1 bounds.2 below
    exact earlier.not_ge (upper b second (nested d member b second later adherent))
abbrev DyadicEntryThresholds := @p076_l05
theorem p076_l07 {levels : ℝ → Set X} {x : X} (inside : x ∈ levels 0)
    (nested : ∀ a ∈ DyadicLevels, ∀ b ∈ DyadicLevels, a < b → closure (levels a) ⊆ levels b) :
    DyadicEntryValue levels x = 0 := by
  obtain ⟨bounds,thresholds⟩ := p076_l05 nested x
  exact le_antisymm (le_of_not_gt fun positive =>
    (thresholds 0 ⟨⟨le_rfl,zero_le_one⟩,0,0,by norm_num⟩).2 positive (subset_closure inside)) bounds.1
abbrev InnermostLevelValue := @p076_l07
theorem p076_l10 {levels : ℝ → Set X} (opened : ∀ d ∈ DyadicLevels, IsOpen (levels d))
    (nested : ∀ a ∈ DyadicLevels, ∀ b ∈ DyadicLevels, a < b → closure (levels a) ⊆ levels b)
    {D : Type*} [Preorder D] [IsDirectedOrder D] [Nonempty D] {net : D → X} {x : X}
    (limit : Tendsto net atTop (𝓝 x)) {ε : ℝ} (positive : 0 < ε) :
    (∀ᶠ i in atTop, DyadicEntryValue levels (net i) < DyadicEntryValue levels x + ε) ∧
    (∀ᶠ i in atTop, DyadicEntryValue levels x - ε < DyadicEntryValue levels (net i)) := by
  let f := DyadicEntryValue levels
  obtain ⟨bounds,thresholds⟩ := p076_l05 nested x
  constructor
  · by_cases small : f x + ε ≤ 1
    · obtain ⟨d,member,above,below⟩ := p075_l53 bounds.1 small (lt_add_of_pos_right _ positive)
      filter_upwards [limit ((opened d member).mem_nhds ((thresholds d member).1 above))] with i inside
      exact lt_of_le_of_lt (le_of_not_gt fun earlier =>
        ((p076_l05 nested (net i)).2 d member).2 earlier (subset_closure inside)) below
    · exact Eventually.of_forall fun i => ((p076_l05 nested (net i)).1.2).trans_lt (lt_of_not_ge small)
  · by_cases large : 0 ≤ f x - ε
    · obtain ⟨d,member,above,below⟩ := p075_l53 large bounds.2 (sub_lt_self _ positive)
      filter_upwards [limit (isClosed_closure.isOpen_compl.mem_nhds ((thresholds d member).2 below))]
        with i outside
      exact above.trans_le (le_of_not_gt fun earlier =>
        outside (subset_closure (((p076_l05 nested (net i)).2 d member).1 earlier)))
    · exact Eventually.of_forall fun i => (lt_of_not_ge large).trans_le (p076_l05 nested (net i)).1.1
abbrev DyadicEntryNetBounds := @p076_l10

theorem p076_l29 {levels : ℝ → Set X} (opened : ∀ d ∈ DyadicLevels, IsOpen (levels d))
    (nested : ∀ a ∈ DyadicLevels, ∀ b ∈ DyadicLevels, a < b → closure (levels a) ⊆ levels b) :
    Continuous (DyadicEntryValue levels) := by
  apply continuous_iff_continuousAt.2
  intro x
  apply theorem_4_2_2.1.mpr
  apply theorem_4_2_2.2.mpr
  intro D order directed inhabited net limit
  apply Metric.tendsto_nhds.2
  intro ε positive
  obtain ⟨upper,lower⟩ := p076_l10 opened nested limit positive
  filter_upwards [upper,lower] with i below above
  rw [Function.comp_apply,Real.dist_eq,abs_lt]
  constructor <;> linarith
abbrev DyadicEntryContinuous := @p076_l29

end Wilansky.TopologyForAnalysis.Chapter04
