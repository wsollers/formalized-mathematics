import Kinsey.TopologyOfSurfaces.Chapter01.Branches
import Mathlib.Data.Fintype.Prod
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith

noncomputable section
namespace Kinsey.TopologyOfSurfaces.Chapter01
open Set

/-- The two ends of each stroke are attached independently; loops are allowed. -/
structure Drawing where
  vertices : ℕ
  strokes : ℕ
  attach : Fin strokes × Bool → Fin vertices

namespace Drawing
variable (G : Drawing)

inductive Point
  | node : Fin G.vertices → Point
  | edge : Fin G.strokes → ℝ → Point

abbrev Ends (v : Fin G.vertices) := {i : Fin G.strokes × Bool // G.attach i = v}

private def tail (side : Bool) (r : ℝ) : Set ℝ :=
  if side then Ioi r else Iio (-r)

private lemma tail_mono (b : Bool) {r s : ℝ} (h : r ≤ s) : tail b s ⊆ tail b r := by
  cases b
  · exact Iio_subset_Iio (neg_le_neg h)
  · exact Ioi_subset_Ioi h

private lemma tail_meet (b : Bool) (r s : ℝ) :
    (tail b r ∩ tail b s).Nonempty := by
  obtain ⟨x, hx⟩ := exists_gt (max r s)
  obtain ⟨hr, hs⟩ := max_lt_iff.mp hx
  cases b
  · exact ⟨-x, neg_lt_neg hr, neg_lt_neg hs⟩
  · exact ⟨x, hr, hs⟩

open Point

/-- Each open edge is a copy of the real line. A neighborhood of an attached
vertex must contain a tail in each of its incident directions. -/
def OpenDrawing (U : Set G.Point) : Prop :=
  (∀ k, IsOpen (edge k ⁻¹' U)) ∧
    ∀ i, node (G.attach i) ∈ U → ∃ r : ℝ, 0 < r ∧ tail i.2 r ⊆ edge i.1 ⁻¹' U

instance : TopologicalSpace G.Point where
  IsOpen := G.OpenDrawing
  isOpen_univ := ⟨fun _ => isOpen_univ, fun _ _ => ⟨1, zero_lt_one, subset_univ _⟩⟩
  isOpen_inter U V hU hV := by
    refine ⟨fun k => (hU.1 k).inter (hV.1 k), ?_⟩
    intro i hi
    obtain ⟨r, hr, hu⟩ := hU.2 i hi.1
    obtain ⟨s, -, hv⟩ := hV.2 i hi.2
    exact ⟨max r s, hr.trans_le (le_max_left _ _), fun _ ht =>
      ⟨hu (tail_mono _ (le_max_left _ _) ht), hv (tail_mono _ (le_max_right _ _) ht)⟩⟩
  isOpen_sUnion S hS := by
    constructor
    · intro k
      apply isOpen_iff_forall_mem_open.mpr
      rintro t ⟨U, hU, ht⟩
      exact ⟨edge k ⁻¹' U, preimage_mono (subset_sUnion_of_mem hU), (hS U hU).1 k, ht⟩
    · rintro i ⟨U, hU, hi⟩
      obtain ⟨r, hr, h⟩ := (hS U hU).2 i hi
      exact ⟨r, hr, h.trans (preimage_mono (subset_sUnion_of_mem hU))⟩

variable {G}

lemma edge_continuous (k : Fin G.strokes) : Continuous (edge (G := G) k) :=
  continuous_def.mpr fun _ h => (show G.OpenDrawing _ from h).1 k

lemma edge_open (k : Fin G.strokes) {s : Set ℝ} (hs : IsOpen s) :
    IsOpen (edge (G := G) k '' s) := by
  change G.OpenDrawing _
  constructor
  · intro j
    by_cases h : j = k
    · subst j
      have he : edge (G := G) k ⁻¹' (edge k '' s) = s := by ext; simp
      rw [he]
      exact hs
    · have he : edge (G := G) j ⁻¹' (edge k '' s) = ∅ := by
        ext
        simp [Ne.symm h]
      rw [he]
      exact isOpen_empty
  · rintro i ⟨t, _, h⟩
    cases h

lemma at_node (v : Fin G.vertices) : BranchesAt (node (G := G) v) (G.Ends v) := by
  intro U hU hp
  change G.OpenDrawing U at hU
  have h (i : G.Ends v) : ∃ r : ℝ, 0 < r ∧ tail i.val.2 r ⊆ edge i.val.1 ⁻¹' U :=
    hU.2 i.val (by rw [i.property]; exact hp)
  choose r hr hs using h
  let a (i : G.Ends v) := edge (G := G) i.val.1 '' tail i.val.2 (r i)
  have ha (i : G.Ends v) : IsOpen (a i) := by
    apply edge_open
    unfold tail
    split
    · exact isOpen_Ioi
    · exact isOpen_Iio
  refine ⟨a, ⟨?_, ha, ?_, ?_, ?_, ?_⟩, fun i => image_subset_iff.mpr (hs i)⟩
  · change G.OpenDrawing _
    constructor
    · intro k
      have hpre : edge (G := G) k ⁻¹' insert (node v) (⋃ i, a i) =
          edge (G := G) k ⁻¹' (⋃ i, a i) := by ext; simp
      rw [hpre]
      exact (isOpen_iUnion ha).preimage (edge_continuous k)
    · intro i hi
      rcases hi with he | hi
      · let j : G.Ends v := ⟨i, Point.node.inj he⟩
        exact ⟨r j, hr j, fun t ht =>
          Or.inr (mem_iUnion_of_mem j (show edge i.1 t ∈ a j from ⟨t, ht, rfl⟩))⟩
      · obtain ⟨j, hj⟩ := mem_iUnion.mp hi
        obtain ⟨_, _, hj'⟩ := hj
        cases hj'
  · intro i
    have hc : IsPreconnected (tail i.val.2 (r i)) := by
      unfold tail
      split
      · exact isPreconnected_Ioi
      · exact isPreconnected_Iio
    exact hc.image _ (edge_continuous _).continuousOn
  · rintro i ⟨_, _, he⟩
    cases he
  · rintro i j _ ⟨t, ht, rfl⟩ ⟨u, hu, he⟩
    obtain ⟨hk, rfl⟩ := Point.edge.inj he
    apply Subtype.ext
    refine Prod.ext hk.symm ?_
    have hi := hr i
    have hj := hr j
    cases h₁ : i.val.2 <;> cases h₂ : j.val.2 <;>
      simp [tail, h₁, h₂] at ht hu ⊢ <;> linarith
  · intro i V hV hv
    change G.OpenDrawing V at hV
    obtain ⟨s, -, hs'⟩ := hV.2 i.val (by rw [i.property]; exact hv)
    obtain ⟨x, hx, hx'⟩ := tail_meet i.val.2 (r i) s
    exact ⟨_, ⟨x, hx, rfl⟩, hs' hx'⟩

lemma at_edge (k : Fin G.strokes) (t : ℝ) : BranchesAt (edge (G := G) k t) Bool := by
  intro U hU hp
  have small (V : Set G.Point) (hV : IsOpen V) (hv : edge k t ∈ V) :=
    mem_nhds_iff_exists_Ioo_subset.mp
      ((hV.preimage (edge_continuous k)).mem_nhds (show t ∈ edge k ⁻¹' V from hv))
  obtain ⟨l, u, ⟨hl, hu⟩, sub⟩ := small U hU hp
  let side (b : Bool) := if b then Ioo t u else Ioo l t
  let a (b : Bool) := edge (G := G) k '' side b
  refine ⟨a, ⟨?_, fun b => edge_open _ (by unfold side; split <;> exact isOpen_Ioo),
    ?_, ?_, ?_, ?_⟩, ?_⟩
  · have he : insert (edge k t) (⋃ b, a b) = edge k '' Ioo l u := by
      ext p
      constructor
      · rintro (rfl | hp')
        · exact ⟨t, ⟨hl, hu⟩, rfl⟩
        obtain ⟨b, hb⟩ := mem_iUnion.mp hp'
        obtain ⟨z, hz, rfl⟩ := hb
        refine ⟨z, ?_, rfl⟩
        cases b <;> simp [side] at hz ⊢ <;> constructor <;> linarith
      · rintro ⟨z, ⟨hz, hz'⟩, rfl⟩
        rcases lt_trichotomy z t with h | rfl | h
        · exact Or.inr (mem_iUnion_of_mem false (show edge k z ∈ a false from
            ⟨z, ⟨hz, h⟩, rfl⟩))
        · exact Or.inl rfl
        · exact Or.inr (mem_iUnion_of_mem true (show edge k z ∈ a true from
            ⟨z, ⟨h, hz'⟩, rfl⟩))
    rw [he]
    exact edge_open _ isOpen_Ioo
  · intro b
    have h : IsPreconnected (side b) := by unfold side; split <;> exact isPreconnected_Ioo
    exact h.image _ (edge_continuous _).continuousOn
  · rintro b ⟨z, hz, h⟩
    have : z = t := (Point.edge.inj h).2
    cases b <;> simp [side, this] at hz
  · rintro b c _ ⟨z, hz, rfl⟩ ⟨w, hw, h⟩
    have he := (Point.edge.inj h).2
    cases b <;> cases c <;> simp [side] at hz hw ⊢ <;> linarith
  · intro b V hV hv
    obtain ⟨l', u', ⟨hl', hu'⟩, hv'⟩ := small V hV hv
    cases b
    · obtain ⟨z, hz, ht⟩ := exists_between (max_lt hl hl')
      exact ⟨edge k z, ⟨z, ⟨(max_lt_iff.mp hz).1, ht⟩, rfl⟩,
        hv' ⟨(max_lt_iff.mp hz).2, ht.trans hu'⟩⟩
    · obtain ⟨z, ht, hz⟩ := exists_between (lt_min hu hu')
      exact ⟨edge k z, ⟨z, ⟨ht, (lt_min_iff.mp hz).1⟩, rfl⟩,
        hv' ⟨hl'.trans ht, (lt_min_iff.mp hz).2⟩⟩
  · intro b
    apply image_subset_iff.mpr
    intro z hz
    apply sub
    cases b <;> simp [side] at hz ⊢ <;> constructor <;> linarith

end Drawing
end Kinsey.TopologyOfSurfaces.Chapter01
