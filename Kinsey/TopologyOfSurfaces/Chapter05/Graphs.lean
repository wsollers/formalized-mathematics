import Kinsey.TopologyOfSurfaces.Chapter05.Forests
import Kinsey.TopologyOfSurfaces.Chapter01.Glyphs
import Mathlib.Topology.Connected.Clopen
import Mathlib.Data.Fintype.BigOperators

namespace Kinsey.TopologyOfSurfaces.Chapter05
open Chapter01 Drawing Drawing.Point

def definition_5_1 {I A : Type*} (X : I → Type*) [∀ i, TopologicalSpace (X i)]
    (a : I → A) := ∀ i j, Nonempty (X i ≃ₜ X j) → a i = a j
abbrev TopologicalInvariant := @definition_5_1

variable (G : Drawing)
def ports : Links (Fin G.vertices) (Fin G.strokes) := fun k b => G.attach (k,b)

def definition_5_2 := 0 < G.vertices ∧ PreconnectedSpace G.Point
abbrev Graph := definition_5_2

private def basin (p : Fin G.vertices → Prop) : Set G.Point
  | .node v => p v
  | .edge k _ => p (ports G k false)

private lemma basin_open {p : Fin G.vertices → Prop}
    (hp : ConstantOnEdges (ports G) Finset.univ p) : IsOpen (basin G p) := by
  change G.OpenDrawing _
  constructor
  · intro k
    by_cases h : p (ports G k false)
    · rw [show edge k ⁻¹' basin G p = Set.univ from Set.eq_univ_iff_forall.mpr fun _ => h]
      exact isOpen_univ
    · rw [show edge k ⁻¹' basin G p = ∅ from Set.eq_empty_of_forall_notMem fun _ => h]
      exact isOpen_empty
  · rintro ⟨k,b⟩ hb
    refine ⟨1,zero_lt_one,fun _ _ => ?_⟩
    change p (ports G k false)
    change p (ports G k b) at hb
    cases b
    · exact hb
    · exact (iff_of_eq (hp k (Finset.mem_univ k))).mpr hb

private lemma clopen_stroke {U : Set G.Point} (hu : IsClopen U)
    (k : Fin G.strokes) (b : Bool) (t : ℝ) :
    node (ports G k b) ∈ U ↔ edge k t ∈ U := by
  have go (W : Set G.Point) (h : IsClopen W) (hw : node (ports G k b) ∈ W) :
      edge k t ∈ W := by
    obtain ⟨r,_,hr⟩ := (show G.OpenDrawing W from h.2).2 (k,b) hw
    have hne : (edge k ⁻¹' W).Nonempty := by
      cases b
      · exact ⟨-r-1,hr (show -r-1 < -r by linarith)⟩
      · exact ⟨r+1,hr (show r < r+1 by linarith)⟩
    exact Set.eq_univ_iff_forall.mp ((h.preimage (edge_continuous k)).eq_univ hne) t
  exact ⟨go U hu,fun h => Classical.byContradiction fun hn => go Uᶜ hu.compl hn h⟩

theorem p097_l24_connected : Graph G ↔ Spans (ports G) Finset.univ := by
  constructor
  · rintro ⟨h,hc⟩
    refine ⟨⟨⟨0,h⟩⟩,fun x y p hp => ?_⟩
    have cl : IsClopen (basin G p) := by
      refine ⟨isOpen_compl_iff.mp ?_,basin_open G hp⟩
      rw [show (basin G p)ᶜ = basin G (fun v => ¬ p v) by ext z; cases z <;> rfl]
      exact basin_open G fun k hk => congrArg Not (hp k hk)
    change (node x ∈ basin G p) = (node y ∈ basin G p)
    rcases (preconnectedSpace_iff_clopen.mp hc) _ cl with h | h <;> simp [h]
  · rintro ⟨⟨v⟩,h⟩
    refine ⟨lt_of_le_of_lt (Nat.zero_le _) v.isLt, preconnectedSpace_iff_clopen.mpr ?_⟩
    intro U hu
    have hv (x y : Fin G.vertices) : node x ∈ U ↔ node y ∈ U :=
      iff_of_eq (h x y (fun z => node z ∈ U) fun k _ => propext
        ((clopen_stroke G hu k false 0).trans (clopen_stroke G hu k true 0).symm))
    have all (x : G.Point) : x ∈ U ↔ node v ∈ U := by
      cases x with
      | node z => exact hv z v
      | edge k t => exact (clopen_stroke G hu k false t).symm.trans (hv _ _)
    by_cases hm : node v ∈ U
    · exact Or.inr (Set.eq_univ_iff_forall.mpr fun x => (all x).mpr hm)
    exact Or.inl (Set.eq_empty_iff_forall_notMem.mpr fun x hx => hm ((all x).mp hx))
abbrev ConnectedDrawingIffEdgeConnected := p097_l24_connected

def p098_l03 (e : Fin G.strokes) := Redundant (ports G) Finset.univ e
abbrev EdgeOnCycle := p098_l03

def definition_5_3 := Graph G ∧ Forest (ports G) Finset.univ
abbrev Tree := definition_5_3

def definition_5_4 : ℤ := (G.vertices : ℤ) - G.strokes
abbrev GraphEuler := definition_5_4

theorem theorem_5_5 (h : Tree G) : GraphEuler G = 1 := by
  have := (spans_count _ ((p097_l24_connected G).mp h.1)).2 h.2
  simp only [Finset.card_univ,Fintype.card_fin] at this
  unfold GraphEuler definition_5_4
  omega
abbrev EulerOfTree := theorem_5_5

theorem p099_l13 (h : Tree G) (e : Fin G.strokes) :
    ∃ c : Fin G.vertices → Fin G.vertices,
      Components (ports G) (Finset.univ.erase e) c ∧ (Finset.univ.image c).card = 2 ∧
      c (ports G e false) ≠ c (ports G e true) ∧
      Forest (ports G) (Finset.univ.erase e) := by
  have hf : Forest (ports G) (Finset.univ.erase e) := by
    intro a _ hr
    apply h.2 a (Finset.mem_univ _)
    apply reach_mono _ _ hr
    exact fun j hj => Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hj).1,Finset.mem_univ _⟩
  obtain ⟨c,hc,_,ha⟩ := component_count (ports G) (Finset.univ.erase e)
  have eq := ha hf
  have hs := Finset.card_erase_add_one (Finset.mem_univ e)
  have he := theorem_5_5 G h
  unfold GraphEuler definition_5_4 at he
  simp only [Fintype.card_fin,Finset.card_univ] at eq hs
  exact ⟨c,hc,by omega,fun a => h.2 _ (Finset.mem_univ e) ((hc _ _).mp a),hf⟩
abbrev TreeEdgeSeparatesTwoComponents := p099_l13

def p100_l24_tree (t : Finset (Fin G.strokes)) := Spans (ports G) t ∧ Forest (ports G) t
abbrev SpanningTree := p100_l24_tree

def p100_l27 (n : ℕ) :=
  ∃ t, SpanningTree G t ∧ (Finset.univ \ t).card = n
abbrev IndependentCycleCount := p100_l27

theorem theorem_5_6 (h : Graph G) (n : ℕ) :
    IndependentCycleCount G n ↔ GraphEuler G = 1 - (n : ℤ) := by
  have count (t) (ht : SpanningTree G t) :
      GraphEuler G = 1 - ((Finset.univ \ t).card : ℤ) := by
    have a := (spans_count _ ht.1).2 ht.2
    have b := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ t)
    simp only [Finset.card_univ,Fintype.card_fin] at a b
    unfold GraphEuler definition_5_4
    omega
  constructor
  · rintro ⟨t,ht,rfl⟩
    exact count t ht
  · intro hn
    obtain ⟨t,_,hs,hf,_⟩ := p100_l24 _ ((p097_l24_connected G).mp h)
    have := count t ⟨hs,hf⟩
    exact ⟨t,⟨hs,hf⟩,by omega⟩
abbrev EulerDeterminesCycleRank := theorem_5_6

theorem p101_l02 (h : Graph G) : GraphEuler G = 1 ↔ Tree G := by
  constructor
  · intro he
    obtain ⟨t,ht,hn⟩ := (theorem_5_6 G h 0).mpr (by simpa using he)
    have eq : Finset.univ ⊆ t := Finset.sdiff_eq_empty_iff_subset.mp
      (Finset.card_eq_zero.mp hn)
    rw [Finset.eq_univ_of_forall (fun e => eq (Finset.mem_univ e))] at ht
    exact ⟨h,ht.2⟩
  exact theorem_5_5 G
abbrev TreeCriterionByEuler := p101_l02

theorem p102_l05 (v e n : ℕ) :
    ((v+n : ℕ) : ℤ) - (e+n : ℕ) = (v : ℤ) - e := by omega
abbrev SubdivisionCountUnchanged := p102_l05

end Kinsey.TopologyOfSurfaces.Chapter05
