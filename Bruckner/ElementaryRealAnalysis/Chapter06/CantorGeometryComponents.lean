import Bruckner.ElementaryRealAnalysis.Chapter04.Components
import Mathlib.Topology.Perfect

/-! ## §6.5 — Perfect sets and touching components (PDF 385, 388)

The book requires nonemptiness in addition to Mathlib's `Perfect`. We use the
frontier of an open interval for its finite endpoints: this handles rays and
the whole line as well as bounded intervals.
-/

namespace Bruckner.ElementaryRealAnalysis.Chapter06

open Set Chapter04

abbrev p385_l07 (E : Set ℝ) := E.Nonempty ∧ Perfect E

abbrev NonemptyPerfect := p385_l07

namespace CantorGeometryProof

theorem boundary_outside {G I : Set ℝ} (hG : IsOpen G) (hI : I ∈ ComponentIntervals G) :
    frontier I ⊆ Gᶜ := by
  obtain ⟨y, hy, rfl⟩ := hI
  rw [(p253_l12 hG hy).1.2.1.frontier_eq]
  intro x hx hxG
  rcases p253_l19 hy hxG with he | hd
  · exact hx.2 (he.symm ▸ mem_connectedComponentIn hxG)
  · exact disjoint_left.mp (hd.closure_left (p253_l12 hG hxG).1.2.1)
      hx.1 (mem_connectedComponentIn hxG)

private theorem adjacent {I : Set ℝ} (hne : I.Nonempty) (ho : IsOpen I)
    (hc : I.OrdConnected) {x : ℝ} (hx : x ∈ frontier I) :
    (∃ a < x, Ioo a x ⊆ I) ∨ (∃ b > x, Ioo x b ⊆ I) := by
  rw [ho.frontier_eq] at hx
  obtain ⟨y, hy⟩ := hne
  rcases lt_trichotomy y x with h | rfl | h
  · left
    refine ⟨y, h, ?_⟩
    intro z hz
    obtain ⟨t, ht, htI⟩ := mem_closure_iff.mp hx.1 (Ioi z) isOpen_Ioi hz.2
    exact hc.out hy htI ⟨hz.1.le, le_of_lt ht⟩
  · exact (hx.2 hy).elim
  · right
    refine ⟨y, h, ?_⟩
    intro z hz
    obtain ⟨t, ht, htI⟩ := mem_closure_iff.mp hx.1 (Iio z) isOpen_Iio hz.1
    exact hc.out htI hy ⟨le_of_lt ht, hz.2.le⟩

private theorem no_two_sides {G : Set ℝ} (h : Preperfect Gᶜ) {x : ℝ} (hx : x ∈ Gᶜ)
    {a b : ℝ} (ha : a < x) (hb : x < b) (hl : Ioo a x ⊆ G) (hr : Ioo x b ⊆ G) :
    False := by
  obtain ⟨y, ⟨hy, hyG⟩, hne⟩ :=
    preperfect_iff_nhds.mp h x hx _ (Ioo_mem_nhds ha hb)
  rcases hne.lt_or_gt with hlt | hgt
  · exact hyG (hl ⟨hy.1, hlt⟩)
  · exact hyG (hr ⟨hgt, hy.2⟩)

/-- Density is not needed for the local criterion. -/
theorem separate_iff {G : Set ℝ} (hG : IsOpen G) :
    Perfect Gᶜ ↔ (ComponentIntervals G).Pairwise (fun I J => Disjoint (frontier I) (frontier J)) := by
  constructor
  · rintro h I hI J hJ hne
    refine disjoint_left.mpr fun x hx hy => ?_
    have hxG := boundary_outside hG hI hx
    obtain ⟨u, hu, rfl⟩ := hI
    obtain ⟨v, hv, rfl⟩ := hJ
    have hd := (p253_l19 hu hv).resolve_left hne
    obtain ⟨hui, hoi, hci, hsi⟩ := (p253_l12 hG hu).1
    obtain ⟨hvj, hoj, hcj, hsj⟩ := (p253_l12 hG hv).1
    rcases adjacent ⟨u, hui⟩ hoi hci hx with ⟨a, ha, hla⟩ | ⟨a, ha, hra⟩ <;>
      rcases adjacent ⟨v, hvj⟩ hoj hcj hy with ⟨b, hb, hlb⟩ | ⟨b, hb, hrb⟩
    · obtain ⟨t, ht, htx⟩ := exists_between (max_lt ha hb)
      exact disjoint_left.mp hd (hla ⟨(le_max_left _ _).trans_lt ht, htx⟩)
        (hlb ⟨(le_max_right _ _).trans_lt ht, htx⟩)
    · exact no_two_sides h.acc hxG ha hb (hla.trans hsi) (hrb.trans hsj)
    · exact no_two_sides h.acc hxG hb ha (hlb.trans hsj) (hra.trans hsi)
    · obtain ⟨t, hxt, ht⟩ := exists_between (lt_min ha hb)
      exact disjoint_left.mp hd (hra ⟨hxt, ht.trans_le (min_le_left _ _)⟩)
        (hrb ⟨hxt, ht.trans_le (min_le_right _ _)⟩)
  · intro h
    refine ⟨hG.isClosed_compl, preperfect_iff_subset_derivedSet.mpr ?_⟩
    intro x hx
    by_contra hnot
    obtain ⟨c, hc, he⟩ := (definition_4_3 Gᶜ x).mp ⟨hx, hnot⟩
    have inside {y : ℝ} (hy : y ∈ Ioo (x - c) (x + c)) (hne : y ≠ x) : y ∈ G := by
      by_contra hny
      have hm : y ∈ Ioo (x - c) (x + c) ∩ Gᶜ := ⟨hy, hny⟩
      rw [he, mem_singleton_iff] at hm
      exact hne hm
    have hl := sub_lt_self x hc
    have hr := lt_add_of_pos_right x hc
    have hL : Ioo (x - c) x ⊆ G :=
      fun _ hy => inside ⟨hy.1, hy.2.trans hr⟩ hy.2.ne
    have hR : Ioo x (x + c) ⊆ G :=
      fun _ hy => inside ⟨hl.trans hy.1, hy.2⟩ hy.1.ne'
    obtain ⟨u, hu⟩ := nonempty_Ioo.mpr hl
    obtain ⟨v, hv⟩ := nonempty_Ioo.mpr hr
    have hI := isPreconnected_Ioo.subset_connectedComponentIn hu hL
    have hJ := isPreconnected_Ioo.subset_connectedComponentIn hv hR
    have hne : connectedComponentIn G u ≠ connectedComponentIn G v := by
      intro heq
      have hv' := hJ hv
      rw [← heq] at hv'
      exact hx (connectedComponentIn_subset G u
        (isPreconnected_connectedComponentIn.Icc_subset (hI hu) hv' ⟨hu.2.le, hv.1.le⟩))
    have hd := h (show connectedComponentIn G u ∈ ComponentIntervals G from ⟨u, hL hu, rfl⟩)
      (show connectedComponentIn G v ∈ ComponentIntervals G from ⟨v, hR hv, rfl⟩) hne
    have hxI : x ∈ frontier (connectedComponentIn G u) := by
      refine ⟨closure_mono hI ?_, fun ht => hx (connectedComponentIn_subset G u (interior_subset ht))⟩
      rw [closure_Ioo hl.ne]
      exact ⟨hl.le, le_rfl⟩
    refine disjoint_left.mp hd hxI ⟨closure_mono hJ ?_,
      fun ht => hx (connectedComponentIn_subset G v (interior_subset ht))⟩
    rw [closure_Ioo hr.ne]
    exact ⟨le_rfl, hr.le⟩

end CantorGeometryProof

theorem exercise_6_5_2_obstruction :
    Dense (Set.univ : Set ℝ) ∧ IsOpen (Set.univ : Set ℝ) ∧
      (ComponentIntervals univ).Pairwise (fun I J => Disjoint (frontier I) (frontier J)) ∧
      ¬ NonemptyPerfect (Set.univ : Set ℝ)ᶜ := by
  refine ⟨dense_univ, isOpen_univ, ?_, fun h => ?_⟩
  · intro I hI J _ _
    exact disjoint_left.mpr fun x hx _ =>
      CantorGeometryProof.boundary_outside isOpen_univ hI hx (mem_univ x)
  · obtain ⟨x, hx⟩ := h.1
    exact hx (mem_univ x)

abbrev WholeLineHasNoTouchingComponentsButEmptyComplement := exercise_6_5_2_obstruction

/-- The nonempty-complement hypothesis repairs the printed equivalence. -/
theorem exercise_6_5_2_corrected {G : Set ℝ} (_hd : Dense G) (hG : IsOpen G)
    (hne : (Gᶜ).Nonempty) :
    NonemptyPerfect Gᶜ ↔
      (ComponentIntervals G).Pairwise (fun I J => Disjoint (frontier I) (frontier J)) := by
  rw [← CantorGeometryProof.separate_iff hG]
  exact ⟨And.right, fun hp => ⟨hne, hp⟩⟩

abbrev PerfectComplementIffComponentsHaveSeparateEndpoints := @exercise_6_5_2_corrected

end Bruckner.ElementaryRealAnalysis.Chapter06
