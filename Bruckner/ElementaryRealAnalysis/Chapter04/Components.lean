import Bruckner.ElementaryRealAnalysis.Chapter04.PointExamples
import Mathlib.Data.EReal.Basic
import Mathlib.Data.Nat.Find
import Mathlib.Data.Rat.Encodable
import Mathlib.Data.Set.Pairwise.Basic
import Mathlib.Logic.Denumerable
import Mathlib.Tactic.Choose

/-! §4.3, Theorem 4.15. A family of sets forgets the order of a listing, not the
intervals. Using order-connected sets permits rays and the whole line. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter04

open Set

abbrev p253_l17 (G : Set ℝ) (x : ℝ) := connectedComponentIn G x

abbrev ComponentIntervalAt := p253_l17

abbrev p253_l23 (G : Set ℝ) := connectedComponentIn G '' G

abbrev ComponentIntervals := p253_l23

variable {G : Set ℝ} {x y : ℝ}

theorem p253_l10 (hG : IsOpen G) (hx : x ∈ G) :
    ∃ a b : ℝ, x ∈ Ioo a b ∧ Ioo a b ⊆ G := by
  exact mem_nhds_iff_exists_Ioo_subset.mp (hG.mem_nhds hx)

abbrev OpenSetContainsIntervalAtPoint := @p253_l10

theorem p253_l12 (hG : IsOpen G) (hx : x ∈ G) :
    IsGreatest {I : Set ℝ | x ∈ I ∧ IsOpen I ∧ I.OrdConnected ∧ I ⊆ G}
      (connectedComponentIn G x) := by
  have ho : IsOpen (connectedComponentIn G x) := by
    refine isOpen_iff_mem_nhds.mpr fun y hy => ?_
    obtain ⟨a, b, hab, hsub⟩ := p253_l10 hG (connectedComponentIn_subset G x hy)
    rw [connectedComponentIn_eq hy]
    exact mem_nhds_iff_exists_Ioo_subset.mpr
      ⟨a, b, hab, isPreconnected_Ioo.subset_connectedComponentIn hab hsub⟩
  refine ⟨⟨mem_connectedComponentIn hx, ho, isPreconnected_connectedComponentIn.ordConnected,
    connectedComponentIn_subset G x⟩, ?_⟩
  rintro I ⟨hxI, _, hc, hIG⟩
  exact hc.isPreconnected.subset_connectedComponentIn hxI hIG

abbrev GreatestOpenIntervalAtPoint := @p253_l12

theorem p253_l13 (hG : IsOpen G) (hx : x ∈ G) :
    let α := sInf (Real.toEReal '' {t : ℝ | Ioo t x ⊆ G})
    let β := sSup (Real.toEReal '' {t : ℝ | Ioo x t ⊆ G})
    α < (x : EReal) ∧ (x : EReal) < β ∧
      connectedComponentIn G x = Real.toEReal ⁻¹' Ioo α β := by
  let α := sInf (Real.toEReal '' {t : ℝ | Ioo t x ⊆ G})
  let β := sSup (Real.toEReal '' {t : ℝ | Ioo x t ⊆ G})
  have hxc := mem_connectedComponentIn hx
  have hsub := connectedComponentIn_subset G x
  have hc : IsPreconnected (connectedComponentIn G x) := isPreconnected_connectedComponentIn
  have bounds : ∀ y ∈ connectedComponentIn G x, α < (y : EReal) ∧ (y : EReal) < β := by
    intro y hy
    obtain ⟨l, u, hy', hlu⟩ := p253_l10 (p253_l12 hG hx).1.2.1 hy
    obtain ⟨a, hla, hay⟩ := exists_between hy'.1
    obtain ⟨b, hyb, hbu⟩ := exists_between hy'.2
    have ha := hlu (show a ∈ Ioo l u from ⟨hla, hay.trans hy'.2⟩)
    have hb := hlu (show b ∈ Ioo l u from ⟨hy'.1.trans hyb, hbu⟩)
    exact ⟨sInf_lt_iff.mpr ⟨↑a, ⟨a, Ioo_subset_Icc_self.trans
      ((hc.Icc_subset ha hxc).trans hsub), rfl⟩, EReal.coe_lt_coe_iff.mpr hay⟩,
      lt_sSup_iff.mpr ⟨↑b, ⟨b, Ioo_subset_Icc_self.trans
        ((hc.Icc_subset hxc hb).trans hsub), rfl⟩, EReal.coe_lt_coe_iff.mpr hyb⟩⟩
  refine ⟨(bounds x hxc).1, (bounds x hxc).2, Set.Subset.antisymm (fun _ hy => bounds _ hy) ?_⟩
  intro y hy
  change α < (y : EReal) ∧ (y : EReal) < β at hy
  rcases lt_trichotomy y x with h | rfl | h
  · obtain ⟨_, ⟨a, ha, rfl⟩, hay⟩ := sInf_lt_iff.mp hy.1
    have hs : Icc y x ⊆ G := by
      intro t ht
      rcases ht.2.eq_or_lt with rfl | ht'
      · exact hx
      · exact ha ⟨(EReal.coe_lt_coe_iff.mp hay).trans_le ht.1, ht'⟩
    exact isPreconnected_Icc.subset_connectedComponentIn (right_mem_Icc.mpr h.le) hs
      (left_mem_Icc.mpr h.le)
  · exact hxc
  · obtain ⟨_, ⟨b, hb, rfl⟩, hyb⟩ := lt_sSup_iff.mp hy.2
    have hs : Icc x y ⊆ G := by
      intro t ht
      rcases ht.1.eq_or_lt with rfl | ht'
      · exact hx
      · exact hb ⟨ht', ht.2.trans_lt (EReal.coe_lt_coe_iff.mp hyb)⟩
    exact isPreconnected_Icc.subset_connectedComponentIn (left_mem_Icc.mpr h.le) hs
      (right_mem_Icc.mpr h.le)

abbrev ComponentByExtendedEndpoints := @p253_l13

theorem exercise_4_3_21 (hx : x ∈ G) (hy : y ∈ G) :
    ((∃ I ∈ ComponentIntervals G, x ∈ I ∧ y ∈ I) ↔
      connectedComponentIn G x = connectedComponentIn G y) ∧
    (¬ (∃ I ∈ ComponentIntervals G, x ∈ I ∧ y ∈ I) ↔
      Disjoint (connectedComponentIn G x) (connectedComponentIn G y)) := by
  have same : (∃ I ∈ ComponentIntervals G, x ∈ I ∧ y ∈ I) ↔
      connectedComponentIn G x = connectedComponentIn G y := by
    constructor
    · rintro ⟨_, ⟨z, _, rfl⟩, hzx, hzy⟩
      exact (connectedComponentIn_eq hzx).symm.trans (connectedComponentIn_eq hzy)
    · intro he
      exact ⟨_, ⟨x, hx, rfl⟩, mem_connectedComponentIn hx, he.symm ▸ mem_connectedComponentIn hy⟩
  refine ⟨same, ?_⟩
  rw [same, Set.disjoint_left]
  constructor
  · exact fun h _ hz hz' => h ((connectedComponentIn_eq hz).trans (connectedComponentIn_eq hz').symm)
  · intro h he
    exact h (mem_connectedComponentIn hx) (he ▸ mem_connectedComponentIn hx)

abbrev CommonOrDisjointComponents := @exercise_4_3_21

theorem p253_l19 (hx : x ∈ G) (hy : y ∈ G) :
    connectedComponentIn G x = connectedComponentIn G y ∨
      Disjoint (connectedComponentIn G x) (connectedComponentIn G y) := by
  have h := exercise_4_3_21 hx hy
  exact (Classical.em (∃ I ∈ ComponentIntervals G, x ∈ I ∧ y ∈ I)).imp h.1.mp h.2.mp

abbrev ComponentIntervalsCoincideOrAreDisjoint := @p253_l19

private theorem rational_in_open (hG : IsOpen G) (hx : x ∈ G) : ∃ q : ℚ, (q : ℝ) ∈ G := by
  obtain ⟨a, b, hab, hsub⟩ := p253_l10 hG hx
  obtain ⟨q, hq, hq'⟩ := exists_rat_btwn (hab.1.trans hab.2)
  exact ⟨q, hsub ⟨hq, hq'⟩⟩

/-- Retain just the first visit of the rational list to each component. -/
theorem p253_l26 (hG : IsOpen G) (hne : G.Nonempty) :
    ∃ r : ℕ → ℚ, range r = {q : ℚ | (q : ℝ) ∈ G} ∧
      BijOn (fun n => connectedComponentIn G (r n : ℝ))
        {n | ∀ m < n, (r m : ℝ) ∉ connectedComponentIn G (r n : ℝ)}
        (ComponentIntervals G) := by
  classical
  obtain ⟨x, hx⟩ := hne
  have hn : {q : ℚ | (q : ℝ) ∈ G}.Nonempty := rational_in_open hG hx
  obtain ⟨r, hr⟩ := (Set.to_countable {q : ℚ | (q : ℝ) ∈ G}).exists_eq_range hn
  have mem : ∀ n, (r n : ℝ) ∈ G := by
    intro n
    change r n ∈ {q : ℚ | (q : ℝ) ∈ G}
    rw [hr]
    exact mem_range_self n
  refine ⟨r, hr.symm, fun n _ => ⟨_, mem n, rfl⟩, ?_, ?_⟩
  · intro i hi j hj he
    dsimp only at he
    rcases lt_trichotomy i j with h | h | h
    · exact (hj i h (he ▸ mem_connectedComponentIn (mem i))).elim
    · exact h
    · exact (hi j h (he.symm ▸ mem_connectedComponentIn (mem j))).elim
  · rintro _ ⟨y, hy, rfl⟩
    obtain ⟨q, hq⟩ := rational_in_open (p253_l12 hG hy).1.2.1 (mem_connectedComponentIn hy)
    have hq' : q ∈ range r := hr ▸ (show q ∈ {q : ℚ | (q : ℝ) ∈ G} from
      connectedComponentIn_subset G y hq)
    obtain ⟨i, rfl⟩ := hq'
    have h : ∃ n, (r n : ℝ) ∈ connectedComponentIn G y := ⟨i, hq⟩
    have he := connectedComponentIn_eq (Nat.find_spec h)
    refine ⟨Nat.find h, ?_, he.symm⟩
    intro m hm
    rw [← he]
    exact Nat.find_min h hm

abbrev FirstRationalVisitsListComponents := @p253_l26

/-- Conversely, no disjoint open interval cover can split a connected component. -/
theorem p254_l16 {S : Set (Set ℝ)}
    (hI : ∀ I ∈ S, I.Nonempty ∧ IsOpen I ∧ I.OrdConnected)
    (hd : S.Pairwise Disjoint) (hu : ⋃₀ S = G) : ComponentIntervals G = S := by
  have he : ∀ I ∈ S, ∀ x ∈ I, connectedComponentIn G x = I := by
    intro I hi x hx
    have hIG : I ⊆ G := hu ▸ subset_sUnion_of_mem hi
    have ho : IsOpen (⋃₀ (S \ {I})) := isOpen_sUnion fun J hj => (hI J hj.1).2.1
    have hd' : Disjoint I (⋃₀ (S \ {I})) := by
      refine Set.disjoint_left.mpr ?_
      rintro y hy ⟨J, hj, hy'⟩
      exact Set.disjoint_left.mp (hd hj.1 hi (fun h => hj.2 h)) hy' hy
    have hs : connectedComponentIn G x ⊆ I ∪ ⋃₀ (S \ {I}) := by
      intro y hy
      have hy' : y ∈ ⋃₀ S := hu.symm ▸ connectedComponentIn_subset G x hy
      obtain ⟨J, hj, hyJ⟩ := hy'
      by_cases h : J = I
      · exact Or.inl (h ▸ hyJ)
      · exact Or.inr ⟨J, ⟨hj, h⟩, hyJ⟩
    exact Set.Subset.antisymm
      (isPreconnected_connectedComponentIn.subset_left_of_subset_union
        (hI I hi).2.1 ho hd' hs ⟨x, mem_connectedComponentIn (hIG hx), hx⟩)
      ((hI I hi).2.2.isPreconnected.subset_connectedComponentIn hx hIG)
  ext I
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨J, hj, hxJ⟩ := (show x ∈ ⋃₀ S from hu.symm ▸ hx)
    exact (he J hj x hxJ).symm ▸ hj
  · intro hi
    obtain ⟨x, hx⟩ := (hI I hi).1
    exact ⟨x, hu ▸ mem_sUnion_of_mem hx hi, he I hi x hx⟩

abbrev ComponentsOfDisjointCover := @p254_l16

theorem theorem_4_15 (hG : IsOpen G) (hne : G.Nonempty) :
    ∃! S : Set (Set ℝ), S.Nonempty ∧ S.Countable ∧
      ((∃ n : ℕ, Nonempty (S ≃ Fin n)) ∨ Nonempty (S ≃ ℕ)) ∧
      (∀ I ∈ S, I.Nonempty ∧ IsOpen I ∧ I.OrdConnected) ∧
      S.Pairwise Disjoint ∧ ⋃₀ S = G := by
  obtain ⟨r, _, hr⟩ := p253_l26 hG hne
  have hc : (ComponentIntervals G).Countable := by
    rw [← hr.image_eq]
    exact (Set.to_countable _).image _
  refine ⟨ComponentIntervals G, ⟨hne.image _, hc, ?_, ?_, ?_, ?_⟩, ?_⟩
  · haveI : Countable (ComponentIntervals G) := hc.to_subtype
    rcases finite_or_infinite (ComponentIntervals G) with hf | hi
    · exact Or.inl (finite_iff_exists_equiv_fin.mp hf)
    · haveI : Infinite (ComponentIntervals G) := hi
      exact Or.inr inferInstance
  · rintro _ ⟨x, hx, rfl⟩
    have h := (p253_l12 hG hx).1
    exact ⟨⟨x, h.1⟩, h.2.1, h.2.2.1⟩
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hne'
    exact (p253_l19 hx hy).resolve_left hne'
  · ext x
    constructor
    · rintro ⟨_, ⟨y, _, rfl⟩, hx⟩
      exact connectedComponentIn_subset G y hx
    · intro hx
      exact ⟨_, ⟨x, hx, rfl⟩, mem_connectedComponentIn hx⟩
  · rintro S ⟨_, _, _, hI, hd, hu⟩
    exact (p254_l16 hI hd hu).symm

abbrev UniqueFamilyOfComponentIntervals := @theorem_4_15

theorem theorem_4_15_reindex {ι κ : Type*} {A : ι → Set ℝ} {B : κ → Set ℝ}
    (ha : Function.Injective A) (hb : Function.Injective B)
    (hA : range A = ComponentIntervals G) (hB : range B = ComponentIntervals G) :
    ∃! e : ι ≃ κ, ∀ i, B (e i) = A i := by
  have hr := hA.trans hB.symm
  have hex : ∀ i, ∃ j, B j = A i := fun i =>
    show A i ∈ range B from hr ▸ mem_range_self i
  choose f hf using hex
  have hf' : Function.Bijective f := by
    constructor
    · intro i j hij
      exact ha ((hf i).symm.trans ((congrArg B hij).trans (hf j)))
    · intro j
      obtain ⟨i, hi⟩ := (show B j ∈ range A from hr.symm ▸ mem_range_self j)
      exact ⟨i, hb ((hf i).trans hi)⟩
  refine ⟨Equiv.ofBijective f hf', hf, ?_⟩
  intro e he
  exact Equiv.ext fun i => hb ((he i).trans (hf i).symm)

abbrev UniqueReindexingOfComponents := @theorem_4_15_reindex

theorem ComponentProof.disjoint_range {F : ℕ → Set ℝ}
    (h : ∀ i j, i < j → Disjoint (F i) (F j)) : (range F).Pairwise Disjoint := by
  apply Pairwise.range_pairwise
  intro i j hij
  rcases lt_or_gt_of_ne hij with hlt | hlt
  · exact h i j hlt
  · exact (h j i hlt).symm

end Bruckner.ElementaryRealAnalysis.Chapter04
