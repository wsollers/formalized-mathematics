import Kinsey.TopologyOfSurfaces.Chapter01.Plane

noncomputable section
namespace Kinsey.TopologyOfSurfaces.Chapter01
open Set Metric Function

private theorem same_fibers {K X Y : Type*} [TopologicalSpace K] [CompactSpace K]
    [TopologicalSpace X] [TopologicalSpace Y] [T2Space X] [T2Space Y]
    {f : K → X} {g : K → Y} (hf : Continuous f) (hg : Continuous g)
    (hs : Surjective g) (h : ∀ x y, f x = f y ↔ g x = g y) :
    definition_1_2 (range f) Y := by
  let r : Y → K := surjInv hs
  have hr : ∀ y, g (r y) = y := rightInverse_surjInv hs
  let F : Y → range f := fun y => rangeFactorization f (r y)
  have he : F ∘ g = rangeFactorization f := by
    funext k
    exact Subtype.ext ((h _ _).mpr (hr _))
  have hc : Continuous F := by
    rw [(Topology.IsQuotientMap.of_surjective_continuous hs hg).continuous_iff, he]
    exact hf.rangeFactorization
  have hi : Injective F := by
    intro x y hxy
    have h' := (h (r x) (r y)).mp (congrArg Subtype.val hxy)
    rwa [hr, hr] at h'
  have ho : Surjective F := by
    rintro ⟨_, k, rfl⟩
    exact ⟨g k, congrFun he k⟩
  letI : CompactSpace Y := Function.Surjective.compactSpace hg hs
  exact ⟨((hc.isClosedEmbedding hi).isEmbedding.toHomeomorphOfSurjective ho).symm⟩

/-- A body with a single handle: two solid cylinders glued at their end
discs, with no other identifications. The same argument works on the skin. -/
theorem figure_1_2 {X D : Type*} [TopologicalSpace X] [T2Space X]
    [TopologicalSpace D] [CompactSpace D] [T2Space D]
    (body handle : unitInterval × D → X)
    (hb : Continuous body) (hh : Continuous handle)
    (ib : Injective body) (ih : Injective handle)
    (seams : ∀ s t d e, body (s, d) = handle (t, e) ↔
      d = e ∧ ((s = 0 ∧ t = 1) ∨ (s = 1 ∧ t = 0))) :
    definition_1_2 (range (Sum.elim body handle)) (Circle × D) := by
  let x : Circle := 1
  let y : Circle := -1
  have ne : x ≠ y := (Circle.neg_ne_self 1).symm
  let a := Circle.path x y
  let b := Circle.path y x
  have ia : Injective a := Circle.path_injective_of_ne ne
  have ib' : Injective b := Circle.path_injective_of_ne ne.symm
  have meet (s t : unitInterval) :
      a s = b t ↔ (s = 0 ∧ t = 1) ∨ (s = 1 ∧ t = 0) := by
    constructor
    · intro he
      have hm : a s ∈ range a ∩ range b := ⟨mem_range_self _, t, he.symm⟩
      rw [show range a ∩ range b = {x, y} from Circle.range_path_inter_range_path ne] at hm
      rcases hm with h | h
      · exact Or.inl ⟨ia (h.trans a.source.symm), ib' (he.symm.trans (h.trans b.target.symm))⟩
      · have h' : a s = y := h
        exact Or.inr ⟨ia (h'.trans a.target.symm), ib' (he.symm.trans (h'.trans b.source.symm))⟩
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact a.source.trans b.target.symm
      · exact a.target.trans b.source.symm
  let A (p : unitInterval × D) := (a p.1, p.2)
  let B (p : unitInterval × D) := (b p.1, p.2)
  have ha : Continuous A := (a.continuous.comp continuous_fst).prodMk continuous_snd
  have hb' : Continuous B := (b.continuous.comp continuous_fst).prodMk continuous_snd
  have cross (p q : unitInterval × D) : body p = handle q ↔ A p = B q := by
    rcases p with ⟨s, d⟩
    rcases q with ⟨t, e⟩
    simp only [seams, A, B, Prod.mk.injEq, meet, and_comm]
  refine same_fibers (hb.sumElim hh) (ha.sumElim hb') ?_ ?_
  · rintro ⟨z, d⟩
    have hz : z ∈ range a ∪ range b :=
      (show range a ∪ range b = univ from Circle.range_path_union_range_path ne).symm ▸ mem_univ z
    rcases hz with ⟨s, rfl⟩ | ⟨s, rfl⟩
    · exact ⟨.inl (s, d), rfl⟩
    · exact ⟨.inr (s, d), rfl⟩
  · rintro (p | p) (q | q)
    · simp [A, ib.eq_iff, ia.eq_iff, Prod.ext_iff]
    · exact cross p q
    · exact eq_comm.trans ((cross q p).trans eq_comm)
    · simp [B, ih.eq_iff, ib'.eq_iff, Prod.ext_iff]

abbrev SingleHandleProduct := @figure_1_2

theorem figure_1_4_arc (x y : Circle) (h : x ≠ y) :
    definition_1_2 unitInterval (range (Circle.path x y)) ∧
    ¬ definition_1_2 (range (Circle.path x y)) Circle := by
  let e := arcMap (Circle.path x y).continuous (Circle.path_injective_of_ne h)
  exact ⟨⟨e⟩, fun ⟨f⟩ => p008_l15 ⟨e.trans f⟩⟩

abbrev SlitCircle := figure_1_4_arc

abbrev Block := ↥(Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)

private lemma block_disc : definition_1_2 Block Disc := by
  let s := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1
  let e := Complex.equivRealProdCLM.symm
  have hs : IsCompact s := isCompact_Icc.prod isCompact_Icc
  have hi : (interior s).Nonempty := by
    have h : (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) ⊆ s :=
      Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self
    exact ((nonempty_Ioo.mpr zero_lt_one).prod (nonempty_Ioo.mpr zero_lt_one)).mono
      (interior_maximal h (isOpen_Ioo.prod isOpen_Ioo))
  have hci : (interior (e '' s)).Nonempty := by
    change (interior (e.toHomeomorph '' s)).Nonempty
    rw [← e.toHomeomorph.image_interior]
    exact hi.image _
  have hco : Convex ℝ (e '' s) :=
    ((convex_Icc (𝕜 := ℝ) (0 : ℝ) 1).prod (convex_Icc (0 : ℝ) 1)).linear_image
      e.toLinearEquiv.toLinearMap
  have hk := hs.image e.continuous
  obtain ⟨d⟩ := (figure_1_1_boundaries hco hci hk.isBounded).2
  exact ⟨(e.toHomeomorph.image s).trans ((Homeomorph.setCongr hk.isClosed.closure_eq.symm).trans d)⟩

theorem figure_1_4_annulus :
    ¬ definition_1_2 (Circle × unitInterval) (unitInterval × unitInterval) ∧
    definition_1_2 (unitInterval × unitInterval) Block ∧ definition_1_2 Block Disc := by
  let e := (Homeomorph.Set.prod (Icc (0 : ℝ) 1) (Icc (0 : ℝ) 1)).symm
  obtain ⟨d⟩ := block_disc
  exact ⟨fun ⟨f⟩ => annulus_not_disc ⟨(f.trans e).trans d⟩, ⟨e⟩, ⟨d⟩⟩

abbrev CutAnnulusAndDisc := figure_1_4_annulus

def bouquet : Set (Circle × Circle) :=
  (univ ×ˢ {1}) ∪ ({1} ×ˢ univ)

theorem figure_1_5 :
    IsConnected bouquet ∧ ¬ IsConnected (bouquet \ {(1, 1)}) ∧
    ¬ definition_1_2 bouquet (bouquet \ {(1, 1)} : Set (Circle × Circle)) := by
  have hc : IsConnected bouquet :=
    (isConnected_univ.prod isConnected_singleton).union
      ⟨(1, 1), ⟨trivial, rfl⟩, ⟨rfl, trivial⟩⟩ (isConnected_singleton.prod isConnected_univ)
  have hd : ¬ IsConnected (bouquet \ {(1, 1)}) := by
    intro h
    let U : Set (Circle × Circle) := Prod.fst ⁻¹' {1}ᶜ
    let V : Set (Circle × Circle) := Prod.snd ⁻¹' {1}ᶜ
    have cover : bouquet \ {(1, 1)} ⊆ U ∪ V := by
      rintro ⟨a,b⟩ ⟨-, hn⟩
      by_cases ha : a = 1
      · exact Or.inr (fun hb => hn (Prod.ext ha hb))
      · exact Or.inl ha
    have ne := Circle.neg_ne_self 1
    obtain ⟨p, hp, hu, hv⟩ := h.isPreconnected U V
      (isClosed_singleton.isOpen_compl.preimage continuous_fst)
      (isClosed_singleton.isOpen_compl.preimage continuous_snd) cover
      ⟨(-1, 1), ⟨Or.inl ⟨trivial, rfl⟩, fun e => ne (congrArg Prod.fst e)⟩, ne⟩
      ⟨(1, -1), ⟨Or.inr ⟨rfl, trivial⟩, fun e => ne (congrArg Prod.snd e)⟩, ne⟩
    rcases hp.1 with hh | hh
    · exact hv hh.2
    · exact hu hh.1
  exact ⟨hc, hd, fun ⟨e⟩ => hd (isConnected_iff_connectedSpace.mpr
    (e.connectedSpace_iff.mp (isConnected_iff_connectedSpace.mp hc)))⟩

abbrev DoubleLoopJunction := figure_1_5

end Kinsey.TopologyOfSurfaces.Chapter01
