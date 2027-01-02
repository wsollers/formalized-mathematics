import Kinsey.TopologyOfSurfaces.Chapter05.PolygonCountries
import Kinsey.TopologyOfSurfaces.Chapter05.PileSurfaces
import Kinsey.TopologyOfSurfaces.Chapter04.BandPolygon
import Kinsey.TopologyOfSurfaces.Chapter04.FreeSides
import Kinsey.TopologyOfSurfaces.Chapter05.SameDiagram

/-! How many colors are enough for every map on a given surface. The countries of a map form regions
with the incidence conditions of the coloring argument, and the Euler number of the map is that of the
surface. -/

namespace Kinsey.TopologyOfSurfaces.Chapter05
open Topology Function Chapter03 Chapter04 Chapter04.Words Finset
open scoped Classical
noncomputable section

variable {W : List Word} {X : Type} [TopologicalSpace X]

namespace Countries

/-- Adding the outside can only raise the Euler number, and does so when a side is used once. -/
lemma regions_chi [PreconnectedSpace (Pasted W)] (hW : W ≠ []) (ne : ∀ w ∈ W, w ≠ [])
    (two : ∀ f : Slice W, (univ.filter fun g => lab W g = lab W f).card ≤ 2) :
    pileEuler W ≤ (regions hW ne two).chi ∧
      ((∃ f : Slice W, ∀ g, lab W g = lab W f → g = f) → pileEuler W + 1 ≤ (regions hW ne two).chi) := by
  have a : Fintype.card (Junction W) = (nooks W).card := Fintype.card_coe _
  have b : Fintype.card (Border W) = (labels W).card := Fintype.card_coe _
  have c : W.length ≤ Fintype.card (Region W) := by
    have := Fintype.card_le_of_injective (inner (W := W)) fun i j h =>
      Option.some_injective _ (congrArg Subtype.val h)
    rwa [Fintype.card_fin] at this
  have d (h : ∃ f : Slice W, ∀ g, lab W g = lab W f → g = f) : W.length + 1 ≤ Fintype.card (Region W) := by
    have := Fintype.card_le_of_injective (fun x : Option (Fin W.length) => (⟨x,fun _ => h⟩ : Region W))
      fun i j h => congrArg Subtype.val h
    rwa [Fintype.card_option,Fintype.card_fin] at this
  have key : (regions hW ne two).chi = (Fintype.card (Junction W) : ℤ) - Fintype.card (Border W) +
    Fintype.card (Region W) := rfl
  rw [key,a,b,pileEuler,euler]
  exact ⟨by omega,fun h => by have := d h; omega⟩

/-- Countries sharing a border are the two sides of that border. -/
lemma neighbors_meet [PreconnectedSpace (Pasted W)] (hW : W ≠ []) (ne : ∀ w ∈ W, w ≠ [])
    (two : ∀ f : Slice W, (univ.filter fun g => lab W g = lab W f).card ≤ 2) {f g : Slice W}
    (n : f.1 ≠ g.1) (e : lab W f = lab W g) :
    (regions hW ne two).p115_l24.Adj (inner f.1) (inner g.1) := by
  refine ⟨fun h => n (Option.some_injective _ (congrArg Subtype.val h)),border f,?_⟩
  have r := rep_lab (border f)
  change lab W (rep (border f)) = lab W f at r
  by_cases k : rep (border f) = f
  · have := (across_two (c := border f) two (g := g) (fun h => n (by rw [h,k])) (by rw [k,e])).1
    change ({inner (rep (border f)).1,across (border f)} : Finset (Region W)) = _
    rw [k,this]
  · obtain ⟨a,all⟩ := across_two (c := border f) two (g := f) (Ne.symm k) r.symm
    have m : g ∈ univ.filter (fun h => lab W h = (border f).1) := mem_filter.mpr ⟨mem_univ _,e.symm⟩
    rw [all] at m
    have q : rep (border f) = g := by
      rcases mem_insert.mp m with h | h
      · exact h.symm
      · exact (n (congrArg Sigma.fst (mem_singleton.mp h)).symm).elim
    change ({inner (rep (border f)).1,across (border f)} : Finset (Region W)) = _
    rw [q,a,pair_comm]

end Countries

namespace DrawnMap
variable (M : DrawnMap X)

lemma some [Nonempty X] : M.countries ≠ [] := fun h => by
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨i,_⟩ := tile_cover _ (M.fits.symm x)
  exact Nat.not_lt_zero _ (i.isLt.trans_eq (congrArg List.length h))

/-- The Euler number of a map: vertices minus borders plus countries. -/
def chi : ℤ := pileEuler M.countries

/-- Any two maps on one surface, with or without boundary, have the same Euler number. -/
theorem chi_same [T2Space X] [ConnectedSpace X] (h : definition_4_6 1 X) (N : DrawnMap X) : M.chi = N.chi := by
  haveI : T2Space (Pasted M.countries) := M.fits.isEmbedding.t2Space
  haveI : ConnectedSpace (Pasted M.countries) := M.fits.symm.surjective.connectedSpace M.fits.symm.continuous
  exact pile_euler_same M.some N.some M.sides N.sides (boundary_transport M.fits.symm h) (M.fits.trans N.fits.symm)

/-- A border that belongs to one country only. -/
def Edge : Prop := ∃ f : Slice M.countries, ∀ g, (letter M.countries g).label = (letter M.countries f).label → g = f

/-- A bound on regions colors the map. -/
lemma color [ConnectedSpace X] {k : ℕ}
    (h : ∀ c : ℤ, M.chi ≤ c → (M.Edge → M.chi + 1 ≤ c) → ∀ n : ℕ, k < n → 6 * ((n : ℤ) - c) < n * k) (hk : 6 ≤ k) :
    M.neighbors.Colorable k := by
  haveI : ConnectedSpace (Pasted M.countries) := M.fits.symm.surjective.connectedSpace M.fits.symm.continuous
  have b := Countries.regions_chi M.some M.sides M.shared
  obtain ⟨c⟩ := (Countries.regions M.some M.sides M.shared).p120_l10 k hk (h _ b.1 b.2)
  refine ⟨SimpleGraph.Coloring.mk (fun i => c (Countries.inner i)) ?_⟩
  rintro i j ⟨n,f,g,rfl,rfl,e⟩
  exact c.valid (Countries.neighbors_meet M.some M.sides M.shared n e)

lemma color_seven [ConnectedSpace X] (h : 0 ≤ M.chi) : M.neighbors.Colorable 7 :=
  M.color (fun c hc _ n hn => by push_cast; omega) (by norm_num)

lemma color_six [ConnectedSpace X] (h : 0 < M.chi ∨ 0 ≤ M.chi ∧ M.Edge) : M.neighbors.Colorable 6 :=
  M.color (fun c hc he n hn => by
    have : 0 < c := by
      rcases h with h | ⟨h,k⟩
      · omega
      · have := he k; omega
    push_cast; omega) le_rfl

/-- The Euler number of a map on a standard closed surface. -/
lemma chi_standard {a : Normal} (ha : a.holes = 0) (e : X ≃ₜ Pasted [a.word]) : M.chi = a.chi := by
  have s := word_surface a
  haveI : T2Space (Pasted [a.word]) := s.1
  haveI : T2Space X := e.isEmbedding.t2Space
  haveI : ConnectedSpace (Pasted [a.word]) := one_connected _
  haveI : ConnectedSpace X := e.symm.surjective.connectedSpace e.symm.continuous
  haveI : T2Space (Pasted M.countries) := M.fits.isEmbedding.t2Space
  haveI : ConnectedSpace (Pasted M.countries) := M.fits.symm.surjective.connectedSpace M.fits.symm.continuous
  have t := Surface.pull (M.fits.trans e) s
  exact (pile_euler_same M.some (by simp) M.sides (by simpa using word_some a) (fun x => .inl (t.2 x)) (M.fits.trans e)).trans
    (standard_euler ha)

/-- The sides of a pile used once are the free sides of the surface: without them it is closed. -/
lemma edge_of_boundary [ConnectedSpace X] (h : ¬ Surface X) : M.Edge := by
  by_contra no
  haveI : ConnectedSpace (Pasted M.countries) := M.fits.symm.surjective.connectedSpace M.fits.symm.continuous
  refine h (Surface.pull M.fits.symm (pile_normal M.some M.sides (fun a => ?_)).choose_spec.2.2.2.2)
  by_contra k
  rw [← tally_sides] at k
  push Not at k
  obtain ⟨f,hf⟩ := card_pos.mp (Nat.pos_of_ne_zero k.1)
  obtain rfl := (mem_filter.mp hf).2
  have two := M.shared f
  have one : (univ.filter fun g => (letter M.countries g).label = (letter M.countries f).label).card = 1 := by
    have := k.1; have := k.2; omega
  obtain ⟨g,hg⟩ := card_eq_one.mp one
  refine no ⟨f,fun u hu => ?_⟩
  have a : u ∈ ({g} : Finset _) := hg ▸ mem_filter.mpr ⟨mem_univ _,hu⟩
  have b : f ∈ ({g} : Finset _) := hg ▸ hf
  rw [mem_singleton.mp a,mem_singleton.mp b]

end DrawnMap

private abbrev bandPile : List Word := [[Mark.mk 1 true,Mark.mk 0 true,Mark.mk 2 true,Mark.mk 0 true]]

private lemma band_chi : 0 ≤ pileEuler bandPile := by
  have l : (labels bandPile).card = 3 := by decide
  let u (x : Spot bandPile) : ℕ := (x.1.2.val + x.2.toNat) % 2
  have hu : ∀ x y, Beside bandPile x y → u x = u y := by
    rintro _ _ (f | @⟨f,g,b,e⟩)
    · revert f; decide
    · revert f g b; decide
  let v : Pasted bandPile → ℕ := fun p => if ∃ x, place bandPile x = p ∧ u x = 0 then 0 else 1
  have hv (x y) (e : place bandPile x = place bandPile y) : u x = u y :=
    congrArg (Quot.lift u hu) (place_iff.mp e)
  have n : 1 < (nooks bandPile).card := by
    refine one_lt_card.mpr ⟨nook bandPile ⟨0,⟨0,by decide⟩⟩,(Set.Finite.mem_toFinset _).mpr ⟨_,rfl⟩,
      nook bandPile ⟨0,⟨1,by decide⟩⟩,(Set.Finite.mem_toFinset _).mpr ⟨_,rfl⟩,fun h => ?_⟩
    exact absurd (hv _ _ h) (by decide)
  rw [pileEuler,l,euler]
  change (0:ℤ) ≤ ((nooks bandPile).card : ℤ) - (3:ℕ) + (1:ℕ)
  push_cast; omega

/-- Page 112. Seven colors are enough for every map on the torus. -/
theorem p118_l05_torus (M : DrawnMap Torus) : M.neighbors.Colorable 7 := by
  obtain ⟨e⟩ := torus_word (a := 0) (b := 1) (by decide)
  haveI : ConnectedSpace Torus := torus_surj.connectedSpace (loop_cont.prodMap loop_cont)
  have := M.chi_standard (a := ⟨false,1,0,by simp⟩) rfl e.symm
  exact M.color_seven (by rw [this]; decide)

/-- Page 6. The coloring theorem for a doughnut announced in Chapter 1. -/
theorem p012_l25 (M : DrawnMap Torus) : M.neighbors.Colorable 7 := p118_l05_torus M
abbrev SevenColorsOnDoughnut := p012_l25

/-- Page 112. Seven colors are enough for every map on the Klein bottle. -/
theorem p118_l05_klein (M : DrawnMap KleinBottle) : M.neighbors.Colorable 7 := by
  obtain ⟨e⟩ := klein_named 0 (fun _ => by norm_num)
  haveI := one_connected (⟨true,2,0,fun _ => by norm_num⟩ : Normal).word
  haveI : ConnectedSpace KleinBottle := e.surjective.connectedSpace e.continuous
  have := M.chi_standard (a := ⟨true,2,0,fun _ => by norm_num⟩) rfl e.symm
  exact M.color_seven (by rw [this]; decide)
abbrev SevenColorsOnKleinBottle := p118_l05_klein

/-- Page 112. Six colors are enough for every map on the sphere. -/
theorem sphere_six (M : DrawnMap Chapter01.Globe) : M.neighbors.Colorable 6 := by
  obtain ⟨e⟩ := sphere_named 0 (by simp)
  haveI := one_connected (⟨false,0,0,by simp⟩ : Normal).word
  haveI : ConnectedSpace Chapter01.Globe := e.surjective.connectedSpace e.continuous
  have := M.chi_standard (a := ⟨false,0,0,by simp⟩) rfl e.symm
  exact M.color_six (.inl (by rw [this]; decide))

/-- Page 112. Six colors are enough for every map on the projective plane. -/
theorem plane_six (M : DrawnMap ProjectivePlane) : M.neighbors.Colorable 6 := by
  obtain ⟨e⟩ := plane_named 0 (fun _ => by norm_num)
  haveI := one_connected (⟨true,1,0,fun _ => by norm_num⟩ : Normal).word
  haveI : ConnectedSpace ProjectivePlane := e.surjective.connectedSpace e.continuous
  have := M.chi_standard (a := ⟨true,1,0,fun _ => by norm_num⟩) rfl e.symm
  exact M.color_six (.inl (by rw [this]; decide))

/-- Six colors are enough for every map on the band: the countries at its edge leave room for the
outside as one more region. -/
theorem band_six (M : DrawnMap MobiusBand) : M.neighbors.Colorable 6 := by
  obtain ⟨e⟩ := band_word
  let N : DrawnMap MobiusBand := ⟨bandPile,by decide,by decide,e⟩
  have := M.chi_same Chapter04.FreeSides.figure_4_20_band.1 N
  exact M.color_six (.inr ⟨this ▸ band_chi,M.edge_of_boundary Chapter04.FreeSides.figure_4_20_band.2.1⟩)

end
end Kinsey.TopologyOfSurfaces.Chapter05
