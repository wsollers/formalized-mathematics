import Kinsey.TopologyOfSurfaces.Chapter05.SharpMaps
import Kinsey.TopologyOfSurfaces.Chapter04.Homogeneous
import Kinsey.TopologyOfSurfaces.Chapter07.SphereCovers
import Mathlib.Topology.Compactification.OnePoint.Sphere

/-! Maps on the plane and maps on the sphere. Removing a point from the interior of a country turns a map
on the sphere into a map on the plane, and every map on the plane arises in this way. -/

namespace Kinsey.TopologyOfSurfaces.Chapter05
open Topology Function Chapter04 Chapter04.Words Finset
open scoped Classical
noncomputable section

private abbrev D := Chapter01.Disc

/-- Page 110. A map on the plane: polygons pasted along their sides, with one point missing from the
interior of one country, the ocean surrounding the others. -/
structure PlaneMap where
  countries : List Word
  sides : ∀ w ∈ countries, w ≠ []
  shared : ∀ f : Slice countries,
    (univ.filter fun g => (letter countries g).label = (letter countries f).label).card ≤ 2
  ocean : Fin countries.length
  puncture : D
  inner : ‖puncture.val‖ < 1
  fits : {p : Pasted countries // p ≠ tile countries ocean puncture} ≃ₜ ℂ

/-- Countries of a plane map are neighbors when they are different and share a border. -/
def PlaneMap.neighbors (P : PlaneMap) : SimpleGraph (Fin P.countries.length) where
  Adj i j := i ≠ j ∧ ∃ f g : Slice P.countries, f.1 = i ∧ g.1 = j ∧
    (letter P.countries f).label = (letter P.countries g).label
  symm := ⟨fun _ _ ⟨h,f,g,a,b,c⟩ => ⟨h.symm,g,f,b,a,c.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private def peak (z w : D) : ℝ := max 0 (1 - ‖w.val - z.val‖ / (1 - ‖z.val‖))

private lemma peak_rim {z w : D} (hz : ‖z.val‖ < 1) (hw : ‖w.val‖ = 1) : peak z w = 0 := by
  refine max_eq_left ?_
  have a : 0 < 1 - ‖z.val‖ := by linarith
  have b : 1 - ‖z.val‖ ≤ ‖w.val - z.val‖ := by
    have := norm_sub_norm_le w.val z.val; rw [hw] at this; exact this
  have := (one_le_div a).mpr b
  linarith

private lemma peak_top {z w : D} (hz : ‖z.val‖ < 1) : peak z w = 1 ↔ w = z := by
  have a : 0 < 1 - ‖z.val‖ := by linarith
  constructor
  · intro h
    unfold peak at h
    have b : 1 - ‖w.val - z.val‖ / (1 - ‖z.val‖) = 1 := by
      rcases max_cases (0:ℝ) (1 - ‖w.val - z.val‖ / (1 - ‖z.val‖)) with c | c <;> linarith
    have c : ‖w.val - z.val‖ / (1 - ‖z.val‖) = 0 := by linarith
    have e : ‖w.val - z.val‖ = 0 := by
      rcases div_eq_zero_iff.mp c with h | h
      · exact h
      · linarith
    exact Subtype.ext (sub_eq_zero.mp (norm_eq_zero.mp e))
  · rintro rfl
    simp [peak]

/-- A continuous function on the pile that singles out an interior point of a polygon. -/
private lemma beacon (W : List Word) (o : Fin W.length) {z : D} (hz : ‖z.val‖ < 1) :
    ∃ g : Pasted W → ℝ, Continuous g ∧ ∀ p, g p = 1 ↔ p = tile W o z := by
  let f (x : Fin W.length × D) : ℝ := if x.1 = o then peak z x.2 else 0
  have hf : Continuous f := by
    have c : Continuous fun x : Fin W.length × D => peak z x.2 := by unfold peak; fun_prop
    refine continuous_prod_of_discrete_left.mpr fun i => ?_
    by_cases h : i = o
    · exact (c.comp (Continuous.prodMk_right i)).congr fun x => (if_pos h).symm
    · exact continuous_const.congr fun x => (if_neg h).symm
  have rim (x) (h : ‖x.2.val‖ = 1) : f x = 0 := by
    change (if _ then _ else _) = _
    rw [peak_rim hz h,ite_self]
  have same (x y) (r : pairing W x y) : f x = f y := by
    obtain ⟨a,b,t,-,rfl,rfl⟩ := pairing_iff.mp r
    rw [rim _ (side_norm _ _ _),rim _ (side_norm _ _ _)]
  refine ⟨Quot.lift f same,continuous_quot_lift same hf,?_⟩
  have top (x : Fin W.length × D) : f x = 1 ↔ x = (o,z) := by
    by_cases h : x.1 = o
    · rw [show f x = peak z x.2 from if_pos h,peak_top hz]
      exact ⟨fun k => Prod.ext h k,fun k => congrArg Prod.snd k⟩
    · rw [show f x = 0 from if_neg h]
      exact ⟨fun k => absurd k zero_ne_one,fun k => absurd (congrArg Prod.fst k) h⟩
  rintro ⟨x⟩
  constructor
  · intro h
    exact congrArg (Quot.mk _) ((top x).mp h)
  · intro h
    exact (congrArg (Quot.lift f same) h).trans ((top (o,z)).mpr rfl)

/-- The space of a plane map, with its point put back, is the sphere. -/
private lemma filled (P : PlaneMap) : Nonempty (Pasted P.countries ≃ₜ Chapter01.Globe) := by
  obtain ⟨g,hg,one⟩ := beacon P.countries P.ocean P.inner
  set p := tile P.countries P.ocean P.puncture with hp
  have open' : IsOpen {x : Pasted P.countries | x ≠ p} := by
    have : {x : Pasted P.countries | x ≠ p} = {x | g x ≠ 1} := by ext x; exact not_congr (one x).symm
    rw [this]; exact isOpen_ne_fun hg continuous_const
  haveI : T2Space {x : Pasted P.countries // x ≠ p} := P.fits.isEmbedding.t2Space
  haveI : T2Space (Pasted P.countries) := by
    refine ⟨fun x y ne => ?_⟩
    by_cases h : g x = g y
    · have hx : x ≠ p := fun k => ne (k.trans ((one y).mp (h ▸ (one x).mpr k)).symm)
      have hy : y ≠ p := fun k => ne (((one x).mp (h.trans ((one y).mpr k))).trans k.symm)
      obtain ⟨U,V,oU,oV,a,b,d⟩ := t2_separation (fun k => ne (congrArg Subtype.val k) :
        (⟨x,hx⟩ : {x : Pasted P.countries // x ≠ p}) ≠ ⟨y,hy⟩)
      exact ⟨_,_,open'.isOpenMap_subtype_val _ oU,open'.isOpenMap_subtype_val _ oV,⟨_,a,rfl⟩,⟨_,b,rfl⟩,
        (Set.disjoint_image_iff Subtype.val_injective).mpr d⟩
    · obtain ⟨U,V,oU,oV,a,b,d⟩ := t2_separation h
      exact ⟨_,_,oU.preimage hg,oV.preimage hg,a,b,d.preimage g⟩
  let j : ℂ → Pasted P.countries := Subtype.val ∘ P.fits.symm
  have hj : IsEmbedding j := IsEmbedding.subtypeVal.comp P.fits.symm.isEmbedding
  have rj : Set.range j = {p}ᶜ := by
    rw [Set.range_comp,P.fits.symm.surjective.range_eq,Set.image_univ,Subtype.range_coe_subtype]; rfl
  let a := OnePoint.equivOfIsEmbeddingOfRangeEq p j hj rj
  let b := onePointEquivSphereOfFinrankEq (ι := Fin 3) (V := ℂ) (by simp)
  exact ⟨a.symm.trans (b.trans globeCoordinates.symm)⟩

/-- Filling the puncture of a plane map gives a map on the sphere with the same countries and borders. -/
theorem p116_l14_fill (P : PlaneMap) : ∃ M : DrawnMap Chapter01.Globe, M.countries = P.countries := by
  obtain ⟨e⟩ := filled P
  exact ⟨⟨P.countries,P.sides,P.shared,e⟩,rfl⟩

/-- Any interior point of any country of a map on the sphere can be removed to give a map on the plane. -/
theorem p116_l14_puncture (M : DrawnMap Chapter01.Globe) (o : Fin M.countries.length) (z : D)
    (hz : ‖z.val‖ < 1) : ∃ (P : PlaneMap) (h : P.countries = M.countries),
      P.ocean = Fin.cast (by rw [h]) o ∧ P.puncture = z := by
  let b := (onePointEquivSphereOfFinrankEq (ι := Fin 3) (V := ℂ) (by simp)).trans globeCoordinates.symm
  haveI : ConnectedSpace Chapter01.Globe := Chapter07.sky_connected
  obtain ⟨h,hh⟩ := homogeneous (n := 2) (X := Chapter01.Globe) (Surface.pull globeCoordinates p071_l13)
    (M.fits (tile M.countries o z)) (b OnePoint.infty)
  let H := (M.fits.trans h).trans b.symm
  have top : H (tile M.countries o z) = OnePoint.infty := by
    change b.symm (h (M.fits _)) = _
    rw [hh,Homeomorph.symm_apply_apply]
  let a : {p : Pasted M.countries // p ≠ tile M.countries o z} ≃ₜ {q : OnePoint ℂ // q ≠ OnePoint.infty} :=
    H.subtype fun p => by rw [← top]; exact (H.injective.ne_iff).symm
  let c : ℂ ≃ₜ Set.range ((↑) : ℂ → OnePoint ℂ) := OnePoint.isOpenEmbedding_coe.isEmbedding.toHomeomorph
  let d : Set.range ((↑) : ℂ → OnePoint ℂ) ≃ₜ {q : OnePoint ℂ // q ≠ OnePoint.infty} :=
    Homeomorph.setCongr (Set.ext fun _ => OnePoint.ne_infty_iff_exists.symm)
  exact ⟨⟨M.countries,M.sides,M.shared,o,z,hz,a.trans (c.trans d).symm⟩,rfl,rfl,rfl⟩

/-- Page 110. Coloring maps on the plane is equivalent to coloring maps on the sphere. -/
theorem p116_l14_projection (k : ℕ) :
    ((∀ P : PlaneMap, P.neighbors.Colorable k) ↔ ∀ M : DrawnMap Chapter01.Globe, M.neighbors.Colorable k) ∧
      ((∀ P : PlaneMap, Meeting P.countries → P.neighbors.Colorable k) ↔
        ∀ M : DrawnMap Chapter01.Globe, Meeting M.countries → M.neighbors.Colorable k) := by
  have down (P : PlaneMap) : ∃ M : DrawnMap Chapter01.Globe, (Meeting P.countries → Meeting M.countries) ∧
      (M.neighbors.Colorable k → P.neighbors.Colorable k) := by
    obtain ⟨e⟩ := filled P
    exact ⟨⟨P.countries,P.sides,P.shared,e⟩,id,id⟩
  have up (M : DrawnMap Chapter01.Globe) : ∃ P : PlaneMap, (Meeting M.countries → Meeting P.countries) ∧
      (P.neighbors.Colorable k → M.neighbors.Colorable k) := by
    haveI : Nonempty Chapter01.Globe := Chapter07.sky_connected.toNonempty
    obtain ⟨⟨W,s,t,o,z,i,e⟩,h,-,-⟩ := p116_l14_puncture M ⟨0,List.length_pos_iff.mpr M.some⟩ ⟨0,by simp⟩ (by simp)
    obtain ⟨V,s',t',e'⟩ := M
    obtain rfl : W = V := h
    exact ⟨⟨W,s,t,o,z,i,e⟩,id,id⟩
  refine ⟨⟨fun h M => ?_,fun h P => ?_⟩,fun h M m => ?_,fun h P m => ?_⟩
  · obtain ⟨P,-,c⟩ := up M; exact c (h P)
  · obtain ⟨M,-,c⟩ := down P; exact c (h M)
  · obtain ⟨P,a,c⟩ := up M; exact c (h P (a m))
  · obtain ⟨M,a,c⟩ := down P; exact c (h M (a m))
abbrev PlaneAndSphereNeedEqualColors := p116_l14_projection

/-- Page 112. The least number of colors for all maps on the sphere is the same as for all maps on the
plane, and it is four, five, or six. -/
theorem p118_l19 : ∃ n, 4 ≤ n ∧ n ≤ 6 ∧ ∀ k,
    ((∀ M : DrawnMap Chapter01.Globe, M.neighbors.Colorable k) ↔ n ≤ k) ∧
      ((∀ P : PlaneMap, P.neighbors.Colorable k) ↔ n ≤ k) := by
  have ex : ∃ k, ∀ M : DrawnMap Chapter01.Globe, M.neighbors.Colorable k := ⟨6,sphere_six⟩
  have main (k) : (∀ M : DrawnMap Chapter01.Globe, M.neighbors.Colorable k) ↔ Nat.find ex ≤ k :=
    ⟨fun h => Nat.find_min' ex h,fun h M => (Nat.find_spec ex M).mono h⟩
  refine ⟨Nat.find ex,?_,Nat.find_min' ex sphere_six,fun k => ⟨main k,(p116_l14_projection k).1.trans (main k)⟩⟩
  obtain ⟨e⟩ := tetrahedron_sphere
  by_contra h
  have c := Nat.find_spec ex ⟨outline tetrahedron,by decide +kernel,by decide +kernel,e⟩
  obtain ⟨c⟩ := c.mono (Nat.lt_succ_iff.mp (not_le.mp h))
  have all : AllMeet (outline tetrahedron) := by decide +kernel
  have := Fintype.card_le_of_injective c fun i j e => by
    by_contra ne
    obtain ⟨a,b,t⟩ := all i j ne
    exact c.valid ⟨ne,⟨i,a⟩,⟨j,b⟩,rfl,rfl,t⟩ e
  rw [Fintype.card_fin,Fintype.card_fin] at this
  exact absurd (show (outline tetrahedron).length ≤ 3 from this) (by decide)
abbrev SphereNeedsFourToSixColors := p118_l19

end
end Kinsey.TopologyOfSurfaces.Chapter05
