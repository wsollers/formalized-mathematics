import Kinsey.TopologyOfSurfaces.Chapter07.Euler

namespace Kinsey.TopologyOfSurfaces.Chapter07
open Chapter04 Chapter05 Set
noncomputable section

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- When one lifted cell touches another over a face, both lie in the
same sheet of a chart containing the first closed cell. -/
lemma sameSheet {p : X → Y} (hp : Continuous p) {A B : Set X}
    (ha : IsConnected A) (hb : IsConnected B) (touch : (closure A ∩ B).Nonempty)
    (inc : p '' B ⊆ closure (p '' A)) {U : Set Y} (ho : IsOpen U)
    (hs : closure (p '' A) ⊆ U) {n : ℕ} (H : ↥(p ⁻¹' U) ≃ₜ U × Fin n)
    (hH : ∀ z, (H z).1.val = p z.val) :
    InjOn p (closure A ∪ B) ∧ B ⊆ closure A := by
  let V := closure A ∪ B
  letI : ConnectedSpace V := Subtype.connectedSpace (IsConnected.union touch ha.closure hb)
  have sub : V ⊆ p ⁻¹' U := by
    rintro x (hx|hx)
    · exact hs (image_closure_subset_closure_image hp (mem_image_of_mem _ hx))
    · exact hs (inc (mem_image_of_mem _ hx))
  let lab : V → Fin n := fun x => (H (Set.inclusion sub x)).2
  have hc : Continuous lab := by unfold lab; fun_prop
  have lc := (IsLocallyConstant.iff_continuous lab).mpr hc
  obtain ⟨a,ha'⟩ := ha.nonempty
  let i := lab ⟨a,.inl (subset_closure ha')⟩
  let g : U → X := fun y => (H.symm (y,i)).val
  have hg : Continuous g := by unfold g; fun_prop
  have fix (x) (hx : x ∈ V) : g ⟨p x,sub hx⟩ = x := by
    have e : (⟨p x,sub hx⟩,i) = H (Set.inclusion sub ⟨x,hx⟩) :=
      Prod.ext (Subtype.ext (hH (Set.inclusion sub ⟨x,hx⟩)).symm)
        (lc.apply_eq_of_preconnectedSpace ⟨a,.inl (subset_closure ha')⟩ ⟨x,hx⟩)
    unfold g
    rw [e,H.symm_apply_apply]
  constructor
  · intro x hx y hy e
    exact (fix x hx).symm.trans ((congrArg g (Subtype.ext e)).trans (fix y hy))
  · have inA : g '' (Subtype.val ⁻¹' (p '' A)) ⊆ A := by
      rintro _ ⟨⟨_,hz⟩,⟨y,hy,rfl⟩,rfl⟩
      rw [fix y (.inl (subset_closure hy))]
      exact hy
    intro x hx
    let y : U := ⟨p x,sub (.inr hx)⟩
    have hy : y ∈ closure (Subtype.val ⁻¹' (p '' A)) :=
      ho.isOpenMap_subtype_val.preimage_closure_subset_closure_preimage
        (inc (mem_image_of_mem _ hx))
    have hxy : g y ∈ closure A :=
      closure_mono inA (image_closure_subset_closure_image hg (mem_image_of_mem g hy))
    rw [← fix x (.inr hx)]
    exact hxy

theorem theorem_7_19_complex {I : Type} [Fintype I] (n : ℕ)
    (p : X → Y) (hp : IsCoveringMap p) (C : Cells I Y) (hC : CellComplex C univ)
    (all : Realization C univ = univ)
    (small : ∀ i, ∃ U : Set Y, IsOpen U ∧ closure (C.core i) ⊆ U ∧
      ∃ H : ↥(p ⁻¹' U) ≃ₜ U × Fin n, ∀ z, (H z).1.val = p z.val) :
    ∃ L : Cells (I × Fin n) X, ∃ hL : CellComplex L univ,
      Realization L univ = univ ∧
      (∀ j, L.dim j = C.dim j.1 ∧
        ∃ e : ↥(L.core j) ≃ₜ ↥(C.core j.1), ∀ x, (e x).val = p x.val) ∧
      Cellular L C p ∧
      CellEuler L univ hL = (n:ℤ) * CellEuler C univ hC := by
  have part (y : Y) : ∃! i, y ∈ C.core i := by
    simpa using (p064_l16 C hC y).mp (by rw [all]; trivial)
  obtain ⟨D,unique,chart,count⟩ := theorem_7_19_subordinate n p hp C.core C.dim part
    (fun i => by
      obtain ⟨U,_,hs,h⟩ := small i
      exact ⟨U,fun _ hy => hs (subset_closure hy),h⟩)
  have base (i) := hC.2.1 i (mem_univ _)
  have model (j) : Nonempty (D j ≃ₜ Disc (C.dim j.1)) := by
    obtain ⟨e,_⟩ := chart j
    obtain ⟨f⟩ := (base j.1).1.1
    exact ⟨e.trans f⟩
  have conn (j) : IsConnected (D j) := by
    obtain ⟨e⟩ := model j
    exact isConnected_iff_connectedSpace.mpr
      (e.connectedSpace_iff.mpr (Subtype.connectedSpace (Metric.isConnected_ball one_pos)))
  have image (j) : p '' D j = C.core j.1 := by
    obtain ⟨e,he⟩ := chart j
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      rw [← he ⟨x,hx⟩]; exact (e ⟨x,hx⟩).property
    · intro hy
      exact ⟨_,(e.symm ⟨y,hy⟩).property,by
        rw [← he (e.symm ⟨y,hy⟩),e.apply_symm_apply]⟩
  let L : Cells (I × Fin n) X := {
    dim := fun j => C.dim j.1
    core := D
    faces := fun j => {k | C.dim k.1 < C.dim j.1 ∧ D k ⊆ closure (D j)} }
  have disjoint {j k} (h : j ≠ k) : Disjoint (D j) (D k) :=
    disjoint_left.mpr fun x hj hk => h ((unique x).unique hj hk)
  have data (j) : CellData L j := by
    refine ⟨model j,Set.toFinite _,fun k hk => ⟨hk.1,?_⟩,?_⟩
    · intro m hm
      exact ⟨hm.1.trans hk.1,hm.2.trans (closure_minimal hk.2 isClosed_closure)⟩
    · change closure (D j) \ D j = ⋃ k ∈ L.faces j, D k
      ext x
      simp only [mem_sdiff,mem_iUnion]
      constructor
      · rintro ⟨hx,hout⟩
        obtain ⟨k,hk,_⟩ := unique x
        have hx' : p x ∈ closure (C.core j.1) := by
          rw [← image j]; exact image_closure_subset_closure_image hp.continuous (mem_image_of_mem _ hx)
        have hk' : p x ∈ C.core k.1 := by rw [← image k]; exact mem_image_of_mem _ hk
        have inc : C.core k.1 ⊆ closure (C.core j.1) ∧
            (k.1 = j.1 ∨ C.dim k.1 < C.dim j.1) := by
          rcases (p062_l24 C (base j.1) _).mp hx' with h|⟨i,hi,h⟩
          · have e := (part _).unique hk' h
            exact ⟨by rw [e]; exact subset_closure,.inl e⟩
          · have e := (part _).unique hk' h
            rw [e]
            exact ⟨fun y hy => (p062_l24 C (base j.1) y).mpr (.inr ⟨i,hi,hy⟩),
              .inr ((base j.1).1.2.2.1 i hi).1⟩
        obtain ⟨U,ho,hs,H,hH⟩ := small j.1
        obtain ⟨inj,sub⟩ := sameSheet hp.continuous (conn j) (conn k) ⟨x,hx,hk⟩
          (by rw [image,image]; exact inc.1) ho (by rw [image]; exact hs) H hH
        refine ⟨k,⟨inc.2.resolve_left ?_,sub⟩,hk⟩
        intro e
        rw [e,← image j] at hk'
        obtain ⟨z,hz,he⟩ := hk'
        exact hout (inj (.inl (subset_closure hz)) (.inl hx) he ▸ hz)
      · rintro ⟨k,hk,hx⟩
        exact ⟨hk.2 hx,disjoint_left.mp (disjoint (show k ≠ j from
          fun e => (ne_of_lt hk.1) (congrArg L.dim e))) hx⟩
  have complex : CellComplex L univ :=
    ⟨finite_univ,fun j _ => ⟨data j,fun k _ => data k,fun _ _ _ _ h => disjoint h⟩,
      fun _ _ _ _ => trivial,fun _ _ _ _ h => disjoint h⟩
  refine ⟨L,complex,?_,fun j => ⟨rfl,chart j⟩,
    ⟨hp.continuous,fun j => ⟨j.1,image j,le_rfl⟩⟩,?_⟩
  · ext x
    rw [p064_l16 L complex]
    simpa [L] using unique x
  · simpa only [CellEuler,definition_5_9,Set.Finite.toFinset_univ,L] using count
abbrev EulerOfSubordinateLiftedComplex := @theorem_7_19_complex

end
end Kinsey.TopologyOfSurfaces.Chapter07
