import Bruckner.ElementaryRealAnalysis.Chapter11.Connected
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Logic.Denumerable
import Mathlib.Topology.DerivedSet
import Mathlib.Topology.DiscreteSubset
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.TietzeExtension

/-! §13.6, Exercise 44. The unique accumulation point determines the
subspace topology, but not the embedding in the real line. -/

noncomputable section
namespace Bruckner.ElementaryRealAnalysis.Chapter13

open Set Filter Chapter11
open scoped Topology

variable {X Y : Set ℝ}

private theorem oneLimitCountable {a : ℝ} (hu : ∀ z, AccPt z (𝓟 X) → z = a) :
    _root_.Countable X := by
  let S := X \ {a}
  letI : DiscreteTopology S := discreteTopology_of_noAccPts fun z hz h =>
    hz.2 (hu z (h.mono (principal_mono.mpr sdiff_subset)))
  have hs : S.Countable := TopologicalSpace.separableSpace_iff_countable.mp inferInstance
  refine Set.Countable.mono (s₁ := X) ?_ (hs.insert a)
  intro z hz
  rcases eq_or_ne z a with h | h
  · exact Or.inl h
  · exact Or.inr ⟨hz, h⟩

private theorem closedInOneLimit (hX : IsCompact X) (a : X)
    (hu : ∀ z, AccPt z (𝓟 X) → z = a.val) (S : Set X) :
    IsClosed S ↔ a ∈ S ∨ S.Finite := by
  have hsub : Subtype.val '' S ⊆ X := by
    rintro _ ⟨x, _, rfl⟩
    exact x.property
  constructor
  · intro hs
    by_cases hf : (Subtype.val '' S).Finite
    · exact Or.inr (hf.of_finite_image Subtype.val_injective.injOn)
    have hk := hX.of_isClosed_subset (hX.isClosed.isClosedMap_subtype_val S hs) hsub
    have hi : (Subtype.val '' S).Infinite := hf
    obtain ⟨_, ⟨x, hx, rfl⟩, hacc⟩ :=
      hi.exists_accPt_of_subset_isCompact hk (Subset.refl _)
    have he : x = a := Subtype.ext (hu _ (hacc.mono (principal_mono.mpr hsub)))
    exact Or.inl (he ▸ hx)
  · rintro (ha | hf)
    · apply hX.isClosed.isClosedEmbedding_subtypeVal.isClosed_iff_image_isClosed.mpr
      refine isClosed_iff_accPt.mpr (fun z hz => ?_)
      exact ⟨a, ha, (hu z (hz.mono (principal_mono.mpr hsub))).symm⟩
    · exact hf.isClosed

theorem exercise_13_6_44_a (hcX : IsClosed X) (hbX : Bornology.IsBounded X)
    (hx : ∃! x, AccPt x (𝓟 X)) (hcY : IsClosed Y) (hbY : Bornology.IsBounded Y)
    (hy : ∃! y, AccPt y (𝓟 Y)) : Nonempty (X ≃ₜ Y) := by
  classical
  obtain ⟨x, hx, hux⟩ := hx
  obtain ⟨y, hy, huy⟩ := hy
  let a : X := ⟨x, isClosed_iff_accPt.mp hcX x hx⟩
  let b : Y := ⟨y, isClosed_iff_accPt.mp hcY y hy⟩
  have hkX := Metric.isCompact_iff_isClosed_bounded.mpr ⟨hcX, hbX⟩
  have hkY := Metric.isCompact_iff_isClosed_bounded.mpr ⟨hcY, hbY⟩
  letI : CompactSpace X := isCompact_iff_compactSpace.mp hkX
  letI : _root_.Countable X := oneLimitCountable hux
  letI : _root_.Countable Y := oneLimitCountable huy
  letI : _root_.Infinite X := Set.infinite_coe_iff.mpr (Set.Infinite.of_accPt hx)
  letI : _root_.Infinite Y := Set.infinite_coe_iff.mpr (Set.Infinite.of_accPt hy)
  obtain ⟨e⟩ := (inferInstance : Nonempty (X ≃ Y))
  let f := e.trans (Equiv.swap (e a) b)
  have he : f a = b := Equiv.swap_apply_left _ _
  refine ⟨Continuous.homeoOfEquivCompactToT2 (f := f) (continuous_iff_isClosed.mpr ?_)⟩
  intro S hs
  apply (closedInOneLimit hkX a hux _).mpr
  rcases (closedInOneLimit hkY b huy S).mp hs with h | h
  · exact Or.inl (show f a ∈ S by rwa [he])
  · exact Or.inr (h.preimage f.injective.injOn)

abbrev ClosedBoundedOneLimitSubspacesHomeomorphic := @exercise_13_6_44_a

/-- Note 329. An ambient map cannot send a right-only accumulation point
to one approached from both sides, even if the map reverses order. -/
theorem note_329 {a b : ℝ} (ha : AccPt a (𝓟 X))
    (hl : ¬ AccPt a (𝓟 (X ∩ Iio a))) (hb : ∀ z, AccPt z (𝓟 Y) → z = b)
    (hbl : AccPt b (𝓟 (Y ∩ Iio b))) (hbr : AccPt b (𝓟 (Y ∩ Ioi b))) :
    ¬ ∃ e : ℝ ≃ₜ ℝ, e '' X = Y := by
  rintro ⟨e, he⟩
  have heab : e a = b := by
    have h := ha.map e.continuous.continuousAt e.injective
    rw [map_principal, he] at h
    exact hb _ h
  have hba : e.symm b = a := by rw [← heab, e.symm_apply_apply]
  have hmem {z : ℝ} (hz : z ∈ Y) : e.symm z ∈ X := by
    rw [← he, e.image_eq_preimage_symm] at hz
    exact hz
  apply hl
  rcases e.symm.continuous.strictMono_of_inj e.symm.injective with hm | hm
  · have h := hbl.map e.symm.continuous.continuousAt e.symm.injective
    rw [map_principal, hba] at h
    apply h.mono
    apply principal_mono.mpr
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨hmem hz.1, (hm hz.2).trans_eq hba⟩
  · have h := hbr.map e.symm.continuous.continuousAt e.symm.injective
    rw [map_principal, hba] at h
    apply h.mono
    apply principal_mono.mpr
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨hmem hz.1, (hm hz.2).trans_eq hba⟩

abbrev UnilateralAndBilateralAccumulationObstruction := @note_329

private theorem onlyLimitOfSequence {u : ℕ → ℝ} (h : Tendsto u atTop (𝓝 0))
    (z : ℝ) (hz : AccPt z (𝓟 (insert 0 (range u)))) : z = 0 := by
  by_contra hne
  obtain ⟨U, V, hU, hV, hd⟩ := t2_separation_nhds hne
  have he : ∀ᶠ n in atTop, u n ∈ V := h.eventually (eventually_mem_set.mpr hV)
  rw [← Nat.cofinite_eq_atTop, eventually_cofinite] at he
  refine Set.Infinite.of_accPt (hz.nhds_inter hU) ?_
  refine (he.image u).subset ?_
  rintro x ⟨hx, rfl | ⟨n, rfl⟩⟩
  · exact (Set.disjoint_left.mp hd hx (mem_of_mem_nhds hV)).elim
  · exact ⟨n, fun hn => Set.disjoint_left.mp hd hx hn, rfl⟩

private theorem limitOfTermsIn {u : ℕ → ℝ} (hu : Tendsto u atTop (𝓝 0))
    (hne : ∀ n, u n ≠ 0) (hmem : ∀ n, u n ∈ X) : AccPt 0 (𝓟 X) := by
  refine accPt_iff_nhds.mpr fun U hU => ?_
  obtain ⟨n, hn⟩ := (hu.eventually (eventually_mem_set.mpr hU)).exists
  exact ⟨u n, ⟨hn, hmem n⟩, hne n⟩

theorem exercise_13_6_44_b :
    ∃ X Y : Set ℝ, IsClosed X ∧ Bornology.IsBounded X ∧ (∃! x, AccPt x (𝓟 X)) ∧
      IsClosed Y ∧ Bornology.IsBounded Y ∧ (∃! y, AccPt y (𝓟 Y)) ∧
      ¬ ∃ e : ℝ ≃ₜ ℝ, e '' X = Y := by
  let u := fun n : ℕ => 1 / ((n : ℝ) + 1)
  let v := fun n => -u n
  let A := insert 0 (range u)
  let B := insert 0 (range v)
  have hu : Tendsto u atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hv : Tendsto v atTop (𝓝 0) := by simpa [v] using hu.neg
  have hp (n : ℕ) : 0 < u n := by unfold u; positivity
  have hn (n : ℕ) : v n < 0 := neg_neg_of_pos (hp n)
  have hA : AccPt 0 (𝓟 A) := limitOfTermsIn hu (fun n => (hp n).ne')
    (fun n => Or.inr (mem_range_self n))
  have hAk : IsCompact A := hu.isCompact_insert_range
  have hYk : IsCompact (A ∪ B) := hAk.union hv.isCompact_insert_range
  have hY : AccPt 0 (𝓟 (A ∪ B)) := hA.mono (principal_mono.mpr subset_union_left)
  have hy : ∀ z, AccPt z (𝓟 (A ∪ B)) → z = 0 := by
    intro z hz
    change z ∈ derivedSet (A ∪ B) at hz
    rw [derivedSet_union] at hz
    exact hz.elim (onlyLimitOfSequence hu z) (onlyLimitOfSequence hv z)
  refine ⟨A, A ∪ B, hAk.isClosed, hAk.isBounded, ⟨0, hA, onlyLimitOfSequence hu⟩,
    hYk.isClosed, hYk.isBounded, ⟨0, hY, hy⟩, note_329 hA ?_ hy ?_ ?_⟩
  · intro h
    obtain ⟨z, ⟨_, hz, hz'⟩, _⟩ := accPt_iff_nhds.mp h univ univ_mem
    rcases hz with rfl | ⟨n, rfl⟩
    · exact lt_irrefl (0 : ℝ) (Set.mem_Iio.mp hz')
    · exact (hp n).not_ge (le_of_lt hz')
  · exact limitOfTermsIn hv (fun n => (hn n).ne)
      (fun n => ⟨Or.inr (Or.inr (mem_range_self n)), hn n⟩)
  · exact limitOfTermsIn hu (fun n => (hp n).ne')
      (fun n => ⟨Or.inl (Or.inr (mem_range_self n)), hp n⟩)

abbrev OneSidedAndTwoSidedSequencesNotAmbientlyEquivalent := exercise_13_6_44_b

private def verticalShear (f : C(ℝ, ℝ)) : Rn 2 ≃ₜ Rn 2 where
  toFun p := !₂[p 0, p 1 + f (p 0)]
  invFun p := !₂[p 0, p 1 - f (p 0)]
  left_inv p := by
    change (!₂[p 0, p 1 + f (p 0) - f (p 0)] : Rn 2) = p
    rw [add_sub_cancel_right, ConnectedAux.eta]
  right_inv p := by
    change (!₂[p 0, p 1 - f (p 0) + f (p 0)] : Rn 2) = p
    rw [sub_add_cancel, ConnectedAux.eta]
  continuous_toFun := ConnectedAux.pair.comp ((ConnectedAux.coord 0).prodMk
    ((ConnectedAux.coord 1).add (f.continuous.comp (ConnectedAux.coord 0))))
  continuous_invFun := ConnectedAux.pair.comp ((ConnectedAux.coord 0).prodMk
    ((ConnectedAux.coord 1).sub (f.continuous.comp (ConnectedAux.coord 0))))

private def exchangeAxes : Rn 2 ≃ₜ Rn 2 where
  toFun p := !₂[p 1, p 0]
  invFun p := !₂[p 1, p 0]
  left_inv p := ConnectedAux.eta p
  right_inv p := ConnectedAux.eta p
  continuous_toFun := ConnectedAux.pair.comp ((ConnectedAux.coord 1).prodMk (ConnectedAux.coord 0))
  continuous_invFun := ConnectedAux.pair.comp ((ConnectedAux.coord 1).prodMk (ConnectedAux.coord 0))

private theorem extendRealMap (hc : IsClosed X) (e : X ≃ₜ Y) :
    ∃ f : C(ℝ, ℝ), ∀ x : X, f x.val = (e x).val := by
  let g : C(X, ℝ) := ⟨fun x => (e x).val, continuous_subtype_val.comp e.continuous⟩
  obtain ⟨f, hf⟩ := ContinuousMap.exists_restrict_eq hc g
  exact ⟨f, fun x => congrArg (fun k : C(X, ℝ) => k x) hf⟩

/-- Lift the first set onto the graph of an extension, exchange axes,
then straighten the graph using an extension of the inverse. -/
theorem exercise_13_6_44_c (hcX : IsClosed X) (hbX : Bornology.IsBounded X)
    (hx : ∃! x, AccPt x (𝓟 X)) (hcY : IsClosed Y) (hbY : Bornology.IsBounded Y)
    (hy : ∃! y, AccPt y (𝓟 Y)) :
    ∃ H : Rn 2 ≃ₜ Rn 2,
      H '' ((fun x : ℝ => (!₂[x, 0] : Rn 2)) '' X) =
        (fun y : ℝ => (!₂[y, 0] : Rn 2)) '' Y := by
  obtain ⟨e⟩ := exercise_13_6_44_a hcX hbX hx hcY hbY hy
  obtain ⟨f, hf⟩ := extendRealMap hcX e
  obtain ⟨g, hg⟩ := extendRealMap hcY e.symm
  let H := (verticalShear f).trans (exchangeAxes.trans (verticalShear g).symm)
  have h (x : X) : H !₂[x.val, 0] = !₂[(e x).val, 0] := by
    change (!₂[0 + f x.val, x.val - g (0 + f x.val)] : Rn 2) = _
    rw [zero_add, hf x, hg (e x), e.symm_apply_apply, sub_self]
  refine ⟨H, Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨_, (e ⟨x, hx⟩).property, (h ⟨x, hx⟩).symm⟩
  · rintro _ ⟨y, hy, rfl⟩
    let x := e.symm ⟨y, hy⟩
    refine ⟨_, ⟨x.val, x.property, rfl⟩, ?_⟩
    simpa only [x, e.apply_symm_apply] using h x

abbrev PlaneCarriesOneLimitAxisSetsOntoEachOther := @exercise_13_6_44_c

end Bruckner.ElementaryRealAnalysis.Chapter13
