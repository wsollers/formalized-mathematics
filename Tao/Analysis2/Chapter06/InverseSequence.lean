import Tao.Analysis2.Chapter06.InverseNeighborhoods

/-! PDF 152–153. Test the normalized inverse on a sequence u
tending to zero in the punctured target. Its preimages tend
to zero and the quotient of lengths is bounded by two. The
original derivative therefore controls the inverse remainder. -/

namespace Tao.Analysis2.Chapter06

noncomputable section

open Set Metric Function Filter Topology

variable {n : ℕ} [NeZero n] {E U V : Set (RowVector n)} {r : ℝ}
variable {f g : RowVector n → RowVector n} {A : RowVector n → RowVector n → RowVector n}

theorem p152_l34 (h : InverseNeighborhoods E f 0 U V g) (hz : f 0 = 0) :
    g 0 = 0 ∧ ∀ z, relativeError g id 0 z = ‖g z-z‖/‖z‖ := by
  have he := h.inverse.1 h.point
  rw [hz] at he
  exact ⟨he,fun z => by simp [relativeError,he]⟩

abbrev NormalizedInverseError := @p152_l34

theorem p152_l48 (h : InverseNeighborhoods E f 0 U V g) (hz : f 0 = 0)
    (hs : U ⊆ ball 0 r) (hb : halfPerturbation (subtractIdentity f) r)
    {z : RowVector n} (hz' : z ∈ V \ {0}) :
    g z ∈ U \ {0} ∧ f (g z) = z ∧ 1/2 * ‖g z‖ ≤ ‖z‖ ∧ ‖z‖ ≤ 3/2 * ‖g z‖ ∧
      ‖g z‖/‖z‖ ≤ 2 := by
  have he := h.inverse.2 hz'.1
  have hu := h.mapsBack hz'.1
  have hv := (p152_l16 hb hz (hs hu)).2
  rw [he] at hv
  have hn : g z ≠ 0 := fun e => hz'.2 (he.symm.trans ((congrArg f e).trans hz))
  refine ⟨⟨hu,hn⟩,he,hv.1,hv.2,?_⟩
  rw [div_le_iff₀ (norm_pos_iff.mpr (show z ≠ 0 from hz'.2))]
  linarith [hv.1]

abbrev NormalizedPreimageBounds := @p152_l48

theorem p152_l52 (h : InverseNeighborhoods E f 0 U V g) (hz : f 0 = 0)
    (hs : U ⊆ ball 0 r) (hb : halfPerturbation (subtractIdentity f) r)
    {u : ℕ → RowVector n} (hu : Tendsto u atTop (𝓝[V \ {0}] 0)) :
    Tendsto (g ∘ u) atTop (𝓝[E \ {0}] 0) := by
  have ht : Tendsto u atTop (𝓝 0) := hu.mono_right nhdsWithin_le_nhds
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
  · rw [tendsto_zero_iff_norm_tendsto_zero]
    have hv := ht.norm.const_mul 2
    rw [norm_zero,mul_zero] at hv
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hv
    · exact .of_forall fun _ => norm_nonneg _
    filter_upwards [hu.eventually self_mem_nhdsWithin] with k hk
    have he := (p152_l48 h hz hs hb hk).2.2.1
    simp only [Function.comp_apply]
    linarith
  · filter_upwards [hu.eventually self_mem_nhdsWithin] with k hk
    have he := (p152_l48 h hz hs hb hk).1
    exact ⟨h.subset he.1,he.2⟩

abbrev PreimageSequenceTendsToZero := @p152_l52

theorem p153_l09 (h : InverseNeighborhoods E f 0 U V g) (hz : f 0 = 0)
    (hs : U ⊆ ball 0 r) (hb : halfPerturbation (subtractIdentity f) r)
    (hd : HasTotalDerivative E f 0 id)
    {u : ℕ → RowVector n} (hu : Tendsto u atTop (𝓝[V \ {0}] 0)) :
    Tendsto (relativeError g id 0 ∘ u) atTop (𝓝 0) := by
  have ht := hd.2.2.2.comp (p152_l52 h hz hs hb hu)
  have hv := ht.mul_const 2
  rw [zero_mul] at hv
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hv
  · exact .of_forall fun _ => div_nonneg (norm_nonneg _) (norm_nonneg _)
  filter_upwards [hu.eventually self_mem_nhdsWithin] with k hk
  obtain ⟨hg,he,_,_,hr⟩ := p152_l48 h hz hs hb hk
  simp only [Function.comp_apply,(p152_l34 h hz).2]
  have hn := norm_ne_zero_iff.mpr (show g (u k) ≠ 0 from hg.2)
  rw [relativeError,hz,zero_add,sub_zero,he,id_eq,norm_sub_rev (g (u k))]
  apply le_trans _ (mul_le_mul_of_nonneg_left hr (by positivity))
  rw [← mul_div_assoc,div_mul_cancel₀ _ hn]

abbrev InverseRelativeErrorLimit := @p153_l09

theorem p152_l40 (h : InverseNeighborhoods E f 0 U V g) (hz : f 0 = 0)
    (hs : U ⊆ ball 0 r) (hb : halfPerturbation (subtractIdentity f) r)
    (hd : HasTotalDerivative E f 0 id) : HasTotalDerivative V g 0 id := by
  have hu : (0 : RowVector n) ∈ V := by rw [← hz]; exact h.value
  refine ⟨hu,interiorAccumulation (by rwa [h.target.interior_eq]),(example_6_1_9 n).2.2,?_⟩
  exact tendsto_iff_seq_tendsto.mpr (fun _ => p153_l09 h hz hs hb hd)

abbrev NormalizedInverseDerivative := @p152_l40

theorem p151_l11 (h : DerivativeField E f A) (hz : f 0 = 0)
    (hd : HasTotalDerivative E f 0 id) :
    ∃ U V g, InverseNeighborhoods E f 0 U V g ∧ HasTotalDerivative V g 0 id := by
  obtain ⟨hg,_,ha,_⟩ := p151_l13 h hz hd
  obtain ⟨r,hr,hs,hu⟩ := p151_l17 hg hd.1 ha
  have hb := p152_l10 hg hs hu
  have hi := p152_l24 h hs hr hz hb
  exact ⟨_,_,_,hi,p152_l40 hi hz inter_subset_left hb hd⟩

abbrev NormalizedInverseFunction := @p151_l11

end

end Tao.Analysis2.Chapter06
