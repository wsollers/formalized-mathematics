import Laures.ABasicCourseInTopology.Chapter06.Counterexamples
import Laures.ABasicCourseInTopology.Chapter04.OnePoint
import Mathlib.Analysis.Normed.Module.Convex

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter06
open Set Topology Filter Chapter02 Chapter04
open scoped unitInterval
variable {X : Type*} [TopologicalSpace X]

theorem p118_l12 : LocallyPathConnectedSpace X ↔
    ∀ x : X, ∀ U ∈ 𝓝 x, ∃ V ∈ 𝓝 x, IsPathConnected V ∧ V ⊆ U := by
  constructor
  · intro h x U hu
    obtain ⟨V,⟨hv,hc⟩,hs⟩ := (path_connected_basis x).mem_iff.mp hu
    exact ⟨V,hv,hc,hs⟩
  · intro h
    constructor
    intro x
    rw [hasBasis_self]
    exact h x
abbrev LocallyJoinedCriterion := @p118_l12

theorem p118_l16 {n : ℕ} {U : Set (Rn n)} (h : IsOpen U) : LocallyPathConnectedSpace U :=
  h.locallyPathConnectedSpace
abbrev EuclideanOpenSpaces := @p118_l16

theorem p118_l17 {n : ℕ} (h : ∀ x : X, ∃ V ∈ 𝓝 x, ∃ U : Set (Rn n),
    IsOpen U ∧ Nonempty (V ≃ₜ U)) : LocallyPathConnectedSpace X := by
  apply p118_l12.mpr
  intro x W hw
  obtain ⟨V,hv,U,hu,⟨e⟩⟩ := h x
  letI := p118_l16 hu
  letI : LocallyPathConnectedSpace V := e.isOpenEmbedding.locallyPathConnectedSpace
  let v : V := ⟨x,mem_of_mem_nhds hv⟩
  obtain ⟨A,ha,hc,hs⟩ := p118_l12.mp ‹LocallyPathConnectedSpace V› v _
    (continuous_subtype_val.continuousAt.preimage_mem_nhds hw)
  have hn := IsEmbedding.subtypeVal.isInducing.image_mem_nhdsWithin ha
  rw [Subtype.range_val, nhdsWithin_eq_nhds.mpr hv] at hn
  exact ⟨_,hn,hc.image continuous_subtype_val,image_subset_iff.mpr hs⟩
abbrev LocallyEuclideanSpaces := @p118_l17

theorem p118_l20 [ConnectedSpace X] [LocallyPathConnectedSpace X] : PathConnectedSpace X :=
  PathConnectedSpace.of_locallyPathConnectedSpace
abbrev ConnectedLocallyJoined := @p118_l20

theorem p118_l22 [LocallyPathConnectedSpace X] (x : X) : IsClopen (pathComponent x) :=
  IsClopen.pathComponent x
abbrev ClopenPathComponents := @p118_l22

def p118_l15 : Set (ℝ × ℝ) := {z | z.1 ∈ reciprocalSet ∨ z.2 = 0}
abbrev Comb := p118_l15

theorem p118_l16_comb : IsPathConnected Comb := by
  have arm (z : ℝ × ℝ) (h : z ∈ Comb) : JoinedIn Comb (0,0) z := by
    have a : JoinedIn Comb (0,0) (z.1,0) :=
      JoinedIn.ofLine (f := fun t => (t*z.1,0)) (by fun_prop) (by simp) (by simp)
        (by rintro _ ⟨t,_,rfl⟩; exact Or.inr rfl)
    refine a.trans (JoinedIn.ofLine (f := fun t => (z.1,t*z.2)) (by fun_prop)
      (by simp) (by simp) ?_)
    rintro _ ⟨t,_,rfl⟩
    exact h.imp_right fun he => by simp [he]
  exact ⟨(0,0),Or.inr rfl,arm⟩
abbrev CombConnectedByPaths := p118_l16_comb

theorem p118_l16_notlocal : ¬ LocallyPathConnectedSpace Comb := by
  intro h
  let o : Comb := ⟨(0,1),Or.inl (Or.inl rfl)⟩
  let W : Set Comb := {p | 0 < p.val.2}
  have ho : IsOpen W := isOpen_lt continuous_const continuous_subtype_val.snd
  obtain ⟨V,hv,hc,hs⟩ := p118_l12.mp h o W (ho.mem_nhds (show (0 : ℝ) < 1 from zero_lt_one))
  let p : ℕ → Comb := fun n => ⟨(1 / (n + 1 : ℝ),1),Or.inl (Or.inr ⟨n,rfl⟩)⟩
  have hp : Tendsto p atTop (𝓝 o) := tendsto_subtype_rng.mpr
    (tendsto_one_div_add_atTop_nhds_zero_nat.prodMk_nhds tendsto_const_nhds)
  obtain ⟨n,hn⟩ := (hp.eventually hv).exists
  have hi := hc.isConnected.image (fun z : Comb => z.val.1) continuous_subtype_val.fst.continuousOn
  let r : ℝ := 1 / ((n : ℝ) + 1 + 1/2)
  obtain ⟨z,hz,ez⟩ := hi.Icc_subset ⟨o,mem_of_mem_nhds hv,rfl⟩ ⟨p n,hn,rfl⟩
    (show r ∈ Icc 0 (1 / (n+1 : ℝ)) from ⟨by unfold r; positivity,
      one_div_le_one_div_of_le (by positivity) (by linarith)⟩)
  have he : r ∈ reciprocalSet := ez ▸ z.property.resolve_right (ne_of_gt (hs hz))
  rcases he with he | ⟨m,hm⟩
  · exact (show 0 < r by unfold r; positivity).ne' he
  · simp only [r,one_div,inv_inj] at hm
    rcases le_or_gt m n with h|h
    · linarith [show (m : ℝ) ≤ n by exact_mod_cast h]
    · linarith [show (n : ℝ) + 1 ≤ m by exact_mod_cast h]
abbrev CombNotLocallyJoined := p118_l16_notlocal

theorem figure_6_2_line : ConnectedSpace ℝ ∧ PathConnectedSpace ℝ ∧ LocallyConnectedSpace ℝ :=
  ⟨inferInstance,inferInstance,inferInstance⟩
abbrev RealLineConnectivity := figure_6_2_line

theorem figure_6_2_sum : LocallyConnectedSpace (ℝ ⊕ ℝ) ∧ ¬ ConnectedSpace (ℝ ⊕ ℝ) := by
  refine ⟨inferInstance,fun h => ?_⟩
  obtain ⟨f,hf,hl,hr⟩ := Chapter03.p051_l13 (X := ℝ) (Y := ℝ)
  exact Bool.false_ne_true.symm ((hl 0).symm.trans ((Chapter03.p051_l09 f hf _ _).trans (hr 0)))
abbrev TwoLinesConnectivity := figure_6_2_sum

theorem figure_6_2_cc [Uncountable X] (h : ∀ S : Set X, IsOpen S ↔ S = ∅ ∨ Sᶜ.Countable) :
    ConnectedSpace X ∧ LocallyConnectedSpace X ∧ ¬ PairwiseJoined X := by
  have conn (U : Set X) (ho : IsOpen U) (hn : U.Nonempty) : IsConnected U := by
    refine ⟨hn,fun A B ha hb _ hA hB => ?_⟩
    have hu := ((h U).mp ho).resolve_left hn.ne_empty
    have ca := ((h A).mp ha).resolve_left (hA.mono inter_subset_right).ne_empty
    have cb := ((h B).mp hb).resolve_left (hB.mono inter_subset_right).ne_empty
    by_contra e
    exact not_countable_univ (α := X) ((hu.union (ca.union cb)).mono (by
      intro x _
      by_contra hx
      simp only [mem_union,mem_compl_iff,not_or,not_not] at hx
      exact e ⟨x,hx⟩))
  refine ⟨connectedSpace_iff_univ.mpr (conn univ isOpen_univ univ_nonempty),
    Chapter03.p054_l29.mpr (fun x U hu => ?_),?_⟩
  · obtain ⟨V,hs,ho,hx⟩ := mem_nhds_iff.mp hu
    exact ⟨V,ho.mem_nhds hx,conn V ho ⟨x,hx⟩,hs⟩
  · intro hall
    obtain ⟨x,y,hne⟩ := exists_pair_ne X
    let p := (hall x y).somePath
    obtain ⟨D,hd,hD⟩ := TopologicalSpace.exists_countable_dense I
    have closed (S : Set X) (hs : S.Countable) : IsClosed S :=
      isOpen_compl_iff.mp ((h _).mpr (.inr (by simpa)))
    have hr : (range p).Countable := (hd.image p).mono (by
      rintro _ ⟨t,rfl⟩
      exact closure_minimal (subset_preimage_image p D)
        ((closed _ (hd.image p)).preimage p.continuous) (hD t))
    have c : IsClopen {t | p t = x} := by
      refine ⟨(closed _ (countable_singleton x)).preimage p.continuous,?_⟩
      rw [← isClosed_compl_iff,show {t | p t = x}ᶜ = p ⁻¹' (range p \ {x}) by
        ext t; simp [mem_range_self]]
      exact (closed _ (hr.mono diff_subset)).preimage p.continuous
    have endpoint : (1 : I) ∈ {t | p t = x} := by
      rw [c.eq_univ ⟨0,p.source⟩]
      exact mem_univ _
    exact hne (p.target.symm.trans endpoint).symm
abbrev CocountableConnectivity := @figure_6_2_cc

end Laures.ABasicCourseInTopology.Chapter06
