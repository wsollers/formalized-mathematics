import Kinsey.TopologyOfSurfaces.Chapter10.SphereComplements
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph

/-! The Jordan-Brouwer separation theorem. -/

namespace Kinsey.TopologyOfSurfaces.Chapter10
open Set Topology Metric Bornology Module Chapter02 Removal
noncomputable section

lemma puncture_connected {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (rank : 1 < Module.rank ℝ E) {U : Set E} (hU : IsOpen U) (hc : IsPreconnected U) (q : E) :
    IsPreconnected (U \ {q}) := by
  by_cases hq : q ∈ U
  swap
  · rwa [sdiff_singleton_eq_self hq]
  obtain ⟨r,hr,sub⟩ := Metric.isOpen_iff.mp hU q hq
  have ringed : IsPreconnected (ball q r \ {q}) := by
    let g := OpenPartialHomeomorph.univBall q r
    have k := (isConnected_compl_singleton_of_one_lt_rank rank (0:E)).isPreconnected.image g
      (OpenPartialHomeomorph.continuous_univBall q r).continuousOn
    have s : g.source = univ := OpenPartialHomeomorph.univBall_source q r
    have inj : Function.Injective g := fun x y h =>
      g.injOn (by rw [s]; trivial) (by rw [s]; trivial) h
    have full : g '' univ = ball q r := by
      rw [← s,g.image_source_eq_target]
      exact OpenPartialHomeomorph.univBall_target q hr
    rwa [compl_eq_univ_sdiff,image_sdiff inj,full,image_singleton,
      OpenPartialHomeomorph.univBall_apply_zero] at k
  have oU : IsOpen (U \ {q}) := hU.sdiff isClosed_singleton
  have inB : ball q r \ {q} ⊆ U \ {q} := sdiff_subset_sdiff_left sub
  have side {P Q : Set E} (hP : IsOpen P) (hQ : IsOpen Q) (cover : U \ {q} ⊆ P ∪ Q)
      (d : U \ {q} ∩ (P ∩ Q) = ∅) (inP : ball q r \ {q} ⊆ P) : U \ {q} ⊆ P ∨ U \ {q} ⊆ Q := by
    have all : U ⊆ (P ∪ ball q r) ∪ (Q ∩ (U \ {q})) := fun x hx => by
      by_cases e : x = q
      · exact Or.inl (Or.inr (e ▸ mem_ball_self hr))
      · exact (cover ⟨hx,e⟩).elim (fun h => Or.inl (Or.inl h)) fun h => Or.inr ⟨h,hx,e⟩
    have apart : U ∩ ((P ∪ ball q r) ∩ (Q ∩ (U \ {q}))) = ∅ := by
      refine eq_empty_iff_forall_notMem.mpr ?_
      rintro x ⟨_,h,hQ,hx⟩
      have : x ∈ P := h.elim id fun h => inP ⟨h,hx.2⟩
      exact eq_empty_iff_forall_notMem.mp d x ⟨hx,this,hQ⟩
    rcases isPreconnected_iff_subset_of_disjoint.mp hc _ _ (hP.union isOpen_ball) (hQ.inter oU)
      all apart with h | h
    · exact Or.inl fun x hx => (h hx.1).elim id fun h => inP ⟨h,hx.2⟩
    · exact Or.inr fun x hx => (h hx.1).1
  refine isPreconnected_iff_subset_of_disjoint.mpr fun P Q hP hQ cover d => ?_
  rcases isPreconnected_iff_subset_of_disjoint.mp ringed P Q hP hQ (inB.trans cover)
    (subset_empty_iff.mp ((inter_subset_inter_left _ inB).trans d.le)) with h | h
  · exact side hP hQ cover d h
  · exact (side hQ hP (by rwa [union_comm]) (by rwa [inter_comm Q P]) h).symm

/-- The complement of C has exactly two components, A unbounded and B bounded. -/
def Divides {n : ℕ} (C A B : Set (Point n)) :=
  Cᶜ = A ∪ B ∧ Disjoint A B ∧ A.Nonempty ∧ B.Nonempty ∧ ¬ IsBounded A ∧ IsBounded B ∧
    (∀ x ∈ A, connectedComponentIn Cᶜ x = A) ∧ ∀ x ∈ B, connectedComponentIn Cᶜ x = B

lemma divides_of {n : ℕ} {C A B : Set (Point n)} (split : Cᶜ = A ∪ B) (d : Disjoint A B)
    (a : IsOpen A) (b : IsOpen B) (ha : IsConnected A) (hb : IsConnected B)
    (ua : ¬ IsBounded A) (ub : IsBounded B) : Divides C A B := by
  refine ⟨split,d,ha.1,hb.1,ua,ub,fun x hx => ?_,fun x hx => ?_⟩
  · have sub : A ⊆ Cᶜ := by rw [split]; exact subset_union_left
    exact Subset.antisymm (isPreconnected_connectedComponentIn.subset_left_of_subset_union a b d
      ((connectedComponentIn_subset _ _).trans split.le) ⟨x,mem_connectedComponentIn (sub hx),hx⟩)
      (ha.2.subset_connectedComponentIn hx sub)
  · have sub : B ⊆ Cᶜ := by rw [split]; exact subset_union_right
    exact Subset.antisymm (isPreconnected_connectedComponentIn.subset_right_of_subset_union a b d
      ((connectedComponentIn_subset _ _).trans split.le) ⟨x,mem_connectedComponentIn (sub hx),hx⟩)
      (hb.2.subset_connectedComponentIn hx sub)

-- 2 ≤ n: added because of Errata Kinsey-006.
theorem theorem_10_15_corrected {n : ℕ} (hn : 2 ≤ n) {S : Set (Point n)} (h : Nonempty (S ≃ₜ Skin n)) :
    ∃ A B, Divides S A B := by
  obtain ⟨h⟩ := h
  have rank : 1 < Module.rank ℝ (Point n) :=
    Module.one_lt_rank_of_one_lt_finrank (by simp [Point]; omega)
  have : Nontrivial (Point n) := Module.nontrivial_of_finrank_pos (R := ℝ) (by simp [Point]; omega)
  obtain ⟨v,hv⟩ := NormedSpace.sphere_nonempty (x := (0 : Point (n+1))) (r := 1) |>.mpr zero_le_one
  let v : Skin (n+1) := ⟨v,hv⟩
  let σ := wrap v
  have open' : IsOpenEmbedding σ := wrap_open v
  have miss (x) : σ x ≠ v := fun e => by
    have m : σ x ∈ ({v}ᶜ : Set (Skin (n+1))) := wrap_range v ▸ mem_range_self x
    exact m e
  let f : Skin n → Skin (n+1) := fun x => σ (h.symm x).1
  have fc : Continuous f := open'.continuous.comp (continuous_subtype_val.comp h.symm.continuous)
  have fi : Function.Injective f := open'.injective.comp (Subtype.val_injective.comp h.symm.injective)
  have fr : range f = σ '' S := by
    ext y
    constructor
    · rintro ⟨x,rfl⟩; exact ⟨_,(h.symm x).2,rfl⟩
    · rintro ⟨x,hx,rfl⟩; exact ⟨h ⟨x,hx⟩,by simp [f]⟩
  have clopen : IsClosed (range f) := (isCompact_range fc).isClosed
  obtain ⟨w0,hw0⟩ := NormedSpace.sphere_nonempty (x := (0 : Point n)) (r := 1) |>.mpr zero_le_one
  let w : Skin (n+1) := f ⟨w0,hw0⟩
  have wv : w ≠ v := miss _
  obtain ⟨P,M,split,d,oP,oM,cP,cM⟩ := class_pieces clopen.isOpen_compl
    (removed_sphere (R := ℤ) 0 n fc fi)
  have main {P M : Set (Skin (n+1))} (split : (range f)ᶜ = P ∪ M) (d : Disjoint P M) (oP : IsOpen P)
      (oM : IsOpen M) (cP : IsConnected P) (cM : IsConnected M) (inM : v ∈ M) :
      ∃ A B, Divides S A B := by
    have back : σ ⁻¹' (range f)ᶜ = Sᶜ := by
      rw [fr,preimage_compl,preimage_image_eq _ open'.injective]
    have outside : σ ⁻¹' M ∪ σ ⁻¹' P = Sᶜ := by rw [← preimage_union,union_comm,← split,back]
    have onP : σ '' (σ ⁻¹' P) = P := by
      rw [image_preimage_eq_inter_range,wrap_range]
      exact inter_eq_left.mpr fun x hx e => disjoint_left.mp d hx (by rwa [show x = v from e])
    have onM : σ '' (σ ⁻¹' M) = M \ {v} := by
      rw [image_preimage_eq_inter_range,wrap_range]; rfl
    have small : IsBounded (σ ⁻¹' Mᶜ) := by
      refine IsCompact.isBounded ((open'.isInducing.isCompact_preimage_iff ?_).mpr
        oM.isClosed_compl.isCompact)
      rw [wrap_range]
      exact fun x hx e => hx (by rwa [show x = v from e])
    have large : ¬ IsBounded (σ ⁻¹' M) := fun b => by
      have u := b.union small
      rw [← preimage_union,union_compl_self,preimage_univ] at u
      exact NormedSpace.unbounded_univ ℝ (Point n) u
    have join : IsPreconnected (M \ {v}) := by
      have away : M ⊆ range (wrap w) := by
        rw [wrap_range]
        intro x hx e
        have : w ∈ (range f)ᶜ := split ▸ Or.inr ((show x = w from e) ▸ hx)
        exact this (mem_range_self _)
      obtain ⟨q,hq⟩ := away inM
      have e : wrap w '' (wrap w ⁻¹' M) = M := image_preimage_eq_of_subset away
      have k := puncture_connected rank (oM.preimage (wrap_open w).continuous)
        ((wrap_open w).isInducing.isPreconnected_image.mp (by rw [e]; exact cM.isPreconnected)) q
      have l := k.image _ (wrap_open w).continuous.continuousOn
      rwa [image_sdiff (wrap_open w).injective,e,image_singleton,hq] at l
    refine ⟨σ ⁻¹' M,σ ⁻¹' P,divides_of outside.symm (d.symm.preimage σ) (oM.preimage open'.continuous)
      (oP.preimage open'.continuous) ⟨?_,open'.isInducing.isPreconnected_image.mp (by rwa [onM])⟩
      ⟨?_,open'.isInducing.isPreconnected_image.mp (by rw [onP]; exact cP.isPreconnected)⟩ large
      (small.subset fun x hx hM => disjoint_left.mp d hx hM)⟩
    · exact nonempty_iff_ne_empty.mpr fun e => large (by rw [e]; exact isBounded_empty)
    · exact image_nonempty.mp (by rw [onP]; exact cP.nonempty)
  have hv' : v ∈ (range f)ᶜ := fun ⟨x,hx⟩ => miss _ hx
  rcases split ▸ hv' with i | i
  · exact main (by rw [split,union_comm]) d.symm oM oP cM.isConnected cP.isConnected i
  · exact main split d oP oM cP.isConnected cM.isConnected i
abbrev JordanBrouwerSeparation := @theorem_10_15_corrected

end
end Kinsey.TopologyOfSurfaces.Chapter10
