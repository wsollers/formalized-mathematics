import Kinsey.TopologyOfSurfaces.Chapter08.Approximation

namespace Kinsey.TopologyOfSurfaces.Chapter08
open Chapter07 Frame Set
open scoped Classical
noncomputable section

variable {X Y V W : Type} [TopologicalSpace X] [TopologicalSpace Y]
  [Fintype V] [Fintype W] {K : Frame X} {L : Frame Y}

def collect (g : V → W) (a : V → ℝ) (w : W) := ∑ v, if g v = w then a v else 0

lemma collectSum (g : V → W) (a : V → ℝ) : ∑ w, collect g a w = ∑ v, a v := by
  unfold collect
  rw [Finset.sum_comm]
  simp

lemma collectPos (g : K.V → W) (x : X) (w : W) :
    0 < collect g (K.w x) w ↔ w ∈ g '' K.support.face x := by
  unfold collect
  rw [Finset.sum_pos_iff_of_nonneg (by
    intro v _
    split
    · exact K.nn _ _
    · exact le_rfl)]
  simp only [Finset.mem_univ,true_and,Set.mem_image]
  apply exists_congr
  intro v
  change (0 < if g v = w then K.w x v else 0) ↔ v ∈ K.active x ∧ g v = w
  by_cases h : g v = w <;> simp [h]

lemma distribute (g : K.V → L.V) (x : X) (y : Y)
    (he : L.support.face y = g '' K.support.face x) :
    ∃ z, K.support.face z = K.support.face x ∧ collect g (K.w z) = L.w y := by
  let fiber := fun w => (K.active x).filter fun i => g i = w
  have live (w : L.V) : (fiber w).Nonempty ↔ 0 < L.w y w := by
    rw [← L.mem_active]
    change _ ↔ w ∈ L.support.face y
    rw [he]
    simp only [Set.mem_image,Finset.Nonempty,fiber,Finset.mem_filter] <;> rfl
  let b := fun w => L.w y w / (fiber w).card
  let a := fun i => if i ∈ K.active x then b (g i) else 0
  have eq : collect g a = L.w y := by
    funext w
    calc
      _ = ∑ i, if i ∈ fiber w then b w else 0 := by
        apply Finset.sum_congr rfl
        intro i _
        by_cases h : g i = w <;> simp [fiber,a,h]
      _ = L.w y w := by
        rw [mass]
        by_cases h : 0 < L.w y w
        · exact mul_div_cancel₀ _ (by exact_mod_cast (Finset.card_pos.mpr ((live w).mpr h)).ne')
        · simp [b,le_antisymm (le_of_not_gt h) (L.nn y w)]
  have pos (i) : 0 < a i ↔ i ∈ K.active x := by
    by_cases h : i ∈ K.active x
    · have e : (fiber (g i)).Nonempty := ⟨i,Finset.mem_filter.mpr ⟨h,rfl⟩⟩
      exact iff_of_true (by
        unfold a
        rw [if_pos h]
        exact div_pos ((live _).mp e) (by exact_mod_cast Finset.card_pos.mpr e)) h
    · exact iff_of_false (by rw [show a i = 0 from if_neg h]; exact lt_irrefl _) h
  obtain ⟨z,hz⟩ := K.fill x a
    (by
      intro i
      unfold a
      split
      · exact div_nonneg (L.nn _ _) (by positivity)
      · exact le_rfl)
    (by rw [← collectSum g,eq,L.total]) (fun i hi => (K.mem_active x i).mp ((pos i).mp hi))
  refine ⟨z,?_,by rw [hz,eq]⟩
  change (K.active z : Set K.V) = ↑(K.active x)
  ext i
  rw [Finset.mem_coe,K.mem_active,hz,pos] <;> rfl

theorem p181_l21 [CompactSpace Y] {g : K.V → L.V} (h : OnFaces K.support L.support g) :
    ∃ u : X → Y, p157_l14 K.support L.support u g ∧
      ∀ x, L.w (u x) = collect g (K.w x) := by
  have existsPoint (x : X) : ∃ y, L.w y = collect g (K.w x) := by
    obtain ⟨y,hy⟩ := h x
    refine L.fill y _ (fun w => Finset.sum_nonneg fun v _ => ?_)
      (by rw [collectSum,K.total]) ?_
    · split
      · exact K.nn _ _
      · exact le_rfl
    · intro w hw
      rw [← L.mem_active]
      change w ∈ L.support.face y
      rw [hy]; exact (collectPos g x w).mp hw
  choose u hu using existsPoint
  refine ⟨u,⟨?_,?_⟩,hu⟩
  · have emb := (continuous_pi L.cont).isClosedEmbedding L.inj
    apply emb.isEmbedding.isInducing.continuous_iff.mpr
    apply continuous_pi
    intro w
    simp only [Function.comp_apply,hu,collect]
    apply continuous_finsetSum
    intro v _
    by_cases sameVertex : g v = w
    · simpa only [if_pos sameVertex] using K.cont v
    · simp only [if_neg sameVertex]
      exact continuous_const
  · intro x
    ext y
    constructor
    · rintro ⟨z,hz,rfl⟩
      change K.support.face z = K.support.face x at hz
      change L.support.face (u z) = _
      rw [← hz]
      ext w
      change w ∈ L.active (u z) ↔ _
      rw [L.mem_active,hu,collectPos]
    · intro hy
      obtain ⟨z,hz,e⟩ := distribute g x y hy
      exact ⟨z,hz,L.inj ((hu z).trans e)⟩
abbrev RealizeVertexMapAffinely := @p181_l21

theorem p184_l25 [CompactSpace X] [CompactSpace Y] (K : Frame X) (L : Frame Y)
    {f : X → Y} (hf : Continuous f) :
    ∃ k, ∃ g : (K.iter k).V → L.V, ∃ u : X → Y,
      p157_l14 (K.iter k).support L.support u g ∧
      ∀ i, f '' Star (K.iter k).support i ⊆ Star L.support (g i) := by
  obtain ⟨k,g,p⟩ := theorem_8_11 K L hf
  obtain ⟨u,h,_⟩ := p181_l21 (K := K.iter k) (L := L) p.2.1
  exact ⟨k,g,u,h,p.2.2⟩
abbrev ApproximationAsContinuousSimplexMap := @p184_l25

end
end Kinsey.TopologyOfSurfaces.Chapter08
