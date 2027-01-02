import Kinsey.TopologyOfSurfaces.Chapter04.CurveSystems

/-! A compact surface has a finite system of discs with rims in general position. -/
namespace Kinsey.TopologyOfSurfaces.Chapter04.Nets
open Set Function Topology Metric Chapter10.Tiling Chapter05.Angles
noncomputable section

variable {X : Type*} [TopologicalSpace X]

lemma component_infinite (flat : ∀ x : X, Flat x) (x : X) : (connectedComponent x).Infinite := by
  obtain ⟨ψ,hψ,e⟩ := flat x
  exact (infinite_range_of_injective hψ.injective).mono
    ((isPreconnected_range hψ.continuous).subset_connectedComponent ⟨0,e⟩)

/-- Charts around every point, each missing enough points of its component. -/
lemma wide_charts [T2Space X] (flat : ∀ x : X, Flat x) : ∃ F : X → ℂ → X,
    (∀ x, IsOpenEmbedding (F x)) ∧ (∀ x, F x 0 = x) ∧
    ∀ x y, (range (F x) ∩ range (F y)).Nonempty → ∀ p,
      ∃ z ∈ connectedComponent x, z ≠ p ∧ z ∉ range (F x) ∧ z ∉ range (F y) := by
  classical
  rcases isEmpty_or_nonempty X with e | ⟨⟨x₀⟩⟩
  · exact ⟨fun x => isEmptyElim x,fun x => isEmptyElim x,fun x => isEmptyElim x,
      fun x => isEmptyElim x⟩
  have pts (K : Set X) : ∃ g : Fin 4 → X, K.Infinite → Injective g ∧ ∀ i, g i ∈ K := by
    by_cases h : K.Infinite
    · have := h.to_subtype
      let g := (Infinite.natEmbedding K)
      exact ⟨fun i => g i,fun _ => ⟨fun i j e => Fin.ext (g.injective (Subtype.ext e)),
        fun i => (g i).2⟩⟩
    · exact ⟨fun _ => x₀,fun k => (h k).elim⟩
  choose q hq using pts
  have charts (x : X) := flat_within (flat x)
    (O := (range (q (connectedComponent x)) \ {x})ᶜ)
    ((finite_range _).subset sdiff_subset).isClosed.isOpen_compl (fun h => h.2 rfl)
  choose F hF F0 off using charts
  refine ⟨F,hF,F0,fun x y ⟨w,wx,wy⟩ p => ?_⟩
  have cx : w ∈ connectedComponent x :=
    (isPreconnected_range (hF x).continuous).subset_connectedComponent ⟨0,F0 x⟩ wx
  have cy : w ∈ connectedComponent y :=
    (isPreconnected_range (hF y).continuous).subset_connectedComponent ⟨0,F0 y⟩ wy
  have same : connectedComponent y = connectedComponent x :=
    (connectedComponent_eq cy).trans (connectedComponent_eq cx).symm
  obtain ⟨inj,mem⟩ := hq _ (component_infinite flat x)
  obtain ⟨z,hz,n⟩ : ∃ z ∈ Finset.univ.image (q (connectedComponent x)), z ∉ ({p,x,y} : Finset X) := by
    refine Finset.exists_mem_notMem_of_card_lt_card ?_
    rw [Finset.card_image_of_injective _ inj]
    exact Finset.card_le_three.trans_lt (by simp)
  obtain ⟨i,-,rfl⟩ := Finset.mem_image.mp hz
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at n
  exact ⟨_,mem i,n.1,fun h => off x h ⟨⟨i,rfl⟩,n.2.1⟩,
    fun h => off y h ⟨same ▸ ⟨i,rfl⟩,n.2.2⟩⟩

/-- Rims of finitely many charts can be chosen to cross each other finitely often. -/
lemma general_rims [T2Space X] (flat : ∀ x : X, Flat x) {F : X → ℂ → X}
    (hF : ∀ x, IsOpenEmbedding (F x)) (s : Finset X) : ∃ L : X → Set ℂ,
      (∀ i ∈ s, Loop (L i) ∧ closedBall 0 1 ⊆ inside (L i)) ∧
      ∀ i ∈ s, ∀ j ∈ s, i ≠ j → (F i '' L i ∩ F j '' L j).Finite := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => ∅,by simp,by simp⟩
  | @insert a s ha ih =>
    obtain ⟨L,hL,meet⟩ := ih
    have cl (j) (hj : j ∈ s) : IsClosed (F j '' L j) :=
      ((hL j hj).1.compact.image (hF j).continuous).isClosed
    let V : Set X := ⋃ i ∈ s, ⋃ j ∈ s, {x | i ≠ j ∧ x ∈ F i '' L i ∩ F j '' L j}
    have fV : V.Finite := s.finite_toSet.biUnion fun i hi => s.finite_toSet.biUnion fun j hj => by
      by_cases e : i = j
      · simp [e]
      · exact (meet i hi j hj e).subset fun x h => h.2
    obtain ⟨M,lM,-,fin,sub⟩ := ring_loop (Γ := F a ⁻¹' ⋃ j ∈ (s:Set X), F j '' L j)
      (V := F a ⁻¹' V)
      ((s.finite_toSet.isClosed_biUnion cl).preimage (hF a).continuous)
      (fV.preimage (hF a).injective.injOn) (fun z hz => by
        refine Tame.pull (hF a) (tame_union s.finite_toSet (flat _) cl ?_ ?_)
        · intro j hj
          by_cases m : F a z ∈ F j '' L j
          · obtain ⟨w,hw,e⟩ := m
            rw [← e]
            exact Tame.push (hF j) (Loop.tame (hL j hj).1 w)
          · exact Flat.tame (flat _) (cl j hj) m
        · intro i hi j hj xi xj
          by_contra ne
          exact hz (mem_iUnion₂.mpr ⟨i,hi,mem_iUnion₂.mpr ⟨j,hj,ne,xi,xj⟩⟩))
    have other {j} (hj : j ∈ s) : update L a M j = L j :=
      update_of_ne (by rintro rfl; exact ha hj) _ _
    have self : update L a M a = M := update_self _ _ _
    have new {j} (hj : j ∈ s) : (F a '' M ∩ F j '' L j).Finite := by
      refine (fin.image (F a)).subset ?_
      rintro _ ⟨⟨z,hz,rfl⟩,k⟩
      exact ⟨z,⟨hz,mem_iUnion₂.mpr ⟨j,hj,k⟩⟩,rfl⟩
    refine ⟨update L a M,?_,?_⟩
    · intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hi
      · rw [self]; exact ⟨lM,sub⟩
      · rw [other hi]; exact hL i hi
    · intro i hi j hj ne
      rcases Finset.mem_insert.mp hi with rfl | i' <;> rcases Finset.mem_insert.mp hj with rfl | j'
      · exact (ne rfl).elim
      · rw [self,other j']; exact new j'
      · rw [self,other i',inter_comm]; exact new i'
      · rw [other i',other j']; exact meet i i' j j' ne

theorem discs_exist [CompactSpace X] [T2Space X] (flat : ∀ x : X, Flat x) :
    ∃ s : Finset X, Nonempty (Discs s X) := by
  classical
  obtain ⟨F,hF,F0,wide⟩ := wide_charts flat
  obtain ⟨t,ht⟩ := isCompact_univ.elim_finite_subcover (fun x => F x '' ball 0 1)
    (fun x => (hF x).isOpenMap _ isOpen_ball)
    (fun x _ => mem_iUnion.mpr ⟨x,0,mem_ball_self one_pos,F0 x⟩)
  obtain ⟨L,hL,meet⟩ := general_rims flat hF t
  let good : Set (Finset X) := {s | s ⊆ t ∧ ∀ x, ∃ i ∈ s, x ∈ F i '' inside (L i)}
  have gt : t ∈ good := ⟨subset_rfl,fun x => by
    obtain ⟨i,hi,z,hz,e⟩ := mem_iUnion₂.mp (ht (mem_univ x))
    exact ⟨i,hi,z,(hL i hi).2 (ball_subset_closedBall hz),e⟩⟩
  have ex : ∃ n, ∃ s ∈ good, s.card = n := ⟨_,t,gt,rfl⟩
  obtain ⟨s,⟨st,cov⟩,card⟩ := Nat.find_spec ex
  refine ⟨s,⟨{
    chart := fun i => F i
    embedding := fun i => hF i
    curve := fun i => L i
    loop := fun i => (hL i (st i.2)).1
    meet := fun i j ne => meet i (st i.2) j (st j.2) fun e => ne (Subtype.ext e)
    cover := fun x => (cov x).elim fun i h => ⟨⟨i,h.1⟩,h.2⟩
    least := ?_
    wide := ?_ }⟩⟩
  · intro i j ne sub
    refine Nat.find_min ex (m := (s.erase i).card)
      (card ▸ Finset.card_erase_lt_of_mem i.2) ⟨_,⟨(s.erase_subset _).trans st,fun x => ?_⟩,rfl⟩
    obtain ⟨k,hk,xk⟩ := cov x
    by_cases e : k = i
    · subst e
      exact ⟨j,Finset.mem_erase.mpr ⟨fun e => ne (Subtype.ext e.symm),j.2⟩,sub xk⟩
    · exact ⟨k,Finset.mem_erase.mpr ⟨e,hk⟩,xk⟩
  · rintro i j ⟨x,a,b⟩ p
    rw [F0]
    exact wide i j ⟨x,image_subset_range _ _ a,image_subset_range _ _ b⟩ p

end
end Kinsey.TopologyOfSurfaces.Chapter04.Nets
