import Kinsey.TopologyOfSurfaces.Chapter10.Schoenflies

/-!
Two planar regions cut by matching nets correspond under a homeomorphism which
respects the nets. The pieces are filled by the Schoenflies theorem and glued.
-/
namespace Kinsey.TopologyOfSurfaces.Chapter10.Tiling
open Set Metric Bornology Complex Topology Function
noncomputable section

/-- `E` carries one filled loop to the other as the loop of pairs `K` prescribes. -/
structure Fit (E : ℂ → ℂ) (K : Set Pair) : Prop where
  cont : ContinuousOn E (sheet (Prod.fst '' K))
  inj : InjOn E (sheet (Prod.fst '' K))
  deep : E '' inside (Prod.fst '' K) = inside (Prod.snd '' K)
  edge : ∀ p ∈ K, E p.1 = p.2

lemma fit_exists {K : Set Pair} (h : Loop K) (i : InjOn Prod.fst K) (j : InjOn Prod.snd K) :
    ∃ E, Fit E K := by
  obtain ⟨u,cu,iu,rfl⟩ := h.map
  obtain ⟨F,f,hF⟩ := schoenflies (h := fun z => (u z).1) (by fun_prop)
    fun x y e => iu (i ⟨x,rfl⟩ ⟨y,rfl⟩ e)
  obtain ⟨G,g,hG⟩ := schoenflies (h := fun z => (u z).2) (by fun_prop)
    fun x y e => iu (j ⟨x,rfl⟩ ⟨y,rfl⟩ e)
  refine ⟨F.symm.trans G,(F.symm.trans G).continuous.continuousOn,
    (F.symm.trans G).injective.injOn,?_,?_⟩
  · rw [← range_comp,← range_comp]
    change _ '' inside (range fun z => (u z).1) = inside (range fun z => (u z).2)
    rw [← hF,← hG,image_image]
    exact image_congr fun z _ => congrArg G (F.symm_apply_apply z)
  · rintro _ ⟨z,rfl⟩
    change G (F.symm (u z).1) = (u z).2
    rw [← f z,F.symm_apply_apply,g]

lemma Fit.edges {E : ℂ → ℂ} {K : Set Pair} (h : Fit E K) :
    E '' (Prod.fst '' K) = Prod.snd '' K := by
  rw [image_image]
  exact image_congr h.edge

lemma Fit.all {E : ℂ → ℂ} {K : Set Pair} (h : Fit E K) :
    E '' sheet (Prod.fst '' K) = sheet (Prod.snd '' K) := by
  rw [sheet,image_union,h.deep,h.edges,sheet]

section
variable {f : Pair → ℂ} {A B P : Set Pair} {p q : Pair}

lemma Across.sheets (hf : Continuous f) (h : Across f A B P p q) (i : InjOn f (A ∪ B)) :
    sheet (f '' (A ∪ P)) ∪ sheet (f '' (B ∪ P)) = sheet (f '' (A ∪ B)) := by
  have e := (h.parts hf i).2
  have t := h.through
  apply Subset.antisymm
  · have out {z : ℂ} (hz : z ∈ f '' P) : z ∈ sheet (f '' (A ∪ B)) := by
      rcases t hz with k | rfl | rfl
      · exact Or.inl k
      · exact Or.inr ⟨p,Or.inl h.first.left,rfl⟩
      · exact Or.inr ⟨q,Or.inl h.first.right,rfl⟩
    rintro z ((k | ⟨x,k | k,rfl⟩) | (k | ⟨x,k | k,rfl⟩))
    · exact Or.inl (e.le (Or.inl k)).1
    · exact Or.inr ⟨x,Or.inl k,rfl⟩
    · exact out ⟨x,k,rfl⟩
    · exact Or.inl (e.le (Or.inr k)).1
    · exact Or.inr ⟨x,Or.inr k,rfl⟩
    · exact out ⟨x,k,rfl⟩
  · rintro z (k | ⟨x,k | k,rfl⟩)
    · by_cases m : z ∈ f '' P
      · obtain ⟨x,hx,rfl⟩ := m
        exact Or.inl (Or.inr ⟨x,Or.inr hx,rfl⟩)
      · exact (e.ge ⟨k,m⟩).imp Or.inl Or.inl
    · exact Or.inl (Or.inr ⟨x,Or.inl k,rfl⟩)
    · exact Or.inr (Or.inr ⟨x,Or.inl k,rfl⟩)

lemma Across.common (hf : Continuous f) (h : Across f A B P p q) (i : InjOn f (A ∪ B)) :
    sheet (f '' (A ∪ P)) ∩ sheet (f '' (B ∪ P)) ⊆ f '' P := by
  obtain ⟨d,e⟩ := h.parts hf i
  have away {z : ℂ} (k : z ∈ inside (f '' (A ∪ P)) ∪ inside (f '' (B ∪ P))) :
      z ∉ f '' (A ∪ B) ∧ z ∉ f '' P := ⟨(e.le k).1.1,(e.le k).2⟩
  rintro z ⟨k | ⟨x,hx,rfl⟩,l | ⟨y,hy,e'⟩⟩
  · exact (disjoint_left.mp d k l).elim
  · subst e'
    rcases hy with hy | hy
    · exact ((away (Or.inl k)).1 ⟨y,Or.inr hy,rfl⟩).elim
    · exact ⟨y,hy,rfl⟩
  · rcases hx with hx | hx
    · exact ((away (Or.inr l)).1 ⟨x,Or.inl hx,rfl⟩).elim
    · exact ⟨x,hx,rfl⟩
  · rcases hx with hx | hx
    · rcases hy with hy | hy
      · obtain rfl := i (Or.inr hy) (Or.inl hx) e'
        rcases h.meet ⟨hx,hy⟩ with rfl | rfl
        · exact ⟨_,h.path.left,rfl⟩
        · exact ⟨_,h.path.right,rfl⟩
      · exact ⟨y,hy,e'⟩
    · exact ⟨x,hx,rfl⟩

/-- Two fits which agree on the crossing arc make one. -/
lemma Fit.join {E F : ℂ → ℂ} (s : Across Prod.fst A B P p q) (t : Across Prod.snd A B P p q)
    (i : InjOn Prod.fst (A ∪ B)) (j : InjOn Prod.snd (A ∪ B)) (h : Fit E (A ∪ P))
    (k : Fit F (B ∪ P)) :
    ∃ G, Fit G (A ∪ B) ∧ EqOn G E (sheet (Prod.fst '' (A ∪ P))) := by
  classical
  set S := sheet (Prod.fst '' (A ∪ P)) with hS
  set T := sheet (Prod.fst '' (B ∪ P)) with hT
  have whole : S ∪ T = sheet (Prod.fst '' (A ∪ B)) := s.sheets continuous_fst i
  have same : ∀ z ∈ S ∩ T, E z = F z := fun z hz => by
    obtain ⟨x,hx,rfl⟩ := s.common continuous_fst i hz
    rw [h.edge x (Or.inr hx),k.edge x (Or.inr hx)]
  let G := S.piecewise E F
  have gS : EqOn G E S := fun z hz => piecewise_eq_of_mem _ _ _ hz
  have gT : EqOn G F T := fun z hz => by
    by_cases m : z ∈ S
    · rw [gS m,same z ⟨m,hz⟩]
    · exact piecewise_eq_of_notMem _ _ _ m
  have l1 : Loop (Prod.fst '' (A ∪ P)) := by
    have := theta (s.first.image continuous_fst (i.mono subset_union_left))
      (s.second.image continuous_fst (i.mono subset_union_right)) (s.path.image continuous_fst s.inj)
      (by
        rw [← i.image_inter subset_union_left subset_union_right]
        rintro _ ⟨z,hz,rfl⟩
        exact (s.meet hz).imp (congrArg Prod.fst) (congrArg Prod.fst))
      (by rw [← image_union]; exact s.through)
    rw [image_union]; exact this.1
  have l2 : Loop (Prod.fst '' (B ∪ P)) := by
    have := theta (s.first.image continuous_fst (i.mono subset_union_left))
      (s.second.image continuous_fst (i.mono subset_union_right)) (s.path.image continuous_fst s.inj)
      (by
        rw [← i.image_inter subset_union_left subset_union_right]
        rintro _ ⟨z,hz,rfl⟩
        exact (s.meet hz).imp (congrArg Prod.fst) (congrArg Prod.fst))
      (by rw [← image_union]; exact s.through)
    rw [image_union]; exact this.2.1
  have cross {x y : ℂ} (hx : x ∈ S) (hy : y ∈ T) (e : E x = F y) : x = y := by
    have m : E x ∈ Prod.snd '' P := t.common continuous_snd j
      ⟨h.all ▸ ⟨x,hx,rfl⟩,k.all ▸ ⟨y,hy,e.symm⟩⟩
    obtain ⟨r,hr,er⟩ := m
    have a : x = r.1 := h.inj hx (Or.inr ⟨r,Or.inr hr,rfl⟩) (er.symm.trans (h.edge r (Or.inr hr)).symm)
    have b : y = r.1 := k.inj hy (Or.inr ⟨r,Or.inr hr,rfl⟩)
      (e.symm.trans (er.symm.trans (k.edge r (Or.inr hr)).symm))
    rw [a,b]
  have inj : InjOn G (sheet (Prod.fst '' (A ∪ B))) := by
    rw [← whole]
    rintro x (hx | hx) y (hy | hy) e
    · rw [gS hx,gS hy] at e; exact h.inj hx hy e
    · rw [gS hx,gT hy] at e; exact cross hx hy e
    · rw [gT hx,gS hy] at e; exact (cross hy hx e.symm).symm
    · rw [gT hx,gT hy] at e; exact k.inj hx hy e
  have edge : ∀ x ∈ A ∪ B, G x.1 = x.2 := by
    rintro x (hx | hx)
    · rw [gS (Or.inr ⟨x,Or.inl hx,rfl⟩),h.edge x (Or.inl hx)]
    · rw [gT (Or.inr ⟨x,Or.inl hx,rfl⟩),k.edge x (Or.inl hx)]
  have all : G '' sheet (Prod.fst '' (A ∪ B)) = sheet (Prod.snd '' (A ∪ B)) := by
    rw [← whole,image_union,gS.image_eq,gT.image_eq,hS,hT,h.all,k.all,t.sheets continuous_snd j]
  refine ⟨G,⟨?_,inj,?_,edge⟩,gS⟩
  · rw [← whole]
    exact (h.cont.congr gS).union_of_isClosed (k.cont.congr gT)
      (sheet_compact l1).isClosed (sheet_compact l2).isClosed
  · apply Subset.antisymm
    · rintro _ ⟨z,hz,rfl⟩
      refine (all.le ⟨z,Or.inl hz,rfl⟩).resolve_right ?_
      rintro ⟨x,hx,e⟩
      have := inj (Or.inl hz) (Or.inr ⟨x,hx,rfl⟩) (e.symm.trans (edge x hx).symm)
      exact hz.1 (this ▸ ⟨x,hx,rfl⟩)
    · intro w hw
      obtain ⟨z,hz | ⟨x,hx,rfl⟩,rfl⟩ := all.ge (Or.inl hw)
      · exact ⟨z,hz,rfl⟩
      · exact (hw.1 (edge x hx ▸ ⟨x,hx,rfl⟩)).elim

end

end
end Kinsey.TopologyOfSurfaces.Chapter10.Tiling
