import Kinsey.TopologyOfSurfaces.Chapter10.Ceiling

namespace Kinsey.TopologyOfSurfaces.Chapter10
open Chapter03 Chapter04 Chapter07 Set Function Topology
noncomputable section

private lemma reflectedTile :
    ∃ R : Bottle → Bottle, Continuous R ∧ Involutive R ∧
      ∀ z y, R (tile (z,y)) = tile (z,unitInterval.symm y) := by
  let flip (u : Square) := (u.1,unitInterval.symm u.2)
  have ct : Continuous tile := exercise_7_10_cover.1.1.continuous.comp
    (show Continuous (fun p : Square => (spinHalf p.2,loopMap p.1)) from
      (by unfold spinHalf; exact Continuous.prodMk (by fun_prop) (loop_cont.comp continuous_fst)))
  choose s hs using tileSurj
  let R := tile ∘ flip ∘ s
  have eq : R ∘ tile = tile ∘ flip := by
    funext u
    apply (tileFiber _ _).mpr
    have h := (tileFiber _ _).mp (hs (tile u))
    simp only [Function.comp_apply, KleinSeams, p073_l06, flip, unitInterval.symm_inj,
      unitInterval.symm_eq_one, unitInterval.symm_eq_zero] at h ⊢
    tauto
  refine ⟨R,(IsQuotientMap.of_surjective_continuous tileSurj ct).continuous_iff.mpr ?_,
    fun x => ?_,fun z y => congrFun eq (z,y)⟩
  · rw [eq]
    exact ct.comp (continuous_fst.prodMk (unitInterval.continuous_symm.comp continuous_snd))
  · obtain ⟨u,rfl⟩ := tileSurj x
    change (R ∘ (R ∘ tile)) u = _
    rw [eq,← comp_assoc,eq]
    simp [flip]

private lemma freePair {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (a : X → X) (ha : Continuous a) (hi : Involutive a) (hn : ∀ x, a x ≠ x)
    (hm : Manifold 3 X) :
    ∃ (Y : Type) (t : TopologicalSpace Y), letI := t;
      ∃ q : X → Y, Manifold 3 Y ∧ IsQuotientMap q ∧ ∀ x y, q x = q y ↔ x = y ∨ x = a y := by
  let S : Setoid X := {
    r := fun x y => x = y ∨ x = a y
    iseqv := {
      refl := fun _ => .inl rfl
      symm := by rintro x y (rfl|rfl); exact .inl rfl; exact .inr (hi _).symm
      trans := by
        rintro x y z (rfl|rfl) h
        · exact h
        · rcases h with rfl|rfl
          · exact .inr rfl
          · exact .inl (hi _) } }
  let q : X → Quotient S := Quotient.mk'
  have hq : IsQuotientMap q := isQuotientMap_quotient_mk'
  have eq (x y) : q x = q y ↔ x = y ∨ x = a y := @Quotient.eq X S x y
  have op : IsOpenQuotientMap q := by
    refine ⟨hq.surjective,hq.continuous,fun U hU => ?_⟩
    have sat : q ⁻¹' (q '' U) = U ∪ a ⁻¹' U := by
      ext x
      simp only [mem_preimage,mem_image,eq,mem_union]
      exact ⟨fun ⟨y,hy,e⟩ => e.elim (fun h => .inl (h ▸ hy)) (fun h => .inr (h ▸ hy)),
        fun h => h.elim (fun hx => ⟨x,hx,.inl rfl⟩) (fun hx => ⟨a x,hx,.inr rfl⟩)⟩
    rw [← hq.isCoinducing.isOpen_preimage,sat]
    exact hU.union (hU.preimage ha)
  letI : T2Space (Quotient S) := by
    apply (t2Space_iff_of_isOpenQuotientMap op).mpr
    simp only [eq]
    exact (isClosed_eq continuous_fst continuous_snd).union
      (isClosed_eq continuous_fst (ha.comp continuous_snd))
  have d := paired q a hq.continuous hq.surjective ha hn eq
  exact ⟨Quotient S,inferInstance,q,(exercise_7_8 3 d.1 d.2.1).mp hm,hq,eq⟩

inductive TwoTwists : Room → Room → Prop
  | x (y z : I) : TwoTwists (1,y,z) (0,unitInterval.symm y,z)
  | y (x z : I) : TwoTwists (x,1,z) (x,0,unitInterval.symm z)
  | z (x y : I) : TwoTwists (x,y,1) (x,y,0)

private lemma inSlice (x : I) {y z b c : I} (h : tile (z,y) = tile (c,b)) :
    Relation.EqvGen TwoTwists (x,y,z) (x,b,c) := by
  have along (u : I) {v w : I} (e : ends v w) :
      Relation.EqvGen TwoTwists (x,u,v) (x,u,w) := by
    rcases e with rfl|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact .refl _
    · exact .symm _ _ (.rel _ _ (.z _ _))
    · exact .rel _ _ (.z _ _)
  rcases (tileFiber _ _).mp h with ⟨e,f⟩|⟨e,f⟩
  · change y = b at f
    subst b
    exact along _ e
  · refine .trans _ _ _ ?_ (along b f)
    change (y = 0 ∧ b = 1) ∨ (y = 1 ∧ b = 0) at e
    rcases e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact .symm _ _ (.rel _ _ (by simpa using TwoTwists.y x (unitInterval.symm z)))
    · exact .rel _ _ (.y _ _)

theorem exercise_10_7 : Manifold 3 (Assembly TwoTwists) := by
  obtain ⟨R,cR,iR,rR⟩ := reflectedTile
  let a (u : Circle × Bottle) := (-u.1,R u.2)
  have d := exercise_7_10_cover.1
  letI : CompactSpace Bottle := theorem_3_19 d.1.continuous d.2.1
  have mb : Surface Bottle := (exercise_7_8 2 d.1 d.2.1).mp p071_l27
  obtain ⟨Y,tY,q,hm,hq,eq⟩ := freePair a (continuous_fst.neg.prodMk (cR.comp continuous_snd))
    (fun u => Prod.ext (neg_neg _) (iR _)) (fun u e => Circle.neg_ne_self _ (congrArg Prod.fst e))
    (circleTimes mb)
  letI := tY
  letI := hm.1
  let f (p : Room) := q (spinHalf p.1,tile (p.2.2,p.2.1))
  have ct : Continuous tile := d.1.continuous.comp
    (show Continuous (fun p : Square => (spinHalf p.2,loopMap p.1)) from
      (by unfold spinHalf; exact Continuous.prodMk (by fun_prop) (loop_cont.comp continuous_fst)))
  have cf : Continuous f := hq.continuous.comp
    ((show Continuous (fun p : Room => spinHalf p.1) by unfold spinHalf; fun_prop).prodMk
      (ct.comp (continuous_snd.snd.prodMk continuous_snd.fst)))
  have sf : Surjective f := by
    intro v
    obtain ⟨⟨u,b⟩,rfl⟩ := hq.surjective v
    obtain ⟨s,hs⟩ := loop_surj (u^2)
    rcases (double_fiber _ _).mp ((spin_square s).trans hs) with e|e
    · obtain ⟨⟨z,y⟩,h⟩ := tileSurj b
      exact ⟨(s,y,z),(eq _ _).mpr (.inl (Prod.ext e h))⟩
    · obtain ⟨⟨z,y⟩,h⟩ := tileSurj (R b)
      exact ⟨(s,y,z),(eq _ _).mpr (.inr (Prod.ext e h))⟩
  have h0 : spinHalf 0 = 1 := by simp [spinHalf]
  have h1 : spinHalf 1 = -1 := by
    apply Circle.coe_injective
    simp [spinHalf,Circle.coe_exp,Complex.exp_pi_mul_I]
  have ker : Relation.EqvGen.setoid TwoTwists = Setoid.ker f := by
    refine le_antisymm (Setoid.eqvGen_le ?_) ?_
    · intro p v h
      change f p = f v
      cases h with
      | x y z => exact (eq _ _).mpr (.inr (Prod.ext (by simp [a,h0,h1])
          (by simp [a,rR])))
      | y x z => exact (eq _ _).mpr (.inl (Prod.ext rfl
          ((tileFiber _ _).mpr (.inr ⟨.inr ⟨rfl,rfl⟩,.inl rfl⟩))))
      | z x y => exact (eq _ _).mpr (.inl (Prod.ext rfl
          ((tileFiber _ _).mpr (.inl ⟨.inr (.inr ⟨rfl,rfl⟩),rfl⟩))))
    · rintro ⟨x,y,z⟩ ⟨u,b,c⟩ h
      change q (spinHalf x,tile (z,y)) = q (spinHalf u,tile (c,b)) at h
      rw [eq] at h
      simp only [a,Prod.mk.injEq,rR] at h
      have he : ends x u := (loop_ker _ _).mp (by
        rw [← spin_square,← spin_square]
        rcases h with h|h <;> simp [h.1])
      rcases h with ⟨e,l⟩|⟨e,l⟩
      · rcases he with rfl|⟨rfl,rfl⟩|⟨rfl,rfl⟩
        · exact inSlice _ l
        · exact (Circle.neg_ne_self 1 (by rwa [h0,h1,eq_comm] at e)).elim
        · exact (Circle.neg_ne_self 1 (by rwa [h0,h1] at e)).elim
      · change Relation.EqvGen TwoTwists _ _
        refine .trans _ _ _ (inSlice x l) ?_
        rcases he with rfl|⟨rfl,rfl⟩|⟨rfl,rfl⟩
        · exact (Circle.neg_ne_self _ e.symm).elim
        · exact .symm _ _ (.rel _ _ (.x _ _))
        · exact .rel _ _ (by simpa using TwoTwists.x (unitInterval.symm b) c)
  unfold Assembly
  rw [ker]
  let g := compactModel cf sf
  letI : T2Space (Quotient (Setoid.ker f)) := g.isEmbedding.t2Space
  refine ⟨inferInstance,fun p => ?_⟩
  obtain ⟨e,he,_⟩ := g.isOpenEmbedding.isLocalHomeomorph p
  exact transportChart e he (hm.2 _)
abbrev SuccessiveReflectionsGiveManifold := exercise_10_7

end
end Kinsey.TopologyOfSurfaces.Chapter10
