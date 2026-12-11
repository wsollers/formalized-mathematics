import Halmos.NaiveSetTheory.Section22.Domination

namespace Halmos.NaiveSetTheory.Section22
open Set Function
universe u v w

def definition_P096L023 {X : Type u} {Y : Type v} (f : X ↪ Y) (g : Y ↪ X) :
    (X ⊕ Y) ↪ (X ⊕ Y) where
  toFun := Sum.elim (Sum.inr ∘ f) (Sum.inl ∘ g)
  inj' := by
    intro a b h
    cases a <;> cases b <;> simp_all
abbrev AlternatingParentMap := @definition_P096L023

def definition_P096L025 {Z : Type w} (h : Z → Z) (a b : Z) : Prop :=
  ∃ n : ℕ, 0 < n ∧ h^[n] a = b
abbrev AlternatingDescendants := @definition_P096L025

def definition_P096L033 {X : Type u} {Y : Type v} (f : X ↪ Y) (g : Y ↪ X) :
    Set X × Set Y := ((range g)ᶜ,(range f)ᶜ)
abbrev ParentlessElements := @definition_P096L033

def RootOrbit {Z : Type w} (h : Z → Z) (S : Set Z) : Set Z :=
  {z | ∃ n : ℕ, ∃ a ∈ S, h^[n] a = z}

def definition_P096L035 {X : Type u} {Y : Type v} (f : X ↪ Y) (g : Y ↪ X) :
    Set (X ⊕ Y) × Set (X ⊕ Y) :=
  (RootOrbit (AlternatingParentMap f g) (Sum.inl '' (range g)ᶜ),
   RootOrbit (AlternatingParentMap f g) (Sum.inr '' (range f)ᶜ))
abbrev AncestryOriginClasses := @definition_P096L035

abbrev Xx {X : Type u} {Y : Type v} (f : X ↪ Y) (g : Y ↪ X) :=
  Sum.inl ⁻¹' (AncestryOriginClasses f g).1
abbrev Xy {X : Type u} {Y : Type v} (f : X ↪ Y) (g : Y ↪ X) :=
  Sum.inl ⁻¹' (AncestryOriginClasses f g).2
abbrev Yx {X : Type u} {Y : Type v} (f : X ↪ Y) (g : Y ↪ X) :=
  Sum.inr ⁻¹' (AncestryOriginClasses f g).1
abbrev Yy {X : Type u} {Y : Type v} (f : X ↪ Y) (g : Y ↪ X) :=
  Sum.inr ⁻¹' (AncestryOriginClasses f g).2
abbrev Xinf {X : Type u} {Y : Type v} (f : X ↪ Y) (g : Y ↪ X) := (Xx f g ∪ Xy f g)ᶜ
abbrev Yinf {X : Type u} {Y : Type v} (f : X ↪ Y) (g : Y ↪ X) := (Yx f g ∪ Yy f g)ᶜ

theorem RootOrbitStep {Z : Type w} (h : Z ↪ Z) (S : Set Z)
    (hS : Disjoint S (range h)) (z : Z) : h z ∈ RootOrbit h S ↔ z ∈ RootOrbit h S := by
  constructor
  · rintro ⟨n,a,ha,he⟩
    cases n with
    | zero => exact False.elim (disjoint_left.mp hS ha ⟨z,he.symm⟩)
    | succ n =>
      exact ⟨n,a,ha,h.injective (by simpa only [iterate_succ_apply'] using he)⟩
  · rintro ⟨n,a,ha,rfl⟩
    exact ⟨n+1,a,ha,iterate_succ_apply' h n a⟩

theorem RootOrbitDisjoint {Z : Type w} (h : Z ↪ Z) (S T : Set Z)
    (hS : Disjoint S (range h)) (hT : Disjoint T (range h)) (hST : Disjoint S T) :
    Disjoint (RootOrbit h S) (RootOrbit h T) := by
  apply disjoint_left.mpr
  rintro z ⟨n,a,ha,rfl⟩ hb
  have step := RootOrbitStep h T hT
  have : a ∈ RootOrbit h T := by
    induction n with
    | zero => exact hb
    | succ n ih => exact ih ((step _).mp (by simpa only [iterate_succ_apply'] using hb))
  obtain ⟨m,b,hb,he⟩ := this
  cases m with
  | zero => exact disjoint_left.mp hST ha (he ▸ hb)
  | succ m =>
    exact disjoint_left.mp hS ha ⟨h^[m] b,by simpa only [iterate_succ_apply'] using he⟩

theorem ParentlessRangeDisjoint {X : Type u} {Y : Type v} (f : X ↪ Y) (g : Y ↪ X) :
    Disjoint (Sum.inl '' (range g)ᶜ) (range (AlternatingParentMap f g)) ∧
    Disjoint (Sum.inr '' (range f)ᶜ) (range (AlternatingParentMap f g)) := by
  constructor
  · apply disjoint_left.mpr
    rintro _ ⟨x,hx,rfl⟩ ⟨z,hz⟩
    cases z with
    | inl a => cases hz
    | inr b => exact hx ⟨b,Sum.inl.inj hz⟩
  · apply disjoint_left.mpr
    rintro _ ⟨y,hy,rfl⟩ ⟨z,hz⟩
    cases z with
    | inl a => exact hy ⟨a,Sum.inr.inj hz⟩
    | inr b => cases hz

theorem OriginClassesDisjoint {X : Type u} {Y : Type v} (f : X ↪ Y) (g : Y ↪ X) :
    Disjoint (AncestryOriginClasses f g).1 (AncestryOriginClasses f g).2 := by
  apply RootOrbitDisjoint _ _ _ (ParentlessRangeDisjoint f g).1 (ParentlessRangeDisjoint f g).2
  apply disjoint_left.mpr
  rintro _ ⟨x,_,rfl⟩ ⟨y,_,he⟩
  cases he

theorem OriginMembershipStep {X : Type u} {Y : Type v} (f : X ↪ Y) (g : Y ↪ X) :
    (∀ x, f x ∈ Yx f g ↔ x ∈ Xx f g) ∧
    (∀ x, f x ∈ Yy f g ↔ x ∈ Xy f g) ∧
    (∀ y, g y ∈ Xx f g ↔ y ∈ Yx f g) ∧
    (∀ y, g y ∈ Xy f g ↔ y ∈ Yy f g) :=
  ⟨fun x => RootOrbitStep _ _ (ParentlessRangeDisjoint f g).1 (Sum.inl x),
   fun x => RootOrbitStep _ _ (ParentlessRangeDisjoint f g).2 (Sum.inl x),
   fun y => RootOrbitStep _ _ (ParentlessRangeDisjoint f g).1 (Sum.inr y),
   fun y => RootOrbitStep _ _ (ParentlessRangeDisjoint f g).2 (Sum.inr y)⟩

theorem ThreeClassDecomposition {Z : Type w} (S T : Set Z) (h : Disjoint S T) :
    Disjoint S T ∧ Disjoint S (S ∪ T)ᶜ ∧ Disjoint T (S ∪ T)ᶜ ∧
      S ∪ T ∪ (S ∪ T)ᶜ = univ := by
  exact ⟨h,disjoint_left.mpr (by intro x hx hn; exact hn (Or.inl hx)),
    disjoint_left.mpr (by intro x hx hn; exact hn (Or.inr hx)),union_compl_self _⟩

theorem theorem_P096L039 {X : Type u} {Y : Type v} (f : X ↪ Y) (g : Y ↪ X) :
    (Disjoint (Xx f g) (Xy f g) ∧ Disjoint (Xx f g) (Xinf f g) ∧
      Disjoint (Xy f g) (Xinf f g) ∧ Xx f g ∪ Xy f g ∪ Xinf f g = univ) ∧
    (Disjoint (Yx f g) (Yy f g) ∧ Disjoint (Yx f g) (Yinf f g) ∧
      Disjoint (Yy f g) (Yinf f g) ∧ Yx f g ∪ Yy f g ∪ Yinf f g = univ) :=
  ⟨ThreeClassDecomposition _ _ ((OriginClassesDisjoint f g).preimage Sum.inl),
   ThreeClassDecomposition _ _ ((OriginClassesDisjoint f g).preimage Sum.inr)⟩
abbrev AncestryClassesDecomposeCarriers := @theorem_P096L039

theorem ParentlessInOrigin {X : Type u} {Y : Type v} (f : X ↪ Y) (g : Y ↪ X) :
    (∀ x, x ∉ range g → x ∈ Xx f g) ∧ (∀ y, y ∉ range f → y ∈ Yy f g) :=
  ⟨fun x hx => ⟨0,Sum.inl x,⟨x,hx,rfl⟩,rfl⟩,
   fun y hy => ⟨0,Sum.inr y,⟨y,hy,rfl⟩,rfl⟩⟩

theorem theorem_P096L040 {X : Type u} {Y : Type v} (f : X ↪ Y) (g : Y ↪ X) :
    BijOn f (Xx f g) (Yx f g) := by
  refine ⟨fun x hx => ((OriginMembershipStep f g).1 x).mpr hx,f.injective.injOn,?_⟩
  intro y hy
  have hr : y ∈ range f := by
    by_contra hn
    exact disjoint_left.mp (AncestryClassesDecomposeCarriers f g).2.1 hy
      ((ParentlessInOrigin f g).2 y hn)
  obtain ⟨x,rfl⟩ := hr
  exact ⟨x,((OriginMembershipStep f g).1 x).mp hy,rfl⟩
abbrev ForwardBijectionOnXOrigin := @theorem_P096L040

theorem BackwardOriginBijOn {X : Type u} {Y : Type v} (f : X ↪ Y) (g : Y ↪ X) :
    BijOn g (Yy f g) (Xy f g) := by
  refine ⟨fun y hy => ((OriginMembershipStep f g).2.2.2 y).mpr hy,g.injective.injOn,?_⟩
  intro x hx
  have hr : x ∈ range g := by
    by_contra hn
    exact disjoint_left.mp (AncestryClassesDecomposeCarriers f g).1.1
      ((ParentlessInOrigin f g).1 x hn) hx
  obtain ⟨y,rfl⟩ := hr
  exact ⟨y,((OriginMembershipStep f g).2.2.2 y).mp hx,rfl⟩

theorem InverseOfRestrictedBijection {X : Type u} {Y : Type v} (g : Y → X)
    (S : Set Y) (T : Set X) (hg : BijOn g S T) :
    ∃ e : T ≃ S, ∀ x : T, g (e x) = x := by
  let e := hg.equiv g
  refine ⟨e.symm,fun x => ?_⟩
  exact congrArg Subtype.val (e.apply_symm_apply x)

theorem theorem_P097L007 {X : Type u} {Y : Type v} (f : X ↪ Y) (g : Y ↪ X) :
    Xy f g ⊆ range g ∧ ∃ e : Xy f g ≃ Yy f g, ∀ x : Xy f g, g (e x) = x := by
  refine ⟨fun x hx => ?_,InverseOfRestrictedBijection g _ _ (BackwardOriginBijOn f g)⟩
  obtain ⟨y,_,hy⟩ := (BackwardOriginBijOn f g).surjOn hx
  exact ⟨y,hy⟩
abbrev BackwardBijectionOnYOrigin := @theorem_P097L007

theorem NoOrphanMembershipStep {X : Type u} {Y : Type v} (f : X ↪ Y) (g : Y ↪ X) :
    (∀ x, f x ∈ Yinf f g ↔ x ∈ Xinf f g) ∧
    (∀ y, g y ∈ Xinf f g ↔ y ∈ Yinf f g) := by
  constructor
  · intro x
    simp only [Xinf,Yinf,mem_compl_iff,mem_union,(OriginMembershipStep f g).1,
      (OriginMembershipStep f g).2.1]
  · intro y
    simp only [Xinf,Yinf,mem_compl_iff,mem_union,(OriginMembershipStep f g).2.2.1,
      (OriginMembershipStep f g).2.2.2]

theorem theorem_P097L008 {X : Type u} {Y : Type v} (f : X ↪ Y) (g : Y ↪ X) :
    BijOn f (Xinf f g) (Yinf f g) := by
  refine ⟨fun x hx => ((NoOrphanMembershipStep f g).1 x).mpr hx,f.injective.injOn,?_⟩
  intro y hy
  have hr : y ∈ range f := by
    by_contra hn
    exact hy (Or.inr ((ParentlessInOrigin f g).2 y hn))
  obtain ⟨x,rfl⟩ := hr
  exact ⟨x,((NoOrphanMembershipStep f g).1 x).mp hy,rfl⟩
abbrev ForwardBijectionOnNoOrphanClass := @theorem_P097L008

theorem BackwardNoOrphanBijOn {X : Type u} {Y : Type v} (f : X ↪ Y) (g : Y ↪ X) :
    BijOn g (Yinf f g) (Xinf f g) := by
  refine ⟨fun y hy => ((NoOrphanMembershipStep f g).2 y).mpr hy,g.injective.injOn,?_⟩
  intro x hx
  have hr : x ∈ range g := by
    by_contra hn
    exact hx (Or.inl ((ParentlessInOrigin f g).1 x hn))
  obtain ⟨y,rfl⟩ := hr
  exact ⟨y,((NoOrphanMembershipStep f g).2 y).mp hx,rfl⟩

theorem theorem_P097L011 {X : Type u} {Y : Type v} (f : X ↪ Y) (g : Y ↪ X) :
    ∃ e : Xinf f g ≃ Yinf f g, ∀ x : Xinf f g, g (e x) = x :=
  InverseOfRestrictedBijection g _ _ (BackwardNoOrphanBijOn f g)
abbrev BackwardBijectionOnNoOrphanClass := @theorem_P097L011

theorem ComplementBijectionsCombine {X : Type u} {Y : Type v} (f : X → Y) (g : Y → X)
    (S : Set X) (T : Set Y) (hf : BijOn f Sᶜ Tᶜ) (hg : BijOn g T S) :
    ∃ e : X ≃ Y, (∀ x ∉ S, e x = f x) ∧ (∀ x ∈ S, g (e x) = x) := by
  classical
  let a := hg.equiv g
  let b := hf.equiv f
  let e := (Equiv.Set.sumCompl S).symm.trans
    ((Equiv.sumCongr a.symm b).trans (Equiv.Set.sumCompl T))
  refine ⟨e,?_,?_⟩
  · intro x hx
    simp only [e,Equiv.trans_apply,Equiv.Set.sumCompl_symm_apply_of_notMem hx,
      Equiv.sumCongr_apply,Sum.map_inr,Equiv.Set.sumCompl_apply_inr]
    rfl
  · intro x hx
    simp only [e,Equiv.trans_apply,Equiv.Set.sumCompl_symm_apply_of_mem hx,
      Equiv.sumCongr_apply,Sum.map_inl,Equiv.Set.sumCompl_apply_inl]
    exact congrArg Subtype.val (a.apply_symm_apply ⟨x,hx⟩)

theorem theorem_P097L012 {X : Type u} {Y : Type v} (f : X ↪ Y) (g : Y ↪ X) :
    ∃ e : X ≃ Y, (∀ x ∈ Xx f g ∪ Xinf f g, e x = f x) ∧
      (∀ x ∈ Xy f g, g (e x) = x) := by
  have hf : BijOn f (Xy f g)ᶜ (Yy f g)ᶜ := by
    refine ⟨fun x hx hy => hx (((OriginMembershipStep f g).2.1 x).mp hy),f.injective.injOn,?_⟩
    intro y hy
    have hr : y ∈ range f := by
      by_contra hn
      exact hy ((ParentlessInOrigin f g).2 y hn)
    obtain ⟨x,rfl⟩ := hr
    exact ⟨x,fun hx => hy (((OriginMembershipStep f g).2.1 x).mpr hx),rfl⟩
  obtain ⟨e,he,hg⟩ := ComplementBijectionsCombine f g _ _ hf (BackwardOriginBijOn f g)
  refine ⟨e,fun x hx => he x ?_,hg⟩
  rcases hx with hx | hx
  · exact fun hy => disjoint_left.mp (AncestryClassesDecomposeCarriers f g).1.1 hx hy
  · exact fun hy => hx (Or.inr hy)
abbrev AncestryBijectionsCombine := @theorem_P097L012

theorem theorem_P096L014 {X : Type u} {Y : Type v}
    (hf : DominatedBy X Y) (hg : DominatedBy Y X) : Nonempty (X ≃ Y) := by
  obtain ⟨f⟩ := hf
  obtain ⟨g⟩ := hg
  obtain ⟨e,_,_⟩ := AncestryBijectionsCombine f g
  exact ⟨e⟩
abbrev SchroderBernstein := @theorem_P096L014

theorem exercise_P097L017 {X : Type u} {Y : Type v} (f : X → Y) (g : Y → X) :
    ∃ A : Set X, ∃ B : Set Y, f '' A = B ∧ g '' Bᶜ = Aᶜ := by
  let T : Set X →o Set X :=
    { toFun := fun A => (g '' (f '' A)ᶜ)ᶜ
      monotone' := by intro A B h; dsimp; gcongr }
  refine ⟨T.lfp,f '' T.lfp,rfl,?_⟩
  exact compl_injective (by rw [compl_compl]; exact T.map_lfp)
abbrev TwoMapsComplementPartition := @exercise_P097L017

theorem theorem_P097L015 {X : Type u} {Y : Type v} (f : X ↪ Y) (g : Y ↪ X)
    (A : Set X) (B : Set Y) (hf : f '' A = B) (hg : g '' Bᶜ = Aᶜ) :
    ∃ e : X ≃ Y, (∀ x ∈ A, e x = f x) ∧ (∀ x ∉ A, g (e x) = x) := by
  have hfb : BijOn f A B := by rw [← hf]; exact f.injective.injOn.bijOn_image
  have hgb : BijOn g Bᶜ Aᶜ := by rw [← hg]; exact g.injective.injOn.bijOn_image
  simpa only [compl_compl,mem_compl_iff,not_not] using
    ComplementBijectionsCombine f g Aᶜ Bᶜ (by simpa only [compl_compl] using hfb) hgb
abbrev ComplementPartitionGivesSchroderBernstein := @theorem_P097L015

theorem theorem_P097L022 (X : Type u) (Y : Type v) : DominatedBy X Y ∨ DominatedBy Y X :=
  Function.Embedding.total X Y
abbrev SetDominationComparable := theorem_P097L022

end Halmos.NaiveSetTheory.Section22
