import Tao.Analysis1.Chapter08.GoodSets
import Mathlib.SetTheory.Cardinal.SchroederBernstein

namespace Tao.Analysis1.Chapter08
open Chapter03 Function Set
universe u
variable {X Y : Type*}

-- 225:42-226:4 The subset predicate is realized on the domain of a partial matching.
theorem exercise_8_5_15_hint (M : Set (Y × X)) (a : M.InjOn Prod.fst) (b : M.InjOn Prod.snd) :
    SizeAtMost ↥(Prod.fst '' M) X := by
  let e := Set.BijOn.equiv Prod.fst a.bijOn_image
  exact ⟨fun y => (e.symm y).val.2,fun y z h =>
    e.symm.injective (Subtype.ext (b (e.symm y).property (e.symm z).property h))⟩
abbrev MatchedSubsetEmbeds := @exercise_8_5_15_hint

-- 225:39-226:4 A maximal partial matching must exhaust the second carrier when the first cannot embed.
theorem exercise_8_5_15 [Nonempty X] [Nonempty Y] (h : ¬ SizeAtMost X Y) :
    SizeAtMost Y X := by
  let S := {M : Set (Y × X) | M.InjOn Prod.fst ∧ M.InjOn Prod.snd}
  obtain ⟨M,m⟩ : ∃ M, Maximal (· ∈ S) M := by
    apply zorn_subset
    intro c sub chain
    refine ⟨⋃₀ c,⟨?_,?_⟩,fun _ k => subset_sUnion_of_mem k⟩
    · rintro p ⟨A,a,hp⟩ q ⟨B,b,hq⟩ e
      exact (chain.total a b).elim (fun l => (sub b).1 (l hp) hq e)
        fun l => (sub a).1 hp (l hq) e
    · rintro p ⟨A,a,hp⟩ q ⟨B,b,hq⟩ e
      exact (chain.total a b).elim (fun l => (sub b).2 (l hp) hq e)
        fun l => (sub a).2 hp (l hq) e
  have missing : ∃ x, x ∉ Prod.snd '' M := by
    by_contra! full
    let e := Set.BijOn.equiv Prod.snd m.1.2.bijOn_image
    let f := fun x => e.symm ⟨x,full x⟩
    apply h
    refine ⟨fun x => (f x).val.1,fun x y eq => ?_⟩
    exact congrArg Subtype.val (e.symm.injective (Subtype.ext (m.1.1 (f x).property (f y).property eq)))
  obtain ⟨x,nx⟩ := missing
  have all (y : Y) : y ∈ Prod.fst '' M := by
    by_contra ny
    have fresh : (y,x) ∉ M := fun h => ny ⟨_,h,rfl⟩
    have v : insert (y,x) M ∈ S :=
      ⟨(injOn_insert fresh).mpr ⟨m.1.1,ny⟩,(injOn_insert fresh).mpr ⟨m.1.2,nx⟩⟩
    exact ny ⟨(y,x),m.2 v (subset_insert _ _) (mem_insert _ _),rfl⟩
  obtain ⟨f,inj⟩ := MatchedSubsetEmbeds M m.1.1 m.1.2
  exact ⟨fun y => f ⟨y,all y⟩,fun _ _ e => congrArg Subtype.val (inj e)⟩
abbrev CompareNonemptySizes := @exercise_8_5_15

-- 226:4-5 All cardinalities compare; mutual embeddability gives equality.
theorem p226_l04 (X Y : Type*) :
    (SizeAtMost X Y ∨ SizeAtMost Y X) ∧ (SizeAtMost X Y → SizeAtMost Y X → Equinumerous X Y) := by
  refine ⟨?_,exercise_8_3_3⟩
  rcases Embedding.total X Y with left | right
  · obtain ⟨e⟩ := left
    exact .inl ⟨e,e.injective⟩
  · obtain ⟨e⟩ := right
    exact .inr ⟨e,e.injective⟩
abbrev CardinalComparison := p226_l04

-- 226:6-13 Partial orders form a subtype of the pointwise order on relations.
abbrev exercise_8_5_16_orders (X : Type*) := {r : X → X → Prop // PosetLaws X r}
abbrev OrdersOn := exercise_8_5_16_orders

-- 226:9-13 Coarsening means implication for every pair of carrier elements.
theorem exercise_8_5_16_partial (X : Type*) : PosetLaws (OrdersOn X) (· ≤ ·) ∧
    (∀ r s : OrdersOn X, r ≤ s ↔ ∀ x y : X, r.val x y → s.val x y) :=
  ⟨inferInstance,fun _ _ => Iff.rfl⟩
abbrev RefinementOrder := exercise_8_5_16_partial

-- 226:7-11 Divisibility is strictly coarser than usual comparison on positive naturals.
theorem exercise_8_5_16_divides :
    (fun a b : PosNat => a.val ∣ b.val) < (fun a b : PosNat => a.val ≤ b.val) := by
  refine lt_of_le_not_ge (fun a b h => Nat.le_of_dvd (Nat.pos_of_ne_zero b.property) h) ?_
  intro k
  exact (by decide : ¬ (2:ℕ) ∣ 3) (k ⟨2,by decide⟩ ⟨3,by decide⟩ (by decide))
abbrev DivisibilityRefined := exercise_8_5_16_divides

def equalityOrder (X : Type*) : OrdersOn X :=
  ⟨Eq,(ThreeOrderLaws _).mpr ⟨fun _ => rfl,fun _ _ e _ => e,fun _ _ _ => Eq.trans⟩⟩

-- 226:9-15 The underlying carrier cannot in general be identified with its space of orders.
theorem exercise_8_5_16_obstruction : Nonempty (OrdersOn Empty) ∧
    ¬ Nonempty (OrdersOn Empty ≃ Empty) :=
  ⟨⟨equalityOrder Empty⟩,fun ⟨e⟩ => (e (equalityOrder Empty)).elim⟩
abbrev OrderCarrierMismatch := exercise_8_5_16_obstruction

-- 226:14 Equality is the unique minimal order.
theorem exercise_8_5_16_min (r : OrdersOn X) : IsMin r ↔ r = equalityOrder X := by
  have least (s : OrdersOn X) : equalityOrder X ≤ s := by
    intro x y e
    change x = y at e
    subst y
    exact s.property.refl x
  exact ⟨fun h => le_antisymm (h (least _)) (least _),fun e => e.symm ▸
    (show IsMin (equalityOrder X) from fun s _ => least s)⟩
abbrev EqualityIsMinimalOrder := @exercise_8_5_16_min

-- 226:15-17 Use the Zorn construction of the linear extension theorem on this relation.
theorem exercise_8_5_16_extend (r : OrdersOn X) :
    ∃ s : OrdersOn X, r ≤ s ∧ ∀ x y, s.val x y ∨ s.val y x := by
  letI : IsPartialOrder X r.val := r.property
  obtain ⟨s,h,k⟩ := extend_partialOrder r.val
  exact ⟨⟨s,h.toIsPartialOrder⟩,k,h.total⟩
abbrev RefineToTotalOrder := @exercise_8_5_16_extend

-- 226:14-15 Maximal orders are precisely total orders of X.
theorem exercise_8_5_16_max (r : OrdersOn X) :
    IsMax r ↔ ∀ x y, r.val x y ∨ r.val y x := by
  constructor
  · intro h
    obtain ⟨s,e,t⟩ := RefineToTotalOrder r
    rw [le_antisymm e (h e)]
    exact t
  · intro t s rs x y hs
    rcases t x y with l | l
    · exact l
    · have e := s.property.antisymm x y hs (rs _ _ l)
      subst y
      exact r.property.refl _
abbrev MaximalOrdersAreTotal := @exercise_8_5_16_max

/- A single chain-union argument works for partial transversals, chains and packings. -/
theorem maximalPairwise {T : Type u} (z : ZornPrinciple.{u}) (D : Set T) (r : T → T → Prop) :
    ∃ M : Set T, M ⊆ D ∧ M.Pairwise r ∧
      ∀ N, N ⊆ D → N.Pairwise r → M ⊆ N → N ⊆ M := by
  let S := {M : Set T | M ⊆ D ∧ M.Pairwise r}
  letI : Nonempty ↥S := ⟨⟨∅,empty_subset _,pairwise_empty _⟩⟩
  have b (c : Set ↥S) (chain : TotalSubset c) : BddAbove c := by
    let U := {x | ∃ A ∈ c, x ∈ (A : ↥S).val}
    have h : U ∈ S := by
      constructor
      · rintro x ⟨A,_,hx⟩; exact A.property.1 hx
      · rintro x ⟨A,hA,hx⟩ y ⟨B,hB,hy⟩ ne
        rcases chain.total hA hB with e | e
        · exact B.property.2 (e hx) hy ne
        · exact A.property.2 hx (e hy) ne
    exact ⟨⟨U,h⟩,fun A ha x hx => ⟨A,ha,hx⟩⟩
  obtain ⟨M,m⟩ := z ↥S b
  exact ⟨M.val,M.property.1,M.property.2,fun N n p h => m (b := (⟨N,n,p⟩ : S)) h⟩

-- 226:19-22 A maximal partial transversal inside the union intersects each factor at most once.
theorem exercise_8_5_17_hint {I T : Type u} (z : ZornPrinciple.{u}) (A : I → Set T) :
    ∃ M ⊆ ⋃ i, A i, (∀ i, (M ∩ A i).Subsingleton) ∧
      ∀ N, N ⊆ ⋃ i, A i → (∀ i, (N ∩ A i).Subsingleton) → M ⊆ N → N ⊆ M := by
  let r := fun x y => ∀ i, x ∈ A i → y ∉ A i
  obtain ⟨M,m,p,k⟩ := maximalPairwise z (⋃ i, A i) r
  refine ⟨M,m,fun i x hx y hy => Classical.byContradiction fun ne =>
    p hx.1 hy.1 ne i hx.2 hy.2,fun N n t => k N n ?_⟩
  exact fun _ hx _ hy ne i a b => ne (t i ⟨hx,a⟩ ⟨hy,b⟩)
abbrev MaximalPartialTransversal := @exercise_8_5_17_hint

-- 226:18-23 A missed nonempty factor would allow adding a point.
theorem exercise_8_5_17 (z : ZornPrinciple.{u}) : Transversals.{u} := by
  intro I T A n d
  obtain ⟨M,m,p,k⟩ := MaximalPartialTransversal z A
  refine ⟨M,fun i => ncard_eq_one.mpr (exists_eq_singleton_iff_nonempty_subsingleton.mpr
    ⟨?_,p i⟩)⟩
  by_contra miss
  obtain ⟨x,hx⟩ := n i
  have only (j) (y) (hy : y ∈ M ∩ A j) (u : x ∈ A j) : False := by
    by_cases e : i = j
    · subst j; exact miss ⟨y,hy⟩
    · exact disjoint_left.mp (d e) hx u
  have t : ∀ j, (insert x M ∩ A j).Subsingleton := by
    rintro j y ⟨rfl|hy,hj⟩ w ⟨rfl|hw,hk⟩
    · rfl
    · exact (only j w ⟨hw,hk⟩ hj).elim
    · exact (only j y ⟨hy,hj⟩ hk).elim
    · exact p j ⟨hy,hj⟩ ⟨hw,hk⟩
  exact miss ⟨x,k _ (insert_subset (mem_iUnion.mpr ⟨i,hx⟩) m) t
    (subset_insert _ _) (mem_insert _ _),hx⟩
abbrev ZornTransversal := exercise_8_5_17

-- 226:23-25 Zorn and choice imply each other.
theorem exercise_8_5_17_iff : ZornPrinciple.{u} ↔ Selection.{u} :=
  ⟨fun z => ChoiceFromTransversal (ZornTransversal z),SelectionGivesZorn⟩
abbrev ZornIffSelection := exercise_8_5_17_iff

-- 226:26-29 Every poset admits an inclusion-maximal chain.
def exercise_8_5_18_property : Prop := ∀ (T : Type u) [PartialOrder T],
  ∃ M : Set T, IsMaxChain (· ≤ ·) M
abbrev HausdorffPrinciple := exercise_8_5_18_property.{u}

-- 226:26-29 Use Zorn on the family of chains, including the empty chain.
theorem exercise_8_5_18_forward (z : ZornPrinciple.{u}) : HausdorffPrinciple.{u} := by
  intro T po
  obtain ⟨M,_,p,k⟩ := maximalPairwise z (univ : Set T) fun x y => x ≤ y ∨ y ≤ x
  exact ⟨M,p,fun N n h => Subset.antisymm h (k N (subset_univ _) n h)⟩
abbrev ZornGivesMaximalChains := exercise_8_5_18_forward.{u}

-- 226:29-31 An upper bound of a maximal chain cannot be strictly increased.
theorem exercise_8_5_18_converse (hc : HausdorffPrinciple.{u}) : ZornPrinciple.{u} := by
  intro T po ne bound
  obtain ⟨M,c,k⟩ := hc T
  obtain ⟨x,hx⟩ := bound M c
  refine ⟨x,fun y le => hx ?_⟩
  have e := k (c.insert (a := y) fun _ h _ => Or.inr ((hx h).trans le)) (subset_insert y M)
  exact e.symm ▸ mem_insert y M
abbrev MaximalChainsGiveZorn := exercise_8_5_18_converse.{u}

-- 226:30-31 Hausdorff maximality is equivalent to selection.
theorem exercise_8_5_18_iff : HausdorffPrinciple.{u} ↔ Selection.{u} :=
  (show HausdorffPrinciple ↔ ZornPrinciple from
    ⟨MaximalChainsGiveZorn,ZornGivesMaximalChains⟩).trans ZornIffSelection
abbrev MaximalChainsIffSelection := exercise_8_5_18_iff.{u}

-- 226:47-227:6 A packing is disjoint and hits every member of the given family.
def exercise_8_5_20_property : Prop := ∀ (T : Type u) (Ω : Set (Set T)), ∅ ∉ Ω →
  ∃ D ⊆ Ω, D.Pairwise Disjoint ∧ ∀ C ∈ Ω, ∃ A ∈ D, (C ∩ A).Nonempty
abbrev PackingPrinciple := exercise_8_5_20_property.{u}

-- 227:6-8 Maximize among pairwise disjoint subcollections.
theorem exercise_8_5_20_hint {T : Type u} (z : ZornPrinciple.{u}) (Ω : Set (Set T)) :
    ∃ D ⊆ Ω, D.Pairwise Disjoint ∧ ∀ N, N ⊆ Ω → N.Pairwise Disjoint → D ⊆ N → N ⊆ D :=
  maximalPairwise z Ω Disjoint
abbrev MaximalDisjointCollection := @exercise_8_5_20_hint

-- 226:47-227:8 A set missing every chosen member could be added; nonemptiness excludes self-misses.
theorem exercise_8_5_20_forward (z : ZornPrinciple.{u}) : PackingPrinciple.{u} := by
  intro T Ω ne
  obtain ⟨D,d,p,k⟩ := MaximalDisjointCollection z Ω
  refine ⟨D,d,p,fun C hC => ?_⟩
  by_contra miss
  have dis (A) (a : A ∈ D) : Disjoint C A :=
    disjoint_left.mpr fun x hx hy => miss ⟨A,a,x,hx,hy⟩
  have t : (insert C D).Pairwise Disjoint := by
    rintro A (rfl|a) B (rfl|b) n
    · exact (n rfl).elim
    · exact dis _ b
    · exact (dis _ a).symm
    · exact p a b n
  have m := k _ (insert_subset hC d) t (subset_insert _ _) (mem_insert _ _)
  have empty : C = ∅ := eq_empty_iff_forall_notMem.mpr fun x hx =>
    disjoint_left.mp (dis C m) hx hx
  exact ne (empty ▸ hC)
abbrev ZornGivesPacking := exercise_8_5_20_forward.{u}

def edge {I T : Type*} (i : I) (x : T) : Set (I ⊕ T) := {.inl i,.inr x}

-- 227:10-11 The two tags prevent index-value collisions; edges meet exactly at equal endpoints.
theorem exercise_8_5_20_hint_pairs {I T : Type*} (i j : I) (x y : T) :
    (edge i x ∩ edge j y).Nonempty ↔ i = j ∨ x = y := by
  constructor
  · rintro ⟨p,h,k⟩
    cases p <;> simp [edge] at h k <;> grind
  · rintro (rfl|rfl)
    · exact ⟨.inl i,by simp [edge],by simp [edge]⟩
    · exact ⟨.inr x,by simp [edge],by simp [edge]⟩
abbrev TaggedEdgeIntersection := @exercise_8_5_20_hint_pairs

-- 227:8-11 For disjoint factors a hitting edge must have the same index; disjointness gives uniqueness.
theorem exercise_8_5_20_converse (pack : PackingPrinciple.{u}) : Transversals.{u} := by
  intro I T A n d
  let Ω : Set (Set (I ⊕ T)) := {E | ∃ i, ∃ x ∈ A i, E = edge i x}
  have ne : ∅ ∉ Ω := by
    rintro ⟨i,x,_,h⟩
    have : Sum.inl i ∈ edge i x := by simp [edge]
    rw [← h] at this
    exact this
  obtain ⟨D,sub,p,k⟩ := pack _ Ω ne
  let M := {x | ∃ i, x ∈ A i ∧ edge i x ∈ D}
  have same {i j : I} {x} (a : x ∈ A i) (b : x ∈ A j) : i = j :=
    Classical.byContradiction fun h => disjoint_left.mp (d h) a b
  refine ⟨M,fun i => ncard_eq_one.mpr ?_⟩
  obtain ⟨x,hx⟩ := n i
  obtain ⟨E,hE,meet⟩ := k (edge i x) ⟨i,x,hx,rfl⟩
  obtain ⟨j,y,hy,rfl⟩ := sub hE
  have e : i = j := ((TaggedEdgeIntersection i j x y).mp meet).elim id
    fun eq => same (eq ▸ hx) hy
  subst j
  refine ⟨y,Set.ext fun w => ⟨?_,?_⟩⟩
  · rintro ⟨⟨l,hl,hw⟩,hi⟩
    have li := same hl hi
    subst l
    have eq : edge i w = edge i y := Classical.byContradiction fun h =>
      disjoint_left.mp (p hw hE h) (show Sum.inl i ∈ edge i w by simp [edge]) (by simp [edge])
    have m : Sum.inr w ∈ edge i y := eq ▸ (show Sum.inr w ∈ edge i w by simp [edge])
    simpa [edge] using m
  · rintro rfl
    exact ⟨⟨i,hy,hE⟩,hy⟩
abbrev PackingGivesTransversal := exercise_8_5_20_converse.{u}

-- 227:8-10 The disjoint hitting principle is equivalent to selection.
theorem exercise_8_5_20_iff : PackingPrinciple.{u} ↔ Selection.{u} :=
  ⟨fun p => ChoiceFromTransversal (PackingGivesTransversal p),fun a => ZornGivesPacking (SelectionGivesZorn a)⟩
abbrev PackingIffSelection := exercise_8_5_20_iff.{u}

end Tao.Analysis1.Chapter08
