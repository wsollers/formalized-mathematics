import Kinsey.TopologyOfSurfaces.Chapter05.PlaneMaps
import Kinsey.TopologyOfSurfaces.Chapter05.Heawood

/-! Five colors are enough for maps on the sphere and in the plane. A country with at most five neighbors
is merged with one neighbor, or with two neighbors that do not border each other. The smaller map is
colored, and the country then gets a color that its neighbors leave free. -/

namespace Kinsey.TopologyOfSurfaces.Chapter05
open Topology Function Chapter04 Chapter04.Words Finset
open scoped Classical
noncomputable section

namespace RegionData
variable {V E F : Type} [DecidableEq V] [DecidableEq E] [DecidableEq F] [Fintype V] [Fintype E] [Fintype F]

/-- How often a country lies on the two sides of a border, mod 2. -/
def touch {A B : Type} [DecidableEq A] (D : Links A B) (x : A) (e : B) : ZMod 2 :=
  (if D e false = x then 1 else 0) + (if D e true = x then 1 else 0)

omit [DecidableEq E] [Fintype E] [Fintype F] in
lemma touch_single (D : Links F E) (x : F) (e : E) : touch D x e = if single D x e then 1 else 0 := by
  unfold touch single endsOf
  by_cases a : D e false = x <;> by_cases b : D e true = x
  · rw [if_pos a,if_pos b,if_neg fun h => h.1 (a.trans b.symm)]; decide
  · rw [if_pos a,if_neg b,if_pos ⟨fun h => b (h.symm.trans a),by simp [a]⟩,add_zero]
  · rw [if_neg a,if_pos b,if_pos ⟨fun h => a (h.trans b),by simp [b]⟩,zero_add]
  · rw [if_neg a,if_neg b,if_neg fun h => by
      rcases mem_insert.mp h.2 with k | k
      · exact a k.symm
      · exact b (mem_singleton.mp k).symm]
    decide

/-- Around every country the changes of a mod 2 function on the vertices cancel. -/
def Closed (M : RegionData V E F) : Prop := ∀ (x : F) (u : V → ZMod 2),
  ∑ e, touch M.country x e * (u (M.vertex e false) + u (M.vertex e true)) = 0

private def fold (x y : F) (h : x ≠ y) (f : F) : {f // f ≠ y} := if k : f = y then ⟨x,h⟩ else ⟨f,k⟩

omit [Fintype F] in
private lemma fold_ne {x y f : F} (h : x ≠ y) (k : f ≠ y) : fold x y h f = ⟨f,k⟩ := dif_neg k
omit [Fintype F] in
private lemma fold_eq {x y : F} (h : x ≠ y) : fold x y h y = ⟨x,h⟩ := dif_pos rfl

private lemma fold_same {x y f g : F} (h : x ≠ y) (e : fold x y h f = fold x y h g) :
    f = g ∨ (f = x ∨ f = y) ∧ (g = x ∨ g = y) := by
  by_cases a : f = y <;> by_cases b : g = y
  · exact .inl (a.trans b.symm)
  · rw [a,fold_eq,fold_ne h b] at e
    exact .inr ⟨.inr a,.inl (congrArg Subtype.val e).symm⟩
  · rw [b,fold_eq,fold_ne h a] at e
    exact .inr ⟨.inl (congrArg Subtype.val e),.inr b⟩
  · rw [fold_ne h a,fold_ne h b] at e
    exact .inl (congrArg Subtype.val e)

/-- Erasing one border between two different countries merges them, without changing the Euler number. -/
lemma merge (M : RegionData V E F) (hM : M.Closed) {a : E} {x y : F} (h : x ≠ y)
    (ha : endsOf M.country a = {x,y}) :
    ∃ N : RegionData V {e // e ≠ a} {f // f ≠ y}, N.Closed ∧ N.chi = M.chi ∧
      ∀ e b, N.country e b = fold x y h (M.country e.1 b) := by
  have two : (M.country a false = x ∧ M.country a true = y) ∨ (M.country a false = y ∧ M.country a true = x) := by
    have m0 : M.country a false ∈ ({x,y} : Finset F) := ha ▸ mem_insert_self _ _
    have m1 : M.country a true ∈ ({x,y} : Finset F) := ha ▸ mem_insert_of_mem (mem_singleton_self _)
    have mx : x ∈ endsOf M.country a := ha ▸ mem_insert_self _ _
    have my : y ∈ endsOf M.country a := ha ▸ mem_insert_of_mem (mem_singleton_self _)
    simp only [endsOf,mem_insert,mem_singleton] at m0 m1 mx my
    grind
  let D : Links {f // f ≠ y} {e // e ≠ a} := fun e b => fold x y h (M.country e.1 b)
  let L : Links V {e // e ≠ a} := fun e b => M.vertex e.1 b
  have hit (f : F) (g : {f // f ≠ y}) : (if fold x y h f = g then 1 else 0 : ZMod 2) =
      (if f = g.1 then 1 else 0) + if g.1 = x then (if f = y then 1 else 0) else 0 := by
    by_cases k : f = y
    · have : ¬ f = g.1 := fun e => g.2 (e.symm.trans k)
      rw [if_neg this,if_pos k,k,fold_eq,zero_add]
      exact if_congr ⟨fun e => (congrArg Subtype.val e).symm,fun e => Subtype.ext e.symm⟩ rfl rfl
    · rw [fold_ne h k,if_neg k,ite_self,add_zero]
      exact if_congr Subtype.ext_iff rfl rfl
  have hits (g : {f // f ≠ y}) (e : {e // e ≠ a}) : touch D g e =
      touch M.country g.1 e.1 + if g.1 = x then touch M.country y e.1 else 0 := by
    change (if fold x y h _ = g then 1 else 0) + (if fold x y h _ = g then 1 else 0) = _
    rw [hit,hit]
    unfold touch
    by_cases k : g.1 = x
    · simp only [if_pos k]; ring
    · simp only [if_neg k]; ring
  have rest (s : E → ZMod 2) (z : s a = 0) : ∑ e : {e // e ≠ a}, s e.1 = ∑ e, s e := by
    rw [← Finset.sum_subtype (univ.erase a) (fun e => by simp) s]
    exact sum_erase _ z
  have cl (g : {f // f ≠ y}) (u : V → ZMod 2) :
      ∑ e, touch D g e * (u (L e false) + u (L e true)) = 0 := by
    have z : touch M.country g.1 a + (if g.1 = x then touch M.country y a else 0) = 0 := by
      unfold touch
      have q := g.2
      rcases two with ⟨r,s⟩ | ⟨r,s⟩ <;> rw [r,s] <;> by_cases k : g.1 = x
      · rw [k,if_pos rfl,if_neg h.symm,if_pos rfl,if_neg h,if_pos rfl]; decide
      · rw [if_neg (Ne.symm k),if_neg (Ne.symm q),if_neg k]; decide
      · rw [k,if_neg h.symm,if_pos rfl,if_pos rfl,if_pos rfl,if_neg h]; decide
      · rw [if_neg (Ne.symm k),if_neg (Ne.symm q),if_neg k]; decide
    let s (e : E) : ZMod 2 := (touch M.country g.1 e + if g.1 = x then touch M.country y e else 0) *
      (u (M.vertex e false) + u (M.vertex e true))
    have z' : s a = 0 := by change _ * _ = _; rw [z,zero_mul]
    have e1 : ∑ e, touch D g e * (u (L e false) + u (L e true)) = ∑ e : {e // e ≠ a}, s e.1 :=
      sum_congr rfl fun e _ => by rw [hits]
    refine (e1.trans (rest s z')).trans ?_
    change ∑ e, (touch M.country g.1 e + if g.1 = x then touch M.country y e else 0) * _ = _
    by_cases k : g.1 = x
    · simp only [if_pos k,add_mul,sum_add_distrib]
      rw [hM,hM,add_zero]
    · simp only [if_neg k,add_zero]
      exact hM _ _
  have change (p : V → Prop) (v w : V) :
      ((if p v then 1 else 0) + (if p w then 1 else 0) : ZMod 2) ≠ 0 ↔ p v ≠ p w := by
    by_cases a : p v <;> by_cases b : p w <;> simp [a,b]; decide
  have prim : Spans L univ := by
    refine ⟨M.primal.1,fun v w p hp => M.primal.2 v w p fun e _ => ?_⟩
    by_cases k : e = a
    · by_contra n
      rw [k] at n
      obtain ⟨d,hd,_,hn⟩ := M.circuit x p a ⟨by rcases two with t | t <;> rw [t.1,t.2]; exacts [h,h.symm],
        ha ▸ mem_insert_self _ _⟩ n
      exact hn (hp ⟨d,hd⟩ (mem_univ _))
    · exact hp ⟨e,k⟩ (mem_univ _)
  have du : Spans D univ := by
    refine ⟨⟨⟨x,h⟩⟩,fun v w p hp => ?_⟩
    have q := M.dual.2 v.1 w.1 (fun f => p (fold x y h f)) fun e _ => by
      by_cases k : e = a
      · rw [k]
        have : fold x y h x = fold x y h y := (fold_ne h h).trans (fold_eq h).symm
        rcases two with t | t <;> rw [t.1,t.2]
        · exact congrArg p this
        · exact congrArg p this.symm
      · exact hp ⟨e,k⟩ (mem_univ _)
    simpa only [fold_ne h v.2,fold_ne h w.2] using q
  refine ⟨⟨L,D,prim,du,fun g p e s n => ?_⟩,cl,?_,fun _ _ => rfl⟩
  · by_contra no
    push Not at no
    have t := cl g fun v => if p v then 1 else 0
    rw [sum_eq_single_of_mem e (mem_univ _) fun d _ k => by
      by_cases m : single D g d
      · by_contra r
        exact (change p _ _).mp (right_ne_zero_of_mul r) (no d k m)
      · rw [touch_single,if_neg m,zero_mul],touch_single,if_pos s,one_mul] at t
    exact (change p _ _).mpr n t
  · have e1 : Fintype.card {e // e ≠ a} = Fintype.card E - 1 := by
      rw [Fintype.card_subtype_compl,Fintype.card_subtype_eq]
    have f1 : Fintype.card {f // f ≠ y} = Fintype.card F - 1 := by
      rw [Fintype.card_subtype_compl,Fintype.card_subtype_eq]
    have e0 := Fintype.card_pos_iff.mpr ⟨a⟩
    have f0 := Fintype.card_pos_iff.mpr ⟨y⟩
    unfold chi
    rw [e1,f1]
    omega

omit [DecidableEq V] [Fintype V] [Fintype F] in
/-- Countries that are not merged keep their borders. -/
lemma merge_adj {M : RegionData V E F} {a : E} {x y : F} {h : x ≠ y} (ha : endsOf M.country a = {x,y})
    {N : RegionData V {e // e ≠ a} {f // f ≠ y}} (hN : ∀ e b, N.country e b = fold x y h (M.country e.1 b))
    {f g : F} (k : M.p115_l24.Adj f g) (n : fold x y h f ≠ fold x y h g) :
    N.p115_l24.Adj (fold x y h f) (fold x y h g) := by
  obtain ⟨_,e,he⟩ := k
  have im (e : {e // e ≠ a}) : endsOf N.country e = (endsOf M.country e.1).image (fold x y h) := by
    unfold endsOf; rw [hN,hN,image_insert,image_singleton]
  have ne : e ≠ a := by
    rintro rfl
    rw [ha] at he
    have i := congrArg (image (fold x y h)) he
    rw [image_insert,image_singleton,image_insert,image_singleton,fold_ne h h,fold_eq,pair_eq_singleton] at i
    have i0 : fold x y h f ∈ ({⟨x,h⟩} : Finset {f // f ≠ y}) := i ▸ mem_insert_self _ _
    have i1 : fold x y h g ∈ ({⟨x,h⟩} : Finset {f // f ≠ y}) := i ▸ mem_insert_of_mem (mem_singleton_self _)
    exact n ((mem_singleton.mp i0).trans (mem_singleton.mp i1).symm)
  exact ⟨n,⟨e,ne⟩,by rw [im,he,image_insert,image_singleton]⟩

omit [DecidableEq F] [Fintype F] in
private lemma extend (G : SimpleGraph F) {k : ℕ} (v : F) (C : F → Fin k)
    (ok : ∀ f g, f ≠ v → g ≠ v → G.Adj f g → C f ≠ C g) (s : Finset F) (hs : s.card < k)
    (all : ∀ w, G.Adj v w → ∃ t ∈ s, C t = C w) : G.Colorable k := by
  have lt : (s.image C).card < (univ : Finset (Fin k)).card := by
    rw [card_univ,Fintype.card_fin]; exact card_image_le.trans_lt hs
  obtain ⟨i,_,hi⟩ := exists_mem_notMem_of_card_lt_card lt
  have free (w) (h : G.Adj v w) : C w ≠ i := fun e => by
    obtain ⟨t,ht,q⟩ := all w h
    exact hi (mem_image.mpr ⟨t,ht,q.trans e⟩)
  refine ⟨SimpleGraph.Coloring.mk (fun f => if f = v then i else C f) fun {f g} h => ?_⟩
  by_cases a : f = v <;> by_cases b : g = v
  · exact absurd (a.trans b.symm) h.ne
  · rw [if_pos a,if_neg b]; exact (free g (a ▸ h)).symm
  · rw [if_neg a,if_pos b]; exact free f (b ▸ h.symm)
  · rw [if_neg a,if_neg b]; exact ok f g a b h

/-- A closed incidence pattern with the Euler number of the sphere can be colored with five colors. -/
theorem five_colors (n : ℕ) : ∀ {V E F : Type} [DecidableEq V] [DecidableEq E] [DecidableEq F] [Fintype V]
    [Fintype E] [Fintype F] (M : RegionData V E F), Fintype.card F = n → M.Closed → 2 ≤ M.chi →
    M.p115_l24.Colorable 5 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro V E F _ _ _ _ _ _ M size hM hc
  by_cases small : Fintype.card F ≤ 5
  · exact (M.p115_l24.colorable_of_fintype).mono small
  push Not at small
  set G := M.p115_l24 with hG
  have less (y : F) : Fintype.card {f // f ≠ y} < n := by
    rw [Fintype.card_subtype_compl,Fintype.card_subtype_eq]; omega
  have bound (u : Finset F) (hu : 2 ≤ u.card) : (∑ x ∈ u, (near G u x).card : ℤ) ≤ 6 * (u.card - 2) ∨
      ∑ x ∈ u, (near G u x).card ≤ 4 := by
    obtain ⟨s,hs,hne,hi,hb⟩ := M.representative_count u
    by_cases three : 3 ≤ s.card
    · left
      have := M.p117_l16_induced (card_pos.mp (by omega)) hs three hne hi
      have hb' : ((∑ x ∈ u, (near G u x).card : ℕ) : ℤ) ≤ ((s.card * 2 : ℕ) : ℤ) := by exact_mod_cast hb
      push_cast at hb'
      linarith
    · right; exact hb.trans (by omega)
  obtain ⟨v,-,hv⟩ := p117_l02 G 6 univ (by
    rw [card_univ]
    rcases bound univ (by rw [card_univ]; omega) with b | b
    · rw [card_univ] at b
      have : ((∑ x, (near G univ x).card : ℕ) : ℤ) < ((Fintype.card F * 6 : ℕ) : ℤ) := by push_cast; linarith
      exact_mod_cast this
    · omega)
  have mem (w) : w ∈ near G univ v ↔ G.Adj v w := by simp [near]
  obtain ⟨y,hy⟩ : ∃ y, G.Adj v y := by
    by_contra no
    push Not at no
    obtain ⟨w,hw⟩ := Fintype.exists_ne_of_one_lt_card (by omega) v
    have q := M.dual.2 w v (· = v) fun e _ => by
      by_contra ne
      by_cases a : M.country e false = v
      · have b : M.country e true ≠ v := fun b => ne (by rw [a,b])
        exact no _ ⟨b.symm,e,by unfold endsOf; rw [a]⟩
      · have b : M.country e true = v := by_contra fun b => ne (propext (iff_of_false a b))
        exact no _ ⟨Ne.symm a,e,by unfold endsOf; rw [b,pair_comm]⟩
    exact hw (q.mpr rfl)
  by_cases four : (near G univ v).card < 5
  · obtain ⟨ne,a,ha⟩ := hy
    obtain ⟨N,hN,chi,con⟩ := M.merge hM ne.symm (ha.trans (pair_comm _ _))
    obtain ⟨c⟩ := ih _ (less v) N rfl hN (chi ▸ hc)
    refine extend G v (fun f => c (fold y v ne.symm f)) (fun f g hf hg h => ?_) _ four fun w h => ⟨w,(mem w).mpr h,rfl⟩
    refine c.valid (merge_adj (ha.trans (pair_comm _ _)) con h fun e => ?_)
    rw [fold_ne _ hf,fold_ne _ hg] at e
    exact h.ne (congrArg Subtype.val e)
  have five : (near G univ v).card = 5 := by omega
  obtain ⟨y,z,hy,hz,yz,no⟩ : ∃ y z, G.Adj v y ∧ G.Adj v z ∧ y ≠ z ∧ ¬ G.Adj y z := by
    by_contra all
    push Not at all
    have full : ∀ x ∈ near G univ v, (near G (near G univ v) x).card = 4 := fun x hx => by
      have : near G (near G univ v) x = (near G univ v).erase x := by
        ext w
        rw [near,mem_filter,mem_erase]
        exact ⟨fun h => ⟨h.2.ne',h.1⟩,fun h => ⟨h.2,all _ _ ((mem _).mp hx) ((mem _).mp h.2) h.1.symm⟩⟩
      rw [this,card_erase_of_mem hx,five]
    have t : ∑ x ∈ near G univ v, (near G (near G univ v) x).card = 20 := by
      rw [sum_congr rfl full,sum_const,five]; rfl
    rcases bound (near G univ v) (by omega) with b | b
    · have t' : (∑ x ∈ near G univ v, (near G (near G univ v) x).card : ℤ) = 20 := by exact_mod_cast t
      rw [t',five] at b
      norm_num at b
    · omega
  have ⟨ny,a,ha⟩ := hy
  obtain ⟨N,hN,chi,con⟩ := M.merge hM ny ha
  have fv : fold v y ny v = ⟨v,ny⟩ := fold_ne ny ny
  have fy : fold v y ny y = ⟨v,ny⟩ := fold_eq ny
  have fz : fold v y ny z = ⟨z,yz.symm⟩ := fold_ne ny yz.symm
  have nz : (⟨v,ny⟩ : {f // f ≠ y}) ≠ ⟨z,yz.symm⟩ := fun e => hz.ne (congrArg Subtype.val e)
  have hz' : N.p115_l24.Adj ⟨v,ny⟩ ⟨z,yz.symm⟩ := by
    have := merge_adj ha con hz (by rw [fv,fz]; exact nz)
    rwa [fv,fz] at this
  obtain ⟨_,b,hb⟩ := hz'
  obtain ⟨K,hK,chi',con'⟩ := N.merge hN nz hb
  obtain ⟨c⟩ := ih _ (by rw [Fintype.card_subtype_compl,Fintype.card_subtype_eq]; exact (Nat.sub_le _ _).trans_lt (less y))
    K rfl hK (by rw [chi',chi]; exact hc)
  let C (f : F) := c (fold _ _ nz (fold v y ny f))
  have same : C y = C z := by
    change c _ = c _
    rw [fy,fz,fold_eq,fold_ne nz nz]
  refine extend G v C (fun f g hf hg h => ?_) ((near G univ v).erase z) (by
    rw [card_erase_of_mem ((mem z).mpr hz),five]; decide) fun w h => ?_
  · have one : fold v y ny f ≠ fold v y ny g := fun e => by
      rcases fold_same ny e with e | ⟨e1 | e1,e2 | e2⟩
      · exact h.ne e
      · exact hf e1
      · exact hf e1
      · exact hg e2
      · exact h.ne (e1.trans e2.symm)
    refine c.valid (merge_adj hb con' (merge_adj ha con h one) fun e => ?_)
    have what (t : F) (ht : t ≠ v) (k : fold v y ny t = ⟨v,ny⟩ ∨ fold v y ny t = ⟨z,yz.symm⟩) : t = y ∨ t = z := by
      by_cases q : t = y
      · exact .inl q
      · rw [fold_ne ny q] at k
        exact k.elim (fun k => absurd (congrArg Subtype.val k) ht) fun k => .inr (congrArg Subtype.val k)
    rcases fold_same nz e with e | ⟨e1,e2⟩
    · exact one e
    · rcases what f hf e1 with rfl | rfl <;> rcases what g hg e2 with rfl | rfl
      · exact h.ne rfl
      · exact no h
      · exact no h.symm
      · exact h.ne rfl
  · by_cases e : w = z
    · exact ⟨y,mem_erase.mpr ⟨yz,(mem y).mpr hy⟩,e ▸ same⟩
    · exact ⟨w,mem_erase.mpr ⟨e,(mem w).mpr h⟩,rfl⟩

end RegionData

/-- Five colors are enough for every map on the sphere. -/
theorem sphere_five (M : DrawnMap Chapter01.Globe) : M.neighbors.Colorable 5 := by
  obtain ⟨e⟩ := sphere_named 0 (by simp)
  haveI := one_connected (⟨false,0,0,by simp⟩ : Normal).word
  haveI : ConnectedSpace Chapter01.Globe := e.surjective.connectedSpace e.continuous
  have t := M.chi_standard (a := ⟨false,0,0,by simp⟩) rfl e.symm
  haveI : ConnectedSpace (Pasted M.countries) := M.fits.symm.surjective.connectedSpace M.fits.symm.continuous
  have b := Countries.regions_chi M.some M.sides M.shared
  obtain ⟨c⟩ := (Countries.regions M.some M.sides M.shared).five_colors _ rfl (fun x u => by
      rw [← Countries.single_sum M.shared x u,sum_filter]
      refine sum_congr rfl fun e _ => ?_
      rw [RegionData.touch_single,ite_mul,one_mul,zero_mul]; rfl)
    (le_trans (by change 2 ≤ M.chi; rw [t]; decide) b.1)
  refine ⟨SimpleGraph.Coloring.mk (fun i => c (Countries.inner i)) ?_⟩
  rintro i j ⟨n,f,g,rfl,rfl,e⟩
  exact c.valid (Countries.neighbors_meet M.some M.sides M.shared n e)

/-- Page 110. Five colors are enough for every map in the plane. -/
theorem p116_l06 (P : PlaneMap) : P.neighbors.Colorable 5 := (p116_l14_projection 5).1.mpr sphere_five P
abbrev FiveColorsInPlane := p116_l06

/-- Theorem 5.25 away from the sphere. A map on a connected surface whose Euler number is at most one,
with or without boundary, can be colored with the Heawood number of colors. -/
theorem heawood_maps {X : Type} [TopologicalSpace X] [ConnectedSpace X] (M : DrawnMap X) (h : M.chi ≤ 1) :
    M.neighbors.Colorable (Heawood M.chi) := by
  by_cases pos : 0 < M.chi
  · rw [show M.chi = 1 by omega,table_5_3.2.1]
    exact M.color_six (.inl pos)
  obtain ⟨lo,lt⟩ := p120_l14 (le_of_not_gt pos)
  refine M.color (fun c hc _ n hn => ?_) (by omega)
  have gap : 0 ≤ (n : ℤ) - Heawood M.chi - 1 := by omega
  have lower : 0 ≤ (Heawood M.chi : ℤ) - 6 := by omega
  nlinarith [mul_nonneg gap lower]

end
end Kinsey.TopologyOfSurfaces.Chapter05
