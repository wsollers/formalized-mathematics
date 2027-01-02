import Kinsey.TopologyOfSurfaces.Chapter10.PlanePolygons

/-!
Two planar regions tiled in the same way. A point of `ℂ × ℂ` records a point of the
first region together with its partner in the second. Tiles are loops in `ℂ × ℂ`
whose two shadows bound tiles of the two regions. A cut across one tile is made in
both shadows at once.
-/
namespace Kinsey.TopologyOfSurfaces.Chapter10.Tiling
open Set Metric Bornology Complex Topology PlaneLogs Function
noncomputable section

abbrev Pair := ℂ × ℂ

/-- The two shadows, in either order. -/
def Duo (f g : Pair → ℂ) : Prop :=
  (f = Prod.fst ∧ g = Prod.snd) ∨ (f = Prod.snd ∧ g = Prod.fst)

lemma Duo.symm {f g : Pair → ℂ} (h : Duo f g) : Duo g f := by
  rcases h with ⟨a,b⟩ | ⟨a,b⟩
  · exact Or.inr ⟨b,a⟩
  · exact Or.inl ⟨b,a⟩

lemma Duo.left {f g : Pair → ℂ} (h : Duo f g) : Continuous f := by
  rcases h with ⟨rfl,-⟩ | ⟨rfl,-⟩ <;> fun_prop

lemma Duo.right {f g : Pair → ℂ} (h : Duo f g) : Continuous g := h.symm.left

lemma Duo.ext {f g : Pair → ℂ} (h : Duo f g) {x y : Pair} (a : f x = f y) (b : g x = g y) :
    x = y := by
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact Prod.ext a b
  · exact Prod.ext b a

/-- Arcs in the two shadows are the shadows of one arc. -/
lemma Duo.lift {f g : Pair → ℂ} (h : Duo f g) {p q : Pair} {S S' : Set ℂ}
    (a : Arc S (f p) (f q)) (b : Arc S' (g p) (g q)) :
    ∃ P, Arc P p q ∧ f '' P = S ∧ g '' P = S' ∧ InjOn f P ∧ InjOn g P := by
  obtain ⟨α,i,a0,a1,rfl⟩ := a
  obtain ⟨β,j,b0,b1,rfl⟩ := b
  obtain ⟨γ,u,v⟩ : ∃ γ : C(unitInterval,Pair), (∀ t, f (γ t) = α t) ∧ ∀ t, g (γ t) = β t := by
    rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨α.prodMk β,fun _ => rfl,fun _ => rfl⟩
    · exact ⟨β.prodMk α,fun _ => rfl,fun _ => rfl⟩
  refine ⟨range γ,⟨γ,fun s t e => i ?_,h.ext ((u 0).trans a0) ((v 0).trans b0),
    h.ext ((u 1).trans a1) ((v 1).trans b1),rfl⟩,?_,?_,?_,?_⟩
  · rw [← u,← u,e]
  · rw [← range_comp]; exact congrArg range (funext u)
  · rw [← range_comp]; exact congrArg range (funext v)
  · rintro _ ⟨s,rfl⟩ _ ⟨t,rfl⟩ e
    rw [u,u] at e
    rw [i e]
  · rintro _ ⟨s,rfl⟩ _ ⟨t,rfl⟩ e
    rw [v,v] at e
    rw [j e]

/-- A loop with its inside. -/
def sheet (C : Set ℂ) : Set ℂ := inside C ∪ C

/-- One shadow of a tiling: `G` is the outer loop, `R` the added arcs. -/
structure Side (f : Pair → ℂ) (G R : Set Pair) (T : Set (Set Pair)) : Prop where
  inj : InjOn f (G ∪ R)
  free : ∀ K ∈ T, ∀ z ∈ inside (f '' K), z ∉ f '' (G ∪ R)
  cover : ⋃ K ∈ T, sheet (f '' K) = sheet (f '' G)
  cone : ∀ p, Conical (f '' R) p

/-- A tiling of both shadows. -/
structure Stage (f g : Pair → ℂ) (G R : Set Pair) (T : Set (Set Pair)) : Prop where
  duo : Duo f g
  base : Loop G
  compact : IsCompact R
  few : (R ∩ G).Finite
  finite : T.Finite
  loops : ∀ K ∈ T, Loop K
  within : ∀ K ∈ T, K ⊆ G ∪ R
  left : Side f G R T
  right : Side g G R T

lemma Stage.symm {f g : Pair → ℂ} {G R : Set Pair} {T : Set (Set Pair)}
    (s : Stage f g G R T) : Stage g f G R T :=
  ⟨s.duo.symm,s.base,s.compact,s.few,s.finite,s.loops,s.within,s.right,s.left⟩

/-- Every tile of `T'` lies in a tile of `T`, in both shadows. -/
def Finer (f g : Pair → ℂ) (T T' : Set (Set Pair)) : Prop :=
  ∀ K' ∈ T', ∃ K ∈ T, inside (f '' K') ⊆ inside (f '' K) ∧ inside (g '' K') ⊆ inside (g '' K)

lemma Finer.refl (f g : Pair → ℂ) (T : Set (Set Pair)) : Finer f g T T :=
  fun K h => ⟨K,h,Subset.rfl,Subset.rfl⟩

lemma Finer.trans {f g : Pair → ℂ} {T T' T'' : Set (Set Pair)} (h : Finer f g T T')
    (k : Finer f g T' T'') : Finer f g T T'' := fun K hK => by
  obtain ⟨L,hL,a,b⟩ := k K hK
  obtain ⟨M,hM,c,d⟩ := h L hL
  exact ⟨M,hM,a.trans c,b.trans d⟩

lemma Finer.symm {f g : Pair → ℂ} {T T' : Set (Set Pair)} (h : Finer f g T T') :
    Finer g f T T' := fun K hK => by
  obtain ⟨L,hL,a,b⟩ := h K hK
  exact ⟨L,hL,b,a⟩

/-- The tiling with one tile. -/
lemma start {f g : Pair → ℂ} (d : Duo f g) {G : Set Pair} (h : Loop G) (i : InjOn f G)
    (j : InjOn g G) : Stage f g G ∅ {G} := by
  have side {f : Pair → ℂ} (i : InjOn f G) : Side f G ∅ {G} := by
    refine ⟨by rwa [union_empty],?_,by simp,fun p => by rw [image_empty]; exact conical_empty p⟩
    rintro K hK z hz
    rw [mem_singleton_iff.mp hK] at hz
    rw [union_empty]
    exact hz.1
  refine ⟨d,h,isCompact_empty,by simp,finite_singleton G,?_,?_,side i,side j⟩
  · rintro K hK
    exact mem_singleton_iff.mp hK ▸ h
  · rintro K hK
    rw [mem_singleton_iff.mp hK,union_empty]

section
variable {f g : Pair → ℂ} {G R : Set Pair} {T : Set (Set Pair)} (s : Stage f g G R T)
include s

lemma Stage.shadow {K : Set Pair} (hK : K ∈ T) : Loop (f '' K) :=
  (s.loops K hK).image s.duo.left (s.left.inj.mono (s.within K hK))

lemma Stage.frame : Loop (f '' G) :=
  s.base.image s.duo.left (s.left.inj.mono subset_union_left)

/-- Different tiles do not overlap. -/
lemma Stage.same {K L : Set Pair} (hK : K ∈ T) (hL : L ∈ T) {z : ℂ}
    (a : z ∈ inside (f '' K)) (b : z ∈ inside (f '' L)) : K = L := by
  have go {K L : Set Pair} (hK : K ∈ T) (hL : L ∈ T) (a : z ∈ inside (f '' K))
      (b : z ∈ inside (f '' L)) : inside (f '' K) ⊆ inside (f '' L) :=
    stay_inside (s.shadow hL) (inside_connected (s.shadow hK)).isPreconnected
      (fun w hw k => s.left.free K hK w hw (image_mono (s.within L hL) k)) a b
  have e := inside_injective (s.shadow hK) (s.shadow hL) (Subset.antisymm (go hK hL a b)
    (go hL hK b a))
  exact (s.left.inj.image_eq_image_iff (s.within K hK) (s.within L hL)).mp e

lemma Stage.sub {K : Set Pair} (hK : K ∈ T) : sheet (f '' K) ⊆ sheet (f '' G) := by
  rw [← s.left.cover]
  exact subset_biUnion_of_mem (u := fun K => sheet (f '' K)) hK

lemma Stage.sub_inside {K : Set Pair} (hK : K ∈ T) : inside (f '' K) ⊆ inside (f '' G) :=
  fun z hz => (s.sub hK (Or.inl hz)).resolve_right
    fun k => s.left.free K hK z hz (image_mono subset_union_left k)

/-- A point of a tile off the outer loop is in the inside of the region. -/
lemma Stage.inner {K : Set Pair} (hK : K ∈ T) {p : Pair} (hp : p ∈ K) (n : p ∉ G) :
    f p ∈ inside (f '' G) := by
  refine (s.sub hK (Or.inr ⟨p,hp,rfl⟩)).resolve_right ?_
  rintro ⟨q,hq,e⟩
  exact n (s.left.inj (Or.inl hq) (s.within K hK hp) e ▸ hq)

/-- A connected set off the net which touches the region lies in one tile. -/
lemma Stage.home {V : Set ℂ} (cV : IsConnected V) (d : ∀ z ∈ V, z ∉ f '' (G ∪ R))
    (sub : V ⊆ inside (f '' G)) : ∃ K ∈ T, V ⊆ inside (f '' K) := by
  obtain ⟨z,hz⟩ := cV.nonempty
  have m : z ∈ ⋃ K ∈ T, sheet (f '' K) := s.left.cover ▸ Or.inl (sub hz)
  simp only [mem_iUnion] at m
  obtain ⟨K,hK,m⟩ := m
  exact ⟨K,hK,stay_inside (s.shadow hK) cV.isPreconnected
    (fun w hw k => d w hw (image_mono (s.within K hK) k)) hz
    (m.resolve_right fun k => d z hz (image_mono (s.within K hK) k))⟩

/-- Corners and other points off the outer loop can be seen from inside every tile
which has them. -/
lemma Stage.visible {K : Set Pair} (hK : K ∈ T) {p : Pair} (hp : p ∈ K)
    (h : p ∉ G ∨ ∃ r > 0, ∀ y ∈ ball (f p) r, y ∈ inside (f '' G) →
      ∀ t ∈ Ioc (0:ℝ) 1, AffineMap.lineMap (f p) y t ∉ f '' G) :
    Access (inside (f '' K)) (f p) := by
  have h : ∃ r > 0, ∀ y ∈ ball (f p) r, y ∈ inside (f '' G) →
      ∀ t ∈ Ioc (0:ℝ) 1, AffineMap.lineMap (f p) y t ∉ f '' G := by
    rcases h with h | h
    · obtain ⟨r,r0,hr⟩ := conical_off s.frame.closed (inside_off (s.inner hK hp h))
      exact ⟨r,r0,fun y hy k => hr y hy k.1⟩
    · exact h
  obtain ⟨r,r0,hr⟩ := h
  obtain ⟨r',r0',hr'⟩ := s.left.cone (f p)
  refine access_spokes (s.shadow hK) ⟨p,hp,rfl⟩ (lt_min r0 r0') fun y hy k t ht m => ?_
  have m := image_mono (s.within K hK) m
  rw [image_union] at m
  rcases m with m | m
  · exact hr y (ball_subset_ball (min_le_left _ _) hy) (s.sub_inside hK k) t ht m
  · refine hr' y (ball_subset_ball (min_le_right _ _) hy) (fun l => ?_) t ht m
    exact s.left.free K hK y k (image_mono subset_union_right l)

end

/-- `P` runs across the tile `A ∪ B` from `p` to `q`. -/
structure Across (f : Pair → ℂ) (A B P : Set Pair) (p q : Pair) : Prop where
  first : Arc A p q
  second : Arc B p q
  path : Arc P p q
  meet : A ∩ B ⊆ {p,q}
  inj : InjOn f P
  through : f '' P ⊆ inside (f '' (A ∪ B)) ∪ {f p,f q}

lemma Across.symm {f : Pair → ℂ} {A B P : Set Pair} {p q : Pair} (h : Across f A B P p q) :
    Across f B A P p q :=
  ⟨h.second,h.first,h.path,inter_comm A B ▸ h.meet,h.inj,union_comm A B ▸ h.through⟩

/-- The two parts of a tile. -/
lemma Across.parts {f : Pair → ℂ} (hf : Continuous f) {A B P : Set Pair} {p q : Pair}
    (h : Across f A B P p q) (i : InjOn f (A ∪ B)) :
    Disjoint (inside (f '' (A ∪ P))) (inside (f '' (B ∪ P))) ∧
      inside (f '' (A ∪ P)) ∪ inside (f '' (B ∪ P)) = inside (f '' (A ∪ B)) \ f '' P := by
  have t := theta (h.first.image hf (i.mono subset_union_left))
    (h.second.image hf (i.mono subset_union_right)) (h.path.image hf h.inj) (by
      rw [← i.image_inter subset_union_left subset_union_right]
      rintro _ ⟨z,hz,rfl⟩
      exact (h.meet hz).imp (congrArg f) (congrArg f)) (by rw [← image_union]; exact h.through)
  simp only [← image_union] at t
  exact t.2.2

lemma Across.ends {f : Pair → ℂ} {A B P : Set Pair} {p q : Pair} (h : Across f A B P p q)
    {E : Set Pair} (hE : InjOn f E) (sub : A ∪ B ⊆ E)
    (free : ∀ z ∈ inside (f '' (A ∪ B)), z ∉ f '' E) {x y : Pair} (hx : x ∈ E) (hy : y ∈ P)
    (e : f x = f y) : x = y ∧ (x = p ∨ x = q) := by
  rcases h.through ⟨y,hy,rfl⟩ with k | k | k
  · exact absurd ⟨x,hx,e⟩ (free _ k)
  · have a : y = p := h.inj hy h.path.left k
    have b : x = p := hE hx (sub (Or.inl h.first.left)) (e.trans k)
    exact ⟨b.trans a.symm,Or.inl b⟩
  · have a : y = q := h.inj hy h.path.right k
    have b : x = q := hE hx (sub (Or.inl h.first.right)) (e.trans k)
    exact ⟨b.trans a.symm,Or.inr b⟩

/-- The tiling after one cut. -/
def cutTiles (T : Set (Set Pair)) (A B P : Set Pair) : Set (Set Pair) :=
  (T \ {A ∪ B}) ∪ {A ∪ P,B ∪ P}

private lemma Side.cut {f g : Pair → ℂ} {G R : Set Pair} {T : Set (Set Pair)}
    (s : Stage f g G R T) {A B P : Set Pair} {p q : Pair} (hK : A ∪ B ∈ T)
    (h : Across f A B P p q) (cone : ∀ p, Conical (f '' P) p) :
    Side f G (R ∪ P) (cutTiles T A B P) := by
  have sub := s.within _ hK
  have free := s.left.free _ hK
  have ends {x y : Pair} (hx : x ∈ G ∪ R) (hy : y ∈ P) (e : f x = f y) :=
    h.ends s.left.inj sub free hx hy e
  obtain ⟨-,parts⟩ := h.parts s.duo.left (s.left.inj.mono sub)
  have whole : f '' (A ∪ B) = f '' A ∪ f '' B := image_union f A B
  refine ⟨?_,?_,?_,fun p => by rw [image_union]; exact (s.left.cone p).union (cone p)⟩
  · rw [← union_assoc]
    rintro x (hx | hx) y (hy | hy) e
    · exact s.left.inj hx hy e
    · exact (ends hx hy e).1
    · exact (ends hy hx e.symm).1.symm
    · exact h.inj hx hy e
  · rw [← union_assoc]
    rintro L (⟨hL,ne⟩ | hL) z hz k
    · rw [image_union] at k
      rcases k with k | ⟨y,hy,rfl⟩
      · exact s.left.free L hL z hz k
      rcases h.through ⟨y,hy,rfl⟩ with l | l | l
      · exact ne (s.same hL hK hz l)
      · exact s.left.free L hL _ hz ⟨p,sub (Or.inl h.first.left),l.symm⟩
      · exact s.left.free L hL _ hz ⟨q,sub (Or.inl h.first.right),l.symm⟩
    · have m : z ∈ inside (f '' (A ∪ P)) ∪ inside (f '' (B ∪ P)) := by
        rcases hL with rfl | rfl
        · exact Or.inl hz
        · exact Or.inr hz
      rw [parts] at m
      rw [image_union] at k
      exact k.elim (free z m.1) m.2
  · rw [← s.left.cover]
    have two : sheet (f '' (A ∪ P)) ∪ sheet (f '' (B ∪ P)) = sheet (f '' (A ∪ B)) := by
      have e : sheet (f '' (A ∪ P)) ∪ sheet (f '' (B ∪ P)) =
          (inside (f '' (A ∪ P)) ∪ inside (f '' (B ∪ P))) ∪ (f '' (A ∪ B) ∪ f '' P) := by
        simp only [sheet,image_union]
        ext z; simp only [mem_union]; tauto
      rw [e,parts]
      ext z
      constructor
      · rintro (k | k | k)
        · exact Or.inl k.1
        · exact Or.inr k
        · rcases h.through k with l | rfl | rfl
          · exact Or.inl l
          · exact Or.inr ⟨p,Or.inl h.first.left,rfl⟩
          · exact Or.inr ⟨q,Or.inl h.first.right,rfl⟩
      · rintro (k | k)
        · by_cases l : z ∈ f '' P
          · exact Or.inr (Or.inr l)
          · exact Or.inl ⟨k,l⟩
        · exact Or.inr (Or.inl k)
    unfold cutTiles
    rw [biUnion_union,biUnion_pair,two]
    ext z
    simp only [mem_union,mem_iUnion,mem_sdiff,mem_singleton_iff]
    constructor
    · rintro (⟨L,⟨hL,-⟩,k⟩ | k)
      · exact ⟨L,hL,k⟩
      · exact ⟨_,hK,k⟩
    · rintro ⟨L,hL,k⟩
      by_cases e : L = A ∪ B
      · exact Or.inr (e ▸ k)
      · exact Or.inl ⟨L,⟨hL,e⟩,k⟩

/-- A cut across a tile, straight in the first shadow, is made in both. -/
theorem Stage.cut {f g : Pair → ℂ} {G R : Set Pair} {T : Set (Set Pair)}
    (s : Stage f g G R T) {K : Set Pair} (hK : K ∈ T) {p q : Pair} (hp : p ∈ K) (hq : q ∈ K)
    (ne : p ≠ q) (across : segment ℝ (f p) (f q) ⊆ inside (f '' K) ∪ {f p,f q})
    (ap : Access (inside (g '' K)) (g p)) (aq : Access (inside (g '' K)) (g q)) :
    ∃ A B P, A ∪ B = K ∧ Across f A B P p q ∧ Across g A B P p q ∧
      f '' P = segment ℝ (f p) (f q) ∧ Stage f g G (R ∪ P) (cutTiles T A B P) ∧
      Finer f g T (cutTiles T A B P) := by
  obtain ⟨A,B,a,b,m,rfl⟩ := (s.loops K hK).split hp hq ne
  have sub := s.within _ hK
  have nf : f p ≠ f q := fun e => ne (s.left.inj (sub hp) (sub hq) e)
  have ng : g p ≠ g q := fun e => ne (s.right.inj (sub hp) (sub hq) e)
  have lg := s.symm.shadow hK
  obtain ⟨S,poly,arc,hS⟩ := crosscut (inside_open lg) (inside_connected lg).isPreconnected ng
    (fun k => k.1 ⟨p,hp,rfl⟩) (fun k => k.1 ⟨q,hq,rfl⟩) ap aq
  obtain ⟨P,e,pf,pg,i,j⟩ := s.duo.lift (segment_arc nf) arc
  have hf : Across f A B P p q := ⟨a,b,e,m,i,pf ▸ across⟩
  have hg : Across g A B P p q := ⟨a,b,e,m,j,pg ▸ hS⟩
  have tf := Side.cut s hK hf (fun z => pf ▸ conical_segment _ _ z)
  have tg := Side.cut s.symm hK hg (fun z => pg ▸ poly.conical z)
  have small {D : Set Pair} (hD : D ⊆ A ∪ B) : D ∩ P ⊆ {p,q} := by
    rintro z ⟨d,t⟩
    exact (hf.ends s.left.inj sub (s.left.free _ hK) (sub (hD d)) t rfl).2
  refine ⟨A,B,P,rfl,hf,hg,pf,⟨s.duo,s.base,s.compact.union e.compact,?_,?_,?_,?_,tf,tg⟩,?_⟩
  · refine (s.few.union (toFinite {p,q})).subset ?_
    rintro z ⟨k | k,hz⟩
    · exact Or.inl ⟨k,hz⟩
    · exact Or.inr (hf.ends s.left.inj sub (s.left.free _ hK) (Or.inl hz) k rfl).2
  · exact (s.finite.subset sdiff_subset).union (toFinite _)
  · rintro L (hL | rfl | rfl)
    · exact s.loops L hL.1
    · exact loop_of_arcs a e (small subset_union_left)
    · exact loop_of_arcs b e (small subset_union_right)
  · rintro L (hL | rfl | rfl)
    · exact (s.within L hL.1).trans (union_subset_union_right _ subset_union_left)
    · exact union_subset_union (subset_union_left.trans sub) Subset.rfl |>.trans
        (union_assoc G R P).le
    · exact union_subset_union (subset_union_right.trans sub) Subset.rfl |>.trans
        (union_assoc G R P).le
  · have uf := (hf.parts s.duo.left (s.left.inj.mono sub)).2
    have ug := (hg.parts s.duo.right (s.right.inj.mono sub)).2
    rintro L (hL | rfl | rfl)
    · exact ⟨L,hL.1,Subset.rfl,Subset.rfl⟩
    · exact ⟨_,hK,fun z hz => (uf.le (Or.inl hz)).1,fun z hz => (ug.le (Or.inl hz)).1⟩
    · exact ⟨_,hK,fun z hz => (uf.le (Or.inr hz)).1,fun z hz => (ug.le (Or.inr hz)).1⟩

end
end Kinsey.TopologyOfSurfaces.Chapter10.Tiling
