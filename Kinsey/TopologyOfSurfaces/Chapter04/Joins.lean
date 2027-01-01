import Kinsey.TopologyOfSurfaces.Chapter04.Slits
import Kinsey.TopologyOfSurfaces.Chapter04.Collars

namespace Kinsey.TopologyOfSurfaces.Chapter04.Words
open Chapter03 Set Topology Function Metric
noncomputable section

private abbrev D := Chapter01.Disc
private abbrev I := unitInterval

variable {X Y G : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace G]

instance lone (w : Word) : Subsingleton (Fin [w].length) := inferInstanceAs (Subsingleton (Fin 1))

lemma marks_norm {w : Word} {z : D} {c : ℕ} {t : I} (h : Marks w z c t) : ‖z.val‖ = 1 := by
  obtain ⟨i,b,_,rfl⟩ := h
  exact Circle.norm_coe _

lemma Free.unmarked {c : ℕ} {w : Word} (h : Free c w) {z : D} {t : I} : ¬ Marks w z c t := by
  rintro ⟨i,b,hi,_⟩
  exact h.at hi rfl

/-- Nothing is glued to an interior point of a polygon. -/
lemma tile_rigid {W : List Word} {j k : Fin W.length} {x y : D} (hx : ‖x.val‖ < 1)
    (h : tile W j x = tile W k y) : j = k ∧ x = y := by
  classical
  let f : Pasted W → Option (Fin W.length × D) :=
    Quot.lift (fun p => if ‖p.2.val‖ < 1 then some p else none) (by
      rintro p q ⟨c,t,hp,hq⟩
      change (if _ then _ else _) = if _ then _ else _
      rw [if_neg (marks_norm hp).not_lt,if_neg (marks_norm hq).not_lt])
  have e : (if ‖x.val‖ < 1 then some (j,x) else none) =
    (if ‖y.val‖ < 1 then some (k,y) else none) := congrArg f h
  rw [if_pos hx] at e
  split_ifs at e
  exact Prod.ext_iff.mp (Option.some_injective _ e)

lemma tile_open {W : List Word} (j : Fin W.length) {V : Set D} (hV : IsOpen V)
    (sub : V ⊆ {z | ‖z.val‖ < 1}) : IsOpen (tile W j '' V) := by
  rw [← isQuotientMap_quot_mk.isOpen_preimage]
  have : Quot.mk (pairing W) ⁻¹' (tile W j '' V) = {j} ×ˢ V := by
    ext ⟨k,y⟩
    constructor
    · rintro ⟨x,hx,e⟩
      obtain ⟨rfl,rfl⟩ := tile_rigid (sub hx) e
      exact ⟨rfl,hx⟩
    · rintro ⟨rfl,hy⟩
      exact ⟨y,hy,rfl⟩
  rw [this]
  exact (isOpen_discrete {j}).prod hV

def collar {w : Word} (e : Pasted [w] ≃ₜ X) : Collar X where
  map := ⟨fun z => e (top w [] z),e.continuous.comp (top w []).continuous⟩
  rigid hx h := (tile_rigid hx (e.injective h)).2
  opens V hV sub := by
    change IsOpen ((e ∘ top w []) '' V)
    rw [image_comp]
    exact e.isOpenMap _ (tile_open _ hV sub)

/-- The point of the inner circle met at time `t`. -/
def inner (t : I) : D := halfDisc (Chapter01.rim (Wrap (-t.val)))

/-- Cutting the patch out of a polygon lengthens its word by a slit and an inner circle. -/
structure Peel (w : Word) (c k : ℕ) (b : Bool) (α : C(D,D)) : Prop where
  low : ∀ u, 1/2 ≤ ‖(α u).val‖
  onto : ∀ z : D, 1/2 ≤ ‖z.val‖ → ∃ u, α u = z
  slit : ∀ u v, α u = α v → u = v ∨ ∃ t,
    Marks (w ++ [Mark.mk c true,Mark.mk k b,Mark.mk c false]) u c t ∧
    Marks (w ++ [Mark.mk c true,Mark.mk k b,Mark.mk c false]) v c t
  old : ∀ z l t, Marks (w ++ [Mark.mk c true,Mark.mk k b,Mark.mk c false]) z l t → l ≠ c → l ≠ k →
    Marks w (α z) l t
  new : ∀ z l t, Marks w z l t → ∃ u, α u = z ∧
    Marks (w ++ [Mark.mk c true,Mark.mk k b,Mark.mk c false]) u l t
  seam : ∀ x y t, Marks (w ++ [Mark.mk c true,Mark.mk k b,Mark.mk c false]) x c t →
    Marks (w ++ [Mark.mk c true,Mark.mk k b,Mark.mk c false]) y c t → α x = α y
  rim : ∀ z t, Marks (w ++ [Mark.mk c true,Mark.mk k b,Mark.mk c false]) z k t →
    α z = inner (toward b t)
  rim_onto : ∀ t, ∃ u, Marks (w ++ [Mark.mk c true,Mark.mk k b,Mark.mk c false]) u k t ∧
    α u = inner (toward b t)

lemma peel {w : Word} (hw : w ≠ []) {c k : ℕ} (b : Bool) (cw : Free c w) (kw : Free k w)
    (ck : c ≠ k) : ∃ α, Peel w c k b α := by
  have hm : 0 < w.length := List.length_pos_iff.mpr hw
  obtain ⟨α,low,onto,slit,pair,outer,inn⟩ := annular hm
  let W := w ++ [Mark.mk c true,Mark.mk k b,Mark.mk c false]
  have len : W.length = w.length+3 := by simp [W]
  have look {i : ℕ} {l : ℕ} {a : Bool} (h : W[i]? = some ⟨l,a⟩) :
      (i < w.length ∧ w[i]? = some ⟨l,a⟩) ∨ (i = w.length ∧ l = c ∧ a = true) ∨
      (i = w.length+1 ∧ l = k ∧ a = b) ∨ (i = w.length+2 ∧ l = c ∧ a = false) := by
    rcases get_append.mp h with m | ⟨j,rfl,m⟩
    · exact .inl ⟨(List.getElem?_eq_some_iff.mp m).1,m⟩
    · rcases j with _ | _ | _ | j
      · obtain ⟨p,q⟩ := Mark.mk.inj (Option.some.inj m)
        exact .inr (.inl ⟨rfl,p.symm,q.symm⟩)
      · obtain ⟨p,q⟩ := Mark.mk.inj (Option.some.inj m)
        exact .inr (.inr (.inl ⟨rfl,p.symm,q.symm⟩))
      · obtain ⟨p,q⟩ := Mark.mk.inj (Option.some.inj m)
        exact .inr (.inr (.inr ⟨rfl,p.symm,q.symm⟩))
      · exact (Option.some_ne_none _ (Eq.symm m)).elim
  have at0 : W[w.length]? = some ⟨c,true⟩ := by simp [W]
  have at1 : W[w.length+1]? = some ⟨k,b⟩ := by simp [W]
  have at2 : W[w.length+2]? = some ⟨c,false⟩ := by simp [W]
  have m0 (t : I) : Marks W (side (w.length+3) w.length t) c t := ⟨_,_,at0,by rw [len]; rfl⟩
  have m2 (t : I) : Marks W (side (w.length+3) (w.length+2) (unitInterval.symm t)) c t :=
    ⟨_,_,at2,by rw [len]; rfl⟩
  have toC {x t} (h : Marks W x c t) : α x = α (side (w.length+3) w.length t) := by
    obtain ⟨i,a,hi,rfl⟩ := h
    rw [len]
    rcases look hi with ⟨_,h⟩ | ⟨rfl,_,rfl⟩ | ⟨_,h,_⟩ | ⟨rfl,_,rfl⟩
    · exact (cw.at h rfl).elim
    · rfl
    · exact (ck h).elim
    · exact (pair t).symm
  refine ⟨α,low,onto,?_,?_,?_,fun x y t hx hy => (toC hx).trans (toC hy).symm,?_,?_⟩
  · intro u v h
    rcases slit u v h with h | ⟨t,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩
    · exact .inl h
    · exact .inr ⟨t,m0 t,m2 t⟩
    · exact .inr ⟨t,m2 t,m0 t⟩
  · rintro z l t ⟨i,a,hi,rfl⟩ nc nk
    rcases look hi with ⟨h,h'⟩ | ⟨_,h,_⟩ | ⟨_,h,_⟩ | ⟨_,h,_⟩
    · exact ⟨i,a,h',by change α (side W.length _ _) = _; rw [len,outer i h]⟩
    · exact (nc h).elim
    · exact (nk h).elim
    · exact (nc h).elim
  · rintro z l t ⟨i,a,hi,rfl⟩
    have h := (List.getElem?_eq_some_iff.mp hi).1
    exact ⟨side W.length i (toward a t),by rw [len,outer i h],i,a,get_append.mpr (.inl hi),rfl⟩
  · rintro z t ⟨i,a,hi,rfl⟩
    rcases look hi with ⟨_,h⟩ | ⟨_,h,_⟩ | ⟨rfl,_,rfl⟩ | ⟨_,h,_⟩
    · exact (kw.at h rfl).elim
    · exact (ck h.symm).elim
    · change α (side W.length _ _) = _
      rw [len]; exact inn _
    · exact (ck h.symm).elim
  · intro t
    exact ⟨side W.length (w.length+1) (toward b t),⟨_,_,at1,rfl⟩,by rw [len]; exact inn _⟩

namespace Peel
variable {w : Word} {c k : ℕ} {b : Bool} {α : C(D,D)}

lemma down (h : Peel w c k b α) (cw : Free c w) (kw : Free k w) {x y : D} {l : ℕ} {t : I}
    (hx : Marks (w ++ [Mark.mk c true,Mark.mk k b,Mark.mk c false]) x l t)
    (hy : Marks (w ++ [Mark.mk c true,Mark.mk k b,Mark.mk c false]) y l t) :
    top w [] (α x) = top w [] (α y) := by
  by_cases lc : l = c
  · subst lc
    rw [h.seam x y t hx hy]
  by_cases lk : l = k
  · subst lk
    rw [h.rim x t hx,h.rim y t hy]
  exact Quot.sound ⟨l,t,h.old _ _ _ hx lc lk,h.old _ _ _ hy lc lk⟩

lemma up (h : Peel w c k b α) {Z : Type*} {T : D → Z}
    (hT : ∀ x y l t, Marks (w ++ [Mark.mk c true,Mark.mk k b,Mark.mk c false]) x l t →
      Marks (w ++ [Mark.mk c true,Mark.mk k b,Mark.mk c false]) y l t → T x = T y)
    {u v : D} (e : top w [] (α u) = top w [] (α v)) : T u = T v := by
  classical
  have same {u v} (e : α u = α v) : T u = T v := by
    rcases h.slit u v e with rfl | ⟨t,a,b⟩
    · rfl
    · exact hT _ _ _ _ a b
  let f (z : D) : Option Z := if h : ∃ u, α u = z then some (T h.choose) else none
  have fα (u) : f (α u) = some (T u) := by
    have ex : ∃ v, α v = α u := ⟨u,rfl⟩
    change dite _ _ _ = _
    rw [dif_pos ex]
    exact congrArg some (same ex.choose_spec)
  let L : Pasted [w] → Option Z := Quot.lift (fun p => f p.2) (by
    rintro ⟨i,x⟩ ⟨j,y⟩ ⟨l,t,hx,hy⟩
    obtain rfl : i = 0 := Subsingleton.elim _ _
    obtain rfl : j = 0 := Subsingleton.elim _ _
    obtain ⟨x,rfl,mx⟩ := h.new _ _ _ hx
    obtain ⟨y,rfl,my⟩ := h.new _ _ _ hy
    change f (α x) = f (α y)
    rw [fα,fα,hT _ _ _ _ mx my])
  have : f (α u) = f (α v) := congrArg L e
  rw [fα,fα] at this
  exact Option.some_injective _ this

end Peel

lemma wrap_neg (t : ℝ) : Wrap (-t) = (Wrap t)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← wrap_add,neg_add_cancel]
  exact p057_l18.1

lemma inner_back (t : I) :
    inner (unitInterval.symm t) = halfDisc (Chapter01.rim (Wrap (-t.val))⁻¹) := by
  refine congrArg (fun z => halfDisc (Chapter01.rim z)) ?_
  rw [wrap_neg,wrap_neg,inv_inv,inv_eq_iff_mul_eq_one,← wrap_add,unitInterval.coe_symm_eq,
    sub_add_cancel]
  exact p057_l18.2.2.2.1

lemma inner_onto (z : Circle) : ∃ t : I, Wrap (-t.val) = z := by
  obtain ⟨t,ht⟩ := loop_surj z⁻¹
  refine ⟨t,?_⟩
  rw [wrap_neg]
  exact inv_eq_iff_eq_inv.mpr ht

/-- Gluing along the half-radius circles of two polygons is pasting the lengthened words. -/
theorem annex [T2Space X] [T2Space Y] [CompactSpace X] [CompactSpace Y] {w v : Word} {c d k : ℕ}
    (hw : w ≠ []) (hv : v ≠ []) (cw : Free c w) (cv : Free c v) (dw : Free d w) (dv : Free d v)
    (kw : Free k w) (kv : Free k v) (cd : c ≠ d) (ck : c ≠ k) (dk : d ≠ k)
    (wv : ∀ m ∈ w, Free m.label v) (e : Pasted [w] ≃ₜ X) (f : Pasted [v] ≃ₜ Y)
    {i : (collar e).patch.rest → G} {j : (collar f).patch.rest → G}
    (h : Meets (collar e) (collar f) i j) :
    Nonempty (Pasted [w ++ [Mark.mk c true,Mark.mk k true,Mark.mk c false],
      v ++ [Mark.mk d true,Mark.mk k false,Mark.mk d false]] ≃ₜ G) := by
  obtain ⟨α,hα⟩ := peel hw true cw kw ck
  obtain ⟨β,hβ⟩ := peel hv false dv kv dk
  set U := w ++ [Mark.mk c true,Mark.mk k true,Mark.mk c false] with hU
  set V := v ++ [Mark.mk d true,Mark.mk k false,Mark.mk d false] with hV
  let g0 (u : D) : (collar e).patch.rest := ⟨e (top w [] (α u)),(collar e).outside (hα.low u)⟩
  let g1 (u : D) : (collar f).patch.rest := ⟨f (top v [] (β u)),(collar f).outside (hβ.low u)⟩
  have c0 : Continuous g0 :=
    (e.continuous.comp ((top w []).continuous.comp α.continuous)).subtype_mk _
  have c1 : Continuous g1 :=
    (f.continuous.comp ((top v []).continuous.comp β.continuous)).subtype_mk _
  have cross {x y : D} {l : ℕ} {t : I} (hx : Marks U x l t) (hy : Marks V y l t) :
      i (g0 x) = j (g1 y) := by
    by_cases lk : l = k
    · subst lk
      refine (h.meet _ _).mpr ⟨Wrap (-t.val),Subtype.ext ?_,Subtype.ext ?_⟩
      · exact congrArg (fun z => e (top w [] z)) (hα.rim x t hx)
      · exact congrArg (fun z => f (top v [] z)) ((hβ.rim y t hy).trans (inner_back t))
    · exfalso
      by_cases lc : l = c
      · subst lc
        exact cv.unmarked (hβ.old _ _ _ hy cd lk)
      · obtain ⟨n,a,hn,_⟩ := hα.old _ _ _ hx lc lk
        have lv := wv _ (List.mem_of_getElem? hn)
        by_cases ld : l = d
        · subst ld
          exact dw.at hn rfl
        · exact lv.unmarked (hβ.old _ _ _ hy ld lk)
  let F0 : Fin [U,V].length × D → G := fun p =>
    Fin.cases (motive := fun _ => G) (i (g0 p.2)) (fun _ => j (g1 p.2)) p.1
  let F : Pasted [U,V] → G := Quot.lift F0 (by
    rintro ⟨a,x⟩ ⟨b,y⟩ ⟨l,t,hx,hy⟩
    revert hx hy
    refine Fin.cases ?_ (fun a => ?_) a <;> refine Fin.cases ?_ (fun b => ?_) b
    · exact fun hx hy => congrArg i (Subtype.ext (congrArg e (hα.down cw kw hx hy)))
    · obtain rfl : b = 0 := Subsingleton.elim _ _
      exact cross
    · obtain rfl : a = 0 := Subsingleton.elim _ _
      exact fun hx hy => (cross hy hx).symm
    · obtain rfl : a = 0 := Subsingleton.elim _ _
      obtain rfl : b = 0 := Subsingleton.elim _ _
      exact fun hx hy => congrArg j (Subtype.ext (congrArg f (hβ.down dv kv hx hy))))
  have cF : Continuous F := continuous_quot_lift _ (continuous_prod_of_discrete_left.mpr fun a => by
    refine Fin.cases ?_ (fun a => ?_) a
    · exact h.cont_left.comp c0
    · exact h.cont_right.comp c1)
  have t0 : ∀ x y l t, Marks U x l t → Marks U y l t → top U [V] x = top U [V] y :=
    fun x y l t hx hy => Quot.sound ⟨l,t,hx,hy⟩
  have t1 : ∀ x y l t, Marks V x l t → Marks V y l t →
      under U [V] 0 x = under U [V] 0 y := fun x y l t hx hy => Quot.sound ⟨l,t,hx,hy⟩
  have crossing {x y : D} (q : i (g0 x) = j (g1 y)) : top U [V] x = under U [V] 0 y := by
    obtain ⟨s,a,b⟩ := (h.meet _ _).mp q
    obtain ⟨t,rfl⟩ := inner_onto s
    obtain ⟨x',mx,ex⟩ := hα.rim_onto t
    obtain ⟨y',my,ey⟩ := hβ.rim_onto t
    have hx : top w [] (α x) = top w [] (α x') := by
      rw [ex]; exact e.injective (congrArg Subtype.val a)
    have hy : top v [] (β y) = top v [] (β y') := by
      rw [ey]; exact (f.injective (congrArg Subtype.val b)).trans
        (congrArg (top v []) (inner_back t).symm)
    have mid : top U [V] x' = under U [V] 0 y' := Quot.sound ⟨k,t,mx,my⟩
    exact (hα.up t0 hx).trans (mid.trans (hβ.up t1 hy).symm)
  have inj : Injective F := by
    intro p q
    obtain ⟨a,x,rfl⟩ := tile_cover _ p
    obtain ⟨b,y,rfl⟩ := tile_cover _ q
    refine Fin.cases ?_ (fun a => ?_) a <;> refine Fin.cases ?_ (fun b => ?_) b
    · exact fun r => hα.up t0 (e.injective (congrArg Subtype.val (h.left r)))
    · obtain rfl : b = 0 := Subsingleton.elim _ _
      exact crossing
    · obtain rfl : a = 0 := Subsingleton.elim _ _
      exact fun r => (crossing (Eq.symm r)).symm
    · obtain rfl : a = 0 := Subsingleton.elim _ _
      obtain rfl : b = 0 := Subsingleton.elim _ _
      exact fun r => hβ.up t1 (f.injective (congrArg Subtype.val (h.right r)))
  have surj : Surjective F := by
    intro g
    obtain ⟨x | y,rfl⟩ := h.quot.surjective g
    · obtain ⟨n,z,hz⟩ := tile_cover [w] (e.symm x.val)
      obtain rfl : n = 0 := Subsingleton.elim _ _
      have hx : (collar e).map z = x.val := (congrArg e hz).trans (e.apply_symm_apply _)
      obtain ⟨u,rfl⟩ := hα.onto z ((collar e).outer (by rw [hx]; exact x.property))
      exact ⟨top U [V] u,congrArg i (Subtype.ext hx)⟩
    · obtain ⟨n,z,hz⟩ := tile_cover [v] (f.symm y.val)
      obtain rfl : n = 0 := Subsingleton.elim _ _
      have hy : (collar f).map z = y.val := (congrArg f hz).trans (f.apply_symm_apply _)
      obtain ⟨u,rfl⟩ := hβ.onto z ((collar f).outer (by rw [hy]; exact y.property))
      exact ⟨under U [V] 0 u,congrArg j (Subtype.ext hy)⟩
  letI := h.hausdorff
  exact ⟨cF.homeoOfEquivCompactToT2 (f := Equiv.ofBijective F ⟨inj,surj⟩)⟩

end
end Kinsey.TopologyOfSurfaces.Chapter04.Words
