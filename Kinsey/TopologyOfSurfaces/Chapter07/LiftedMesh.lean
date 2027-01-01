import Kinsey.TopologyOfSurfaces.Chapter07.SphereCovers
import Kinsey.TopologyOfSurfaces.Chapter04.VertexDiscs

/-! A triangulation of the base of a covering space lifts to the total space. Two lifted triangles
that share a vertex agree along their whole common face, so no subdivision is needed. -/

namespace Kinsey.TopologyOfSurfaces.Chapter07
open Set Topology Function Chapter04 Chapter05 Chapter04.Words
noncomputable section

section Lines
variable {V : Type*} [DecidableEq V] {s : Finset V}

/-- The segment between two points of a simplex. -/
def segment (q r : Face s) (t : unitInterval) : Face s :=
  ⟨fun v => (1-t.val)*q.val v+t.val*r.val v,
    fun v => add_nonneg (mul_nonneg (sub_nonneg.mpr t.2.2) (q.2.1 v)) (mul_nonneg t.2.1 (r.2.1 v)),by
    rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,q.2.2,r.2.2]; ring⟩

omit [DecidableEq V] in
lemma segment_zero (q r : Face s) : segment q r 0 = q := Subtype.ext (funext fun v => by simp [segment])

omit [DecidableEq V] in
lemma segment_one (q r : Face s) : segment q r 1 = r := Subtype.ext (funext fun v => by simp [segment])

omit [DecidableEq V] in
lemma segment_cont (q : Face s) : Continuous fun z : unitInterval × Face s => segment q z.2 z.1 := by
  refine Continuous.subtype_mk (continuous_pi fun v => ?_) _
  have : Continuous fun z : unitInterval × Face s => z.2.val v :=
    (continuous_apply v).comp (continuous_subtype_val.comp continuous_snd)
  fun_prop

lemma segment_weight (q r : Face s) (t : unitInterval) (v : V) :
    weight (segment q r t) v = (1-t.val)*weight q v+t.val*weight r v := by
  by_cases h : v ∈ s <;> simp [weight,h,segment]

/-- A corner of a simplex, or any corner when the name does not belong to it. -/
def peak (hs : s.Nonempty) (v : V) : Face s :=
  if h : v ∈ s then (Face.corner ⟨v,h⟩).choose else (Face.corner ⟨_,hs.choose_spec⟩).choose

lemma peak_weight (hs : s.Nonempty) {v : V} (h : v ∈ s) (w : V) :
    weight (peak hs v) w = if w = v then 1 else 0 := by
  rw [peak,dif_pos h]
  exact (Face.corner ⟨v,h⟩).choose_spec w

omit [DecidableEq V] in
/-- Simplices lift, starting anywhere over one of their points. -/
lemma face_lift {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {p : X → Y}
    (cov : IsCoveringMap p) (f : C(Face s,Y)) (q : Face s) (x : X) (h : p x = f q) :
    ∃ F : C(Face s,X), F q = x ∧ ∀ r, p (F r) = f r := by
  let H : C(unitInterval × Face s,Y) := f.comp ⟨_,segment_cont q⟩
  have H0 (r : Face s) : H (0,r) = p (ContinuousMap.const (Face s) x r) := by
    change f (segment q r 0) = p x
    rw [segment_zero,h]
  let G := cov.liftHomotopy H (.const _ x) H0
  have hG (t : unitInterval) (r : Face s) : p (G (t,r)) = f (segment q r t) :=
    congrFun (cov.liftHomotopy_lifts H (.const _ x) H0) (t,r)
  have hG0 (r : Face s) : G (0,r) = x := cov.liftHomotopy_zero H (.const _ x) H0 r
  refine ⟨G.comp ⟨fun r => (1,r),by fun_prop⟩,?_,fun r => (hG 1 r).trans (by rw [segment_one])⟩
  have c : Continuous fun t : unitInterval => G (t,q) := by fun_prop
  have same (t : unitInterval) : segment q q t = q := Subtype.ext (funext fun v => by
    change (1-t.val)*q.val v+t.val*q.val v = q.val v; ring)
  exact (cov.const_of_comp c (fun t t' => by rw [hG,hG,same,same]) 1 0).trans (hG0 q)

end Lines

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {p : X → Y} {m n k : ℕ}

/-- The lifted triangles, numbered so that each triangle below has one through every point above. -/
structure Lifts (p : X → Y) (T : Triangulation (Fin m) (Fin n) Y) (M : ℕ) where
  base : Fin M → Fin m
  map : ∀ j, C(Face (T.labels (base j)),X)
  over : ∀ j q, p (map j q) = T.chart (base j) q
  hit : ∀ i q x, p x = T.chart i q → ∃ j, ∃ q' : Face (T.labels (base j)),
    base j = i ∧ weight q' = weight q ∧ map j q' = x
  one : ∀ j j' q q', base j = base j' → weight q = weight q' → map j q = map j' q' → j = j'

/-- A numbering of the points in each fiber. -/
structure Sheets (p : X → Y) (k : ℕ) where
  tag : X → Fin k
  apart : ∀ x x', p x = p x' → tag x = tag x' → x = x'
  full : ∀ y a, ∃ x, p x = y ∧ tag x = a

omit [TopologicalSpace X] [TopologicalSpace Y] in
lemma sheets_of (h : ∀ y, Nonempty (↥(p ⁻¹' {y}) ≃ Fin k)) : Nonempty (Sheets p k) := by
  let e := fun y => Classical.choice (h y)
  refine ⟨⟨fun x => e (p x) ⟨x,rfl⟩,fun x x' hx ht => ?_,fun y a => ?_⟩⟩
  · have move (y) (hy : p x' = y) : e (p x') ⟨x',rfl⟩ = e y ⟨x',hy⟩ := by subst hy; rfl
    rw [move (p x) hx.symm] at ht
    exact congrArg Subtype.val ((e (p x)).injective ht)
  · refine ⟨((e y).symm a).val,((e y).symm a).property,?_⟩
    have move (x) (hx : p x = y) : e (p x) ⟨x,rfl⟩ = e y ⟨x,hx⟩ := by subst hx; rfl
    rw [move _ ((e y).symm a).property]
    exact (e y).apply_symm_apply a

variable {T : Triangulation (Fin m) (Fin n) Y}

lemma label_nonempty (i : Fin m) : (T.labels i).Nonempty :=
  Finset.card_pos.mp (by rw [T.three]; omega)

lemma lifts_exist (cov : IsCoveringMap p) (S : Sheets p k) : Nonempty (Lifts p T (m*k)) := by
  let start (i : Fin m) : Face (T.labels i) := (Face.corner ⟨_,(label_nonempty (T := T) i).choose_spec⟩).choose
  choose x hx ht using S.full
  have ex (i : Fin m) (a : Fin k) := face_lift cov ⟨T.chart i,T.continuous i⟩ (start i)
    (x (T.chart i (start i)) a) (hx _ _)
  choose F hF hp using ex
  have rigid (i : Fin m) (a : Fin k) (G : C(Face (T.labels i),X)) (hG : ∀ r, p (G r) = T.chart i r)
      (q) (e : G q = F i a q) : G = F i a := by
    haveI : Nonempty ↥(T.labels i) := (label_nonempty i).to_subtype
    exact DFunLike.coe_injective (cov.eq_of_comp_eq G.continuous (F i a).continuous
      (funext fun r => (hG r).trans (hp i a r).symm) q e)
  have number (i : Fin m) (a : Fin k) : S.tag (F i a (start i)) = a := by rw [hF,ht]
  let u := (finProdFinEquiv : Fin m × Fin k ≃ Fin (m*k)).symm
  refine ⟨⟨fun j => (u j).1,fun j => F (u j).1 (u j).2,fun j q => hp _ _ q,?_,?_⟩⟩
  · intro i q z hz
    obtain ⟨G,hG,hGp⟩ := face_lift cov ⟨T.chart i,T.continuous i⟩ q z hz
    let a := S.tag (G (start i))
    have e : G = F i a := rigid i a G hGp (start i)
      (S.apart _ _ ((hGp _).trans (hp i a _).symm) (number i a).symm)
    have key : ∀ c : Fin m × Fin k, c = (i,a) → ∃ q' : Face (T.labels c.1),
        c.1 = i ∧ weight q' = weight q ∧ F c.1 c.2 q' = z := by
      rintro _ rfl
      exact ⟨q,rfl,rfl,by rw [← e,hG]⟩
    exact ⟨finProdFinEquiv (i,a),key _ (Equiv.symm_apply_apply _ _)⟩
  · intro j j' q q' hb hw he
    have key : ∀ c c' : Fin m × Fin k, ∀ (q : Face (T.labels c.1)) (q' : Face (T.labels c'.1)),
        c.1 = c'.1 → weight q = weight q' → F c.1 c.2 q = F c'.1 c'.2 q' → c = c' := by
      rintro ⟨i,a⟩ ⟨i',a'⟩ q q' (rfl : i = i') hw he
      obtain rfl := weight_ext hw
      have := rigid i a' (F i a) (hp i a) q he
      rw [← number i a,← number i a',this]
    exact u.injective (key _ _ q q' hb hw he)


namespace Lifts
variable {M : ℕ} (L : Lifts p T M) (S : Sheets p k)

/-- Two lifted triangles that meet agree along the whole face below their meeting point. -/
lemma agree (cov : IsCoveringMap p) {j j' : Fin M} {q : Face (T.labels (L.base j))}
    {q' : Face (T.labels (L.base j'))} (h : L.map j q = L.map j' q')
    {r : Face (T.labels (L.base j))} {r' : Face (T.labels (L.base j'))} (hr : weight r = weight r') :
    L.map j r = L.map j' r' := by
  have hq : weight q = weight q' := (T.fibers _ _ q q').mp (by rw [← L.over,← L.over,h])
  have c : Continuous fun t : unitInterval => L.map j (segment q r t) :=
    (L.map j).continuous.comp ((segment_cont q).comp (by fun_prop : Continuous fun t : unitInterval => (t,r)))
  have c' : Continuous fun t : unitInterval => L.map j' (segment q' r' t) :=
    (L.map j').continuous.comp ((segment_cont q').comp (by fun_prop : Continuous fun t : unitInterval => (t,r')))
  have e := congrFun (cov.eq_of_comp_eq c c' (funext fun t => ?_) 0 ?_) 1
  · simpa only [segment_one] using e
  · change p _ = p _
    rw [L.over,L.over]
    exact (T.fibers _ _ _ _).mpr (funext fun v => by rw [segment_weight,segment_weight,hq,hr])
  · simpa only [segment_zero] using h

/-- The corner of a lifted triangle above the vertex `v`. -/
def spot (j : Fin M) (v : Fin n) : X := L.map j (peak (label_nonempty (L.base j)) v)

/-- The name of that corner. -/
def mark (j : Fin M) (v : Fin n) : Fin (n*k) := finProdFinEquiv (v,S.tag (L.spot j v))

/-- The vertex below. -/
def below (w : Fin (n*k)) : Fin n := (finProdFinEquiv.symm w).1

@[simp] lemma below_mark (j : Fin M) (v : Fin n) : below (L.mark S j v) = v := by
  simp [below,mark]

lemma mark_injective (j : Fin M) : Injective (L.mark S j) := fun v v' h => by
  simpa using congrArg below h

lemma mark_lt (j : Fin M) {v v' : Fin n} (h : v < v') : L.mark S j v < L.mark S j v' := by
  have h' : v.val+1 ≤ v'.val := h
  have a := (S.tag (L.spot j v)).2
  have := Nat.mul_le_mul_left k h'
  change (S.tag (L.spot j v)).val+k*v.val < (S.tag (L.spot j v')).val+k*v'.val
  rw [Nat.mul_add] at this
  omega

def labels (j : Fin M) : Finset (Fin (n*k)) := (T.labels (L.base j)).image (L.mark S j)

lemma mem_labels {j : Fin M} {w : Fin (n*k)} :
    w ∈ L.labels S j ↔ below w ∈ T.labels (L.base j) ∧ L.mark S j (below w) = w := by
  constructor
  · intro h
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp h
    simpa using hv
  · exact fun ⟨a,b⟩ => b ▸ Finset.mem_image_of_mem _ a

lemma spot_over (j : Fin M) {v : Fin n} (i : Fin m) (hb : L.base j = i) (hv : v ∈ T.labels i) :
    p (L.spot j v) = T.chart i (peak (label_nonempty i) v) := by
  subst hb; exact L.over _ _

/-- Triangles with a common vertex above have common corners above every common vertex below. -/
lemma mates (cov : IsCoveringMap p) {j j' : Fin M} {w : Fin (n*k)} (h : w ∈ L.labels S j)
    (h' : w ∈ L.labels S j') {r : Face (T.labels (L.base j))} {r' : Face (T.labels (L.base j'))}
    (hr : weight r = weight r') : L.map j r = L.map j' r' := by
  obtain ⟨a,b⟩ := (L.mem_labels S).mp h
  obtain ⟨a',b'⟩ := (L.mem_labels S).mp h'
  have e := b.trans b'.symm
  have pw : weight (peak (label_nonempty (L.base j)) (below w)) =
      weight (peak (label_nonempty (L.base j')) (below w)) :=
    funext fun u => by rw [peak_weight _ a,peak_weight _ a']
  refine L.agree cov (S.apart (L.spot j (below w)) (L.spot j' (below w)) ?_ ?_) hr
  · change p (L.map _ _) = p (L.map _ _)
    rw [L.over,L.over]
    exact (T.fibers _ _ _ _).mpr pw
  · exact (Prod.ext_iff.mp (finProdFinEquiv.injective e)).2

lemma mates_mark (cov : IsCoveringMap p) {j j' : Fin M} {w : Fin (n*k)} (h : w ∈ L.labels S j)
    (h' : w ∈ L.labels S j') {v : Fin n} (hv : v ∈ T.labels (L.base j)) (hv' : v ∈ T.labels (L.base j')) :
    L.mark S j v = L.mark S j' v := by
  have : L.spot j v = L.spot j' v := L.mates S cov h h'
    (funext fun u => by rw [peak_weight _ hv,peak_weight _ hv'])
  rw [mark,mark,this]

lemma same_index (cov : IsCoveringMap p) {j j' : Fin M} {w : Fin (n*k)} (h : w ∈ L.labels S j)
    (h' : w ∈ L.labels S j') (hb : L.base j = L.base j') : j = j' := by
  have a := ((L.mem_labels S).mp h).1
  have a' := ((L.mem_labels S).mp h').1
  have pw : weight (peak (label_nonempty (L.base j)) (below w)) =
      weight (peak (label_nonempty (L.base j')) (below w)) :=
    funext fun u => by rw [peak_weight _ a,peak_weight _ a']
  exact L.one j j' _ _ hb pw (L.mates S cov h h' pw)

lemma labels_image (j : Fin M) : (L.labels S j).image below = T.labels (L.base j) := by
  rw [labels,Finset.image_image]
  exact (Finset.image_congr fun v _ => L.below_mark S j v).trans Finset.image_id

lemma labels_card (j : Fin M) : (L.labels S j).card = 3 := by
  rw [labels,Finset.card_image_of_injective _ (L.mark_injective S j),T.three]

lemma labels_injective (cov : IsCoveringMap p) : Injective (L.labels S) := by
  intro j j' h
  have hb : L.base j = L.base j' := T.unique (by rw [← L.labels_image S,h,L.labels_image S])
  obtain ⟨w,hw⟩ := Finset.card_pos.mp (by rw [L.labels_card S j]; omega : 0 < (L.labels S j).card)
  exact L.same_index S cov hw (h ▸ hw) hb

/-- Above every triangle at a vertex there is one at each vertex above it. -/
lemma through {j : Fin M} {w : Fin (n*k)} (h : w ∈ L.labels S j) {i : Fin m} (hi : below w ∈ T.labels i) :
    ∃ j', L.base j' = i ∧ w ∈ L.labels S j' := by
  obtain ⟨a,b⟩ := (L.mem_labels S).mp h
  obtain ⟨j',q',hb,hw,he⟩ := L.hit i (peak (label_nonempty i) (below w)) (L.spot j (below w)) (by
    change p (L.map _ _) = _
    rw [L.over]
    exact (T.fibers _ _ _ _).mpr (funext fun u => by rw [peak_weight _ a,peak_weight _ hi]))
  refine ⟨j',hb,(L.mem_labels S).mpr ⟨hb ▸ hi,?_⟩⟩
  have : q' = peak (label_nonempty (L.base j')) (below w) := weight_ext (by
    rw [hw]; exact funext fun u => by rw [peak_weight _ hi,peak_weight _ (hb ▸ hi)])
  have s : L.spot j' (below w) = L.spot j (below w) := by rw [← he,this]; rfl
  exact (congrArg (fun x => finProdFinEquiv (below w,S.tag x)) s).trans b

lemma inter_card (cov : IsCoveringMap p) {j j' : Fin M} {w : Fin (n*k)} (h : w ∈ L.labels S j)
    (h' : w ∈ L.labels S j') : (L.labels S j ∩ L.labels S j').card =
      (T.labels (L.base j) ∩ T.labels (L.base j')).card := by
  have : L.labels S j ∩ L.labels S j' = (T.labels (L.base j) ∩ T.labels (L.base j')).image (L.mark S j) := by
    ext u
    rw [Finset.mem_inter,Finset.mem_image]
    constructor
    · rintro ⟨a,b⟩
      exact ⟨below u,Finset.mem_inter.mpr ⟨((L.mem_labels S).mp a).1,((L.mem_labels S).mp b).1⟩,
        ((L.mem_labels S).mp a).2⟩
    · rintro ⟨v,hv,rfl⟩
      obtain ⟨a,b⟩ := Finset.mem_inter.mp hv
      refine ⟨Finset.mem_image_of_mem _ a,?_⟩
      rw [L.mates_mark S cov h h' a b]
      exact Finset.mem_image_of_mem _ b
  rw [this,Finset.card_image_of_injective _ (L.mark_injective S j)]

/-- The lifted triangles have the incidences of a closed surface. -/
theorem closed (cov : IsCoveringMap p) (h : TriangulatedSurface T) :
    ClosedSurfaceIncidence (L.labels S) := by
  refine ⟨L.labels_card S,L.labels_injective S cov,?_,?_⟩
  · rintro e he ⟨j,hj⟩
    have inj : Set.InjOn below (e : Set (Fin (n*k))) := fun u hu v hv huv => by
      rw [← ((L.mem_labels S).mp (hj hu)).2,← ((L.mem_labels S).mp (hj hv)).2,huv]
    obtain ⟨w,hw⟩ := Finset.card_pos.mp (by rw [he]; omega : 0 < e.card)
    have down {j' : Fin M} (hs : e ⊆ L.labels S j') : e.image below ⊆ T.labels (L.base j') := by
      rw [← L.labels_image S j']; exact Finset.image_subset_image hs
    have up {j' : Fin M} (hw' : w ∈ L.labels S j') (hs : e.image below ⊆ T.labels (L.base j')) :
        e ⊆ L.labels S j' := fun u hu => by
      have a := (L.mem_labels S).mp (hj hu)
      have b := hs (Finset.mem_image_of_mem below hu)
      exact (L.mem_labels S).mpr ⟨b,(L.mates_mark S cov hw' (hj hw) b a.1).trans a.2⟩
    obtain ⟨a,b,ab,hs⟩ := h.2.2.1 (e.image below) (by rw [Finset.card_image_of_injOn inj,he]) ⟨_,down hj⟩
    have ma : e.image below ⊆ T.labels a := (Set.ext_iff.mp hs a).mpr (.inl rfl)
    have mb : e.image below ⊆ T.labels b := (Set.ext_iff.mp hs b).mpr (.inr rfl)
    obtain ⟨ja,ha,wa⟩ := L.through S (hj hw) (ma (Finset.mem_image_of_mem below hw))
    obtain ⟨jb,hb,wb⟩ := L.through S (hj hw) (mb (Finset.mem_image_of_mem below hw))
    refine ⟨ja,jb,fun q => ab (by rw [← ha,← hb,q]),Set.ext fun j' => ⟨fun hj' => ?_,?_⟩⟩
    · have : e ⊆ L.labels S j' := hj'
      rcases (Set.ext_iff.mp hs (L.base j')).mp (down this) with q | q
      · exact .inl (L.same_index S cov (this hw) wa (q.trans ha.symm))
      · exact .inr (L.same_index S cov (this hw) wb (q.trans hb.symm))
    · rintro (rfl | rfl)
      · exact up wa (ha ▸ ma)
      · exact up wb (hb ▸ mb)
  · rintro w ⟨j,hj⟩
    have hj : w ∈ L.labels S j := hj
    obtain ⟨i,l,nd,mem,ch⟩ := h.2.2.2 (below w) ⟨_,((L.mem_labels S).mp hj).1⟩
    have ex (i : Fin m) : ∃ j', below w ∈ T.labels i → L.base j' = i ∧ w ∈ L.labels S j' := by
      by_cases c : below w ∈ T.labels i
      · obtain ⟨j',a⟩ := L.through S hj c
        exact ⟨j',fun _ => a⟩
      · exact ⟨j,fun a => absurd a c⟩
    choose σ hσ using ex
    have key : (i :: l).map σ = σ i :: l.map σ := rfl
    refine ⟨σ i,l.map σ,?_,fun j' => ?_,?_⟩
    · rw [← key]
      refine nd.map_on fun a ha b hb q => ?_
      rw [← (hσ a ((mem a).mp ha)).1,← (hσ b ((mem b).mp hb)).1,q]
    · rw [← key,List.mem_map]
      constructor
      · rintro ⟨a,ha,rfl⟩
        exact (hσ a ((mem a).mp ha)).2
      · intro hw
        have c := ((L.mem_labels S).mp hw).1
        exact ⟨L.base j',(mem _).mpr c,L.same_index S cov (hσ _ c).2 hw (hσ _ c).1⟩
    · have e2 : σ i :: (l.map σ ++ [σ i]) = (i :: (l ++ [i])).map σ := by simp
      rw [e2,List.isChain_map]
      refine ch.imp_of_mem_imp fun a b ha hb hab => ?_
      have ma := (mem a).mp (by simp only [List.mem_cons,List.mem_append,List.not_mem_nil] at ha ⊢; tauto)
      have mb := (mem b).mp (by simp only [List.mem_cons,List.mem_append,List.not_mem_nil] at hb ⊢; tauto)
      obtain ⟨xa,ya⟩ := hσ a ma
      obtain ⟨xb,yb⟩ := hσ b mb
      change (L.labels S (σ a) ∩ L.labels S (σ b)).card = 2
      rw [L.inter_card S cov ya yb,xa,xb]
      exact hab

/-- Barycentric coordinates below those of a lifted triangle. -/
def back (j : Fin M) (q : Face (L.labels S j)) : Face (T.labels (L.base j)) :=
  ⟨fun v => q.val ⟨L.mark S j v.val,Finset.mem_image_of_mem _ v.property⟩,fun v => q.2.1 _,by
    rw [← q.2.2]
    exact Fintype.sum_bijective (fun v : ↥(T.labels (L.base j)) =>
      (⟨L.mark S j v.val,Finset.mem_image_of_mem _ v.property⟩ : ↥(L.labels S j)))
      ⟨fun v v' h => Subtype.ext (L.mark_injective S j (congrArg Subtype.val h)),fun w => by
        obtain ⟨v,hv,h⟩ := Finset.mem_image.mp w.property
        exact ⟨⟨v,hv⟩,Subtype.ext h⟩⟩ _ _ fun _ => rfl⟩

lemma back_cont (j : Fin M) : Continuous (L.back S j) := by
  refine Continuous.subtype_mk (continuous_pi fun v => ?_) _
  exact (continuous_apply (⟨L.mark S j v.val,Finset.mem_image_of_mem _ v.property⟩ : ↥(L.labels S j))).comp
    continuous_subtype_val

lemma back_weight (j : Fin M) (q : Face (L.labels S j)) (v : Fin n) (hv : v ∈ T.labels (L.base j)) :
    weight (L.back S j q) v = weight q (L.mark S j v) := by
  have h : L.mark S j v ∈ L.labels S j := Finset.mem_image_of_mem _ hv
  rw [weight,dif_pos hv,weight,dif_pos h]; rfl

lemma back_onto (j : Fin M) (r : Face (T.labels (L.base j))) : ∃ q, L.back S j q = r := by
  have mem (w : ↥(L.labels S j)) := (L.mem_labels S).mp w.property
  let q : Face (L.labels S j) := ⟨fun w => r.val ⟨below w.val,(mem w).1⟩,fun w => r.2.1 _,by
    rw [← r.2.2]
    exact Fintype.sum_bijective (fun w : ↥(L.labels S j) =>
      (⟨below w.val,(mem w).1⟩ : ↥(T.labels (L.base j))))
      ⟨fun w w' h => Subtype.ext (by
        rw [← (mem w).2,← (mem w').2]; exact congrArg (fun v => L.mark S j v.val) h),fun v =>
        ⟨⟨L.mark S j v.val,Finset.mem_image_of_mem _ v.property⟩,Subtype.ext (L.below_mark S j _)⟩⟩ _ _ fun _ => rfl⟩
  refine ⟨q,Subtype.ext (funext fun v => ?_)⟩
  change r.val _ = r.val v
  exact congrArg r.val (Subtype.ext (L.below_mark S j _))

lemma weight_off {V : Type*} [DecidableEq V] {s : Finset V} (q : Face s) {v : V} (h : v ∉ s) :
    weight q v = 0 := dif_neg h

lemma fibers_iff (cov : IsCoveringMap p) (j j' : Fin M) (q : Face (L.labels S j))
    (q' : Face (L.labels S j')) :
    L.map j (L.back S j q) = L.map j' (L.back S j' q') ↔ weight q = weight q' := by
  constructor
  · intro h
    have hb : weight (L.back S j q) = weight (L.back S j' q') :=
      (T.fibers _ _ _ _).mp (by rw [← L.over,← L.over,h])
    have same {v} (a : v ∈ T.labels (L.base j)) (b : v ∈ T.labels (L.base j')) :
        L.mark S j v = L.mark S j' v := by
      have : L.spot j v = L.spot j' v := L.agree cov h
        (funext fun u => by rw [peak_weight _ a,peak_weight _ b])
      rw [mark,mark,this]
    funext w
    by_cases hw : w ∈ L.labels S j
    · obtain ⟨a,e⟩ := (L.mem_labels S).mp hw
      rw [← e,← L.back_weight S j q _ a,hb]
      by_cases b : below w ∈ T.labels (L.base j')
      · rw [L.back_weight S j' q' _ b,same a b]
      · rw [weight_off _ b,weight_off q' fun c => b (by simpa using ((L.mem_labels S).mp c).1)]
    · rw [weight_off q hw]
      by_cases hw' : w ∈ L.labels S j'
      · obtain ⟨b,e⟩ := (L.mem_labels S).mp hw'
        rw [← e,← L.back_weight S j' q' _ b,← hb,weight_off _ fun a => hw ?_]
        exact (L.mem_labels S).mpr ⟨a,(same a b).trans e⟩
      · rw [weight_off q' hw']
  · intro h
    obtain ⟨w,hw,hz⟩ := Face.some_weight q
    have hw' : w ∈ L.labels S j' := by
      by_contra c
      exact hz (by rw [h,weight_off q' c])
    refine L.mates S cov hw hw' (funext fun v => ?_)
    by_cases a : v ∈ T.labels (L.base j) <;> by_cases b : v ∈ T.labels (L.base j')
    · rw [L.back_weight S j q v a,L.back_weight S j' q' v b,h,L.mates_mark S cov hw hw' a b]
    · rw [L.back_weight S j q v a,weight_off _ b,h,
        weight_off q' fun c => b (by simpa using ((L.mem_labels S).mp c).1)]
    · rw [L.back_weight S j' q' v b,weight_off _ a,← h,
        weight_off q fun c => a (by simpa using ((L.mem_labels S).mp c).1)]
    · rw [weight_off _ a,weight_off _ b]

/-- The lifted triangulation. -/
def triangulation [T2Space X] (cov : IsCoveringMap p) : Triangulation (Fin M) (Fin (n*k)) X where
  labels := L.labels S
  three := L.labels_card S
  unique := L.labels_injective S cov
  chart j q := L.map j (L.back S j q)
  continuous j := (L.map j).continuous.comp (L.back_cont S j)
  fibers := L.fibers_iff S cov
  cover := by
    refine eq_univ_of_forall fun x => ?_
    obtain ⟨i,q,hq⟩ := mem_iUnion.mp (T.cover.symm ▸ mem_univ (p x) : p x ∈ ⋃ i, range (T.chart i))
    obtain ⟨j,r,_,_,h⟩ := L.hit i q x hq.symm
    obtain ⟨q',hq'⟩ := L.back_onto S j r
    exact mem_iUnion.mpr ⟨j,q',by change L.map j (L.back S j q') = x; rw [hq',h]⟩
  finalTopology U hU := by
    have c (j : Fin M) : Continuous fun q => L.map j (L.back S j q) :=
      (L.map j).continuous.comp (L.back_cont S j)
    have : U = ⋃ j, (fun q => L.map j (L.back S j q)) '' ((fun q => L.map j (L.back S j q)) ⁻¹' U) := by
      refine Subset.antisymm (fun x hx => ?_) (iUnion_subset fun j => image_preimage_subset _ _)
      obtain ⟨i,q,hq⟩ := mem_iUnion.mp (T.cover.symm ▸ mem_univ (p x) : p x ∈ ⋃ i, range (T.chart i))
      obtain ⟨j,r,_,_,h⟩ := L.hit i q x hq.symm
      obtain ⟨q',hq'⟩ := L.back_onto S j r
      have e : L.map j (L.back S j q') = x := by rw [hq',h]
      exact mem_iUnion.mpr ⟨j,q',by change L.map j (L.back S j q') ∈ U; rw [e]; exact hx,e⟩
    rw [this]
    exact isClosed_iUnion_of_finite fun j => ((hU j).isCompact.image (c j)).isClosed

/-- Directions of the triangles below pass to the triangles above. -/
def raise (R : Fin m → Corners n) (j : Fin M) : Corners (n*k) :=
  (L.mark S j (R (L.base j)).1,L.mark S j (R (L.base j)).2.1,L.mark S j (R (L.base j)).2.2)

lemma raise_rising {R : Fin m → Corners n} (up : ∀ i, Rising (R i)) (j : Fin M) :
    Rising (L.raise S R j) := ⟨L.mark_lt S j (up _).1,L.mark_lt S j (up _).2⟩

lemma raise_labels {R : Fin m → Corners n} (hR : T.labels = fun i => corners (R i)) :
    L.labels S = fun j => corners (L.raise S R j) := by
  funext j
  rw [labels,hR]
  simp [corners,raise,Finset.image_insert]

lemma raise_along {R : Fin m → Corners n} (hR : T.labels = fun i => corners (R i)) (j : Fin M)
    (w u : Fin (n*k)) : along (L.raise S R j) w u =
      if w ∈ L.labels S j ∧ u ∈ L.labels S j then along (R (L.base j)) (below w) (below u) else 0 := by
  have at1 (c : Fin n) (hc : c ∈ T.labels (L.base j)) (w : Fin (n*k)) :
      L.mark S j c = w ↔ w ∈ L.labels S j ∧ c = below w := by
    constructor
    · rintro rfl
      exact ⟨Finset.mem_image_of_mem _ hc,(L.below_mark S j c).symm⟩
    · rintro ⟨a,rfl⟩
      exact ((L.mem_labels S).mp a).2
  have h1 : (R (L.base j)).1 ∈ T.labels (L.base j) := by rw [hR]; simp [corners]
  have h2 : (R (L.base j)).2.1 ∈ T.labels (L.base j) := by rw [hR]; simp [corners]
  have h3 : (R (L.base j)).2.2 ∈ T.labels (L.base j) := by rw [hR]; simp [corners]
  simp only [along,raise,at1 _ h1,at1 _ h2,at1 _ h3]
  by_cases a : w ∈ L.labels S j <;> by_cases b : u ∈ L.labels S j <;> simp [a,b]

/-- The lifted triangles of a consistently directed mesh are consistently directed. -/
theorem raise_directed (cov : IsCoveringMap p) {R : Fin m → Corners n}
    (hR : T.labels = fun i => corners (R i)) (h : Directed R) : Directed (L.raise S R) := by
  obtain ⟨s,hs,hz⟩ := h
  refine ⟨fun j => s (L.base j),fun j => hs _,fun w u => ?_⟩
  simp only [L.raise_along S hR]
  by_cases ex : ∃ j, w ∈ L.labels S j ∧ u ∈ L.labels S j
  · obtain ⟨j₀,hw,hu⟩ := ex
    refine Eq.trans ?_ (hz (below w) (below u))
    have off {i : Fin m} (h : ¬(below w ∈ T.labels i ∧ below u ∈ T.labels i)) :
        along (R i) (below w) (below u) = 0 := by
      have hi : T.labels i = {(R i).1,(R i).2.1,(R i).2.2} := congrFun hR i
      rw [hi] at h
      simp only [Finset.mem_insert,Finset.mem_singleton] at h
      have n1 : ¬((R i).1 = below w ∧ (R i).2.1 = below u) := fun ⟨a,b⟩ => h ⟨.inl a.symm,.inr (.inl b.symm)⟩
      have n2 : ¬((R i).2.1 = below w ∧ (R i).2.2 = below u) :=
        fun ⟨a,b⟩ => h ⟨.inr (.inl a.symm),.inr (.inr b.symm)⟩
      have n3 : ¬((R i).1 = below w ∧ (R i).2.2 = below u) := fun ⟨a,b⟩ => h ⟨.inl a.symm,.inr (.inr b.symm)⟩
      rw [along]
      have n4 : ¬((R i).1 = below u ∧ (R i).2.1 = below w) := fun ⟨a,b⟩ => h ⟨.inr (.inl b.symm),.inl a.symm⟩
      have n5 : ¬((R i).2.1 = below u ∧ (R i).2.2 = below w) :=
        fun ⟨a,b⟩ => h ⟨.inr (.inr b.symm),.inr (.inl a.symm)⟩
      have n6 : ¬((R i).1 = below u ∧ (R i).2.2 = below w) := fun ⟨a,b⟩ => h ⟨.inr (.inr b.symm),.inl a.symm⟩
      simp [n1,n2,n3]
    refine Finset.sum_bij_ne_zero (fun j _ _ => L.base j) (fun _ _ _ => Finset.mem_univ _) ?_ ?_ ?_
    · intro j _ hj j' _ hj' hb
      have a : w ∈ L.labels S j ∧ u ∈ L.labels S j := by by_contra c; simp [c] at hj
      have a' : w ∈ L.labels S j' ∧ u ∈ L.labels S j' := by by_contra c; simp [c] at hj'
      exact L.same_index S cov a.1 a'.1 hb
    · intro i _ hi
      have a : below w ∈ T.labels i ∧ below u ∈ T.labels i := by
        by_contra c; exact hi (by rw [off c,mul_zero])
      obtain ⟨j,rfl,hj⟩ := L.through S hw a.1
      have b := (L.mem_labels S).mp hu
      have c : u ∈ L.labels S j := (L.mem_labels S).mpr
        ⟨a.2,(L.mates_mark S cov hj hw a.2 b.1).trans b.2⟩
      exact ⟨j,Finset.mem_univ _,by rw [if_pos ⟨hj,c⟩]; exact hi,rfl⟩
    · intro j _ hj
      have a : w ∈ L.labels S j ∧ u ∈ L.labels S j := by by_contra c; simp [c] at hj
      rw [if_pos a]
  · push Not at ex
    exact Finset.sum_eq_zero fun j _ => by rw [if_neg fun c => ex j c.1 c.2,mul_zero]

end Lifts

/-- A closed surface covering a triangulated closed surface with finitely many sheets is
triangulated by the lifted triangles; a consistent direction of the triangles lifts too. -/
theorem lifted_mesh [T2Space X] (cov : IsCoveringMap p) (num : ∀ y, Nonempty (↥(p ⁻¹' {y}) ≃ Fin k))
    (T : Triangulation (Fin m) (Fin n) Y) (hT : TriangulatedSurface T) {R : Fin m → Corners n}
    (up : ∀ i, Rising (R i)) (hR : T.labels = fun i => corners (R i)) :
    ∃ (S : Triangulation (Fin (m*k)) (Fin (n*k)) X) (Q : Fin (m*k) → Corners (n*k)),
      TriangulatedSurface S ∧ (∀ i, Rising (Q i)) ∧ S.labels = (fun i => corners (Q i)) ∧
      (Directed R → Directed Q) := by
  obtain ⟨S⟩ := sheets_of num
  obtain ⟨L⟩ := lifts_exist (T := T) cov S
  exact ⟨L.triangulation S cov,L.raise S R,L.closed S cov hT,L.raise_rising S up,
    L.raise_labels S hR,L.raise_directed S cov hR⟩

/-- A connected finite-sheeted cover of a closed orientable surface is a closed orientable surface,
with characteristic multiplied by the number of sheets. -/
theorem orientable_cover [ConnectedSpace X] [T2Space X] [ConnectedSpace Y] [T2Space Y]
    (cov : IsCoveringMap p) (num : ∀ y, Nonempty (↥(p ⁻¹' {y}) ≃ Fin k))
    (T : Triangulation (Fin m) (Fin n) Y) (hT : TriangulatedSurface T) {a : Normal}
    (ha : a.holes = 0) (flat : a.twisted = false) (e : Y ≃ₜ Pasted [a.word]) :
    ∃ b : Normal, b.holes = 0 ∧ b.twisted = false ∧ b.chi = k*a.chi ∧
      Nonempty (X ≃ₜ Pasted [b.word]) := by
  obtain ⟨R,up,hR⟩ := rising_labels T hT
  obtain ⟨S,Q,hS,uq,hQ,dir⟩ := lifted_mesh cov num T hT up hR
  obtain ⟨b,hb,⟨f⟩⟩ := triangulated_normal S hS
  obtain ⟨i⟩ := surface_root T
  obtain ⟨j⟩ := surface_root S
  haveI : CompactSpace X := (theorem_4_12 S).mpr inferInstance
  haveI : CompactSpace Y := (theorem_4_12 T).mpr inferInstance
  have c := triangulated_cover (covering_manifold (triangulated_surface S hS) (triangulated_surface T hT) cov)
    k num S T
  rw [triangulated_chi S hS hb f,triangulated_chi T hT ha e] at c
  refine ⟨b,hb,?_,c,⟨f⟩⟩
  obtain ⟨g⟩ := meshCoordinates T
  obtain ⟨g'⟩ := meshCoordinates S
  have iT : ClosedSurfaceIncidence T.labels := hT
  have iS : ClosedSurfaceIncidence S.labels := hS
  rw [hR] at g iT
  rw [hQ] at g' iS
  exact (mesh_type uq j iS hb (g'.symm.trans f)).2.mp
    (dir ((mesh_type up i iT ha (g.symm.trans e)).2.mpr flat))

end
end Kinsey.TopologyOfSurfaces.Chapter07
