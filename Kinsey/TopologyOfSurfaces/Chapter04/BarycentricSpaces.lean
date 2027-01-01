import Kinsey.TopologyOfSurfaces.Chapter04.Barycentric

namespace Kinsey.TopologyOfSurfaces.Chapter04
open Function Set Topology
noncomputable section
namespace Bary

variable {V E F : Type*} (K : Incidences V E F)

/-- The point at distance `t` along side `i` of triangle `f`, in the direction of its edge. -/
def along (f : F) (i : Fin 3) (t : unitInterval) : Tri :=
  span (K.cornerAt f i false) (K.cornerAt f i true) t

inductive Glued : (Σ _ : F, Tri) → (Σ _ : F, Tri) → Prop
  | side {f i g j} (h : K.side f i = K.side g j) (t : unitInterval) :
      Glued ⟨f,along K f i t⟩ ⟨g,along K g j t⟩
  | corner {f i g j} (h : K.corner f i = K.corner g j) : Glued ⟨f,vert i⟩ ⟨g,vert j⟩

/-- The space of the pattern: its triangles, glued along equally named sides and corners. -/
abbrev Realized := Quot (Glued K)

abbrev point (f : F) (P : Tri) : Realized K := Quot.mk _ ⟨f,P⟩

def flagPoint (p : Flag F) (a : Tri) : Tri :=
  place (K.cornerAt p.1 p.2.1 p.2.2) p.2.1 (K.opposite p.1 p.2.1 p.2.2) a

lemma flag_at (f : F) {k i : Fin 3} (h : k ≠ i) : ∃ b, K.cornerAt f i b = k := by
  have a := K.distinct f i
  have b := K.opposite f i false
  have c := K.opposite f i true
  have : K.cornerAt f i false = k ∨ K.cornerAt f i true = k := by omega
  exact this.elim (fun h => ⟨false,h⟩) fun h => ⟨true,h⟩

lemma flag_onto (f : F) (P : Tri) : ∃ i b a, flagPoint K (f,i,b) a = P := by
  obtain ⟨k,i,h,a,e⟩ := place_onto P
  obtain ⟨b,rfl⟩ := flag_at K f h
  exact ⟨i,b,a,e⟩

lemma flag_cont (p : Flag F) : Continuous (flagPoint K p) :=
  place_cont _ _ (K.opposite p.1 p.2.1 p.2.2)

lemma place_congr {k i k' i' : Fin 3} {h : k ≠ i} {h' : k' ≠ i'} {a : Tri}
    (e : a.val 0 = 0 ∨ k = k') (e' : a.val 1 = 0 ∨ i = i') : place k i h a = place k' i' h' a := by
  refine Subtype.ext (funext fun j => ?_)
  have x : (if j = k then a.val 0 else 0) = if j = k' then a.val 0 else 0 := by
    rcases e with e | rfl
    · simp [e]
    · rfl
  have y : (if j = i then 0 else a.val 1/2) = if j = i' then 0 else a.val 1/2 := by
    rcases e' with e | rfl
    · simp [e]
    · rfl
  change _ + _ + _ = _ + _ + _
  rw [x,y]

/-- The position on a side of the point of its half next to end `b`. -/
def spot (b : Bool) (a : Tri) : unitInterval :=
  ⟨(if b then a.val 0 else 0) + a.val 1/2,by
    have := a.property.1 0; have := a.property.1 1; have := a.property.1 2
    have s := a.property.2
    rw [Fin.sum_univ_three] at s
    cases b <;> simp <;> constructor <;> linarith⟩

lemma on_side (f : F) (i : Fin 3) (b : Bool) {a : Tri} (h : a.val 2 = 0) :
    flagPoint K (f,i,b) a = along K f i (spot b a) := by
  have s := a.property.2
  rw [Fin.sum_univ_three] at s
  have d := K.distinct f i
  have o := K.opposite f i false
  have o' := K.opposite f i true
  refine Subtype.ext (funext fun j => ?_)
  cases b
  · change (if j = K.cornerAt f i false then a.val 0 else 0) + (if j = i then 0 else a.val 1/2) +
      a.val 2/3 = (if j = K.cornerAt f i false then 1-(0+a.val 1/2) else 0) +
        if j = K.cornerAt f i true then 0+a.val 1/2 else 0
    generalize K.cornerAt f i false = c at *
    generalize K.cornerAt f i true = c' at *
    have : j = c ∨ j = c' ∨ j = i := by omega
    rcases this with rfl | rfl | rfl
    · simp [d,o,h]; linarith
    · simp [d.symm,o',h]
    · simp [o.symm,o'.symm,h]
  · change (if j = K.cornerAt f i true then a.val 0 else 0) + (if j = i then 0 else a.val 1/2) +
      a.val 2/3 = (if j = K.cornerAt f i false then 1-(a.val 0+a.val 1/2) else 0) +
        if j = K.cornerAt f i true then a.val 0+a.val 1/2 else 0
    generalize K.cornerAt f i false = c at *
    generalize K.cornerAt f i true = c' at *
    have : j = c ∨ j = c' ∨ j = i := by omega
    rcases this with rfl | rfl | rfl
    · simp [d,o,h]; linarith
    · simp [d.symm,o',h]
    · simp [o.symm,o'.symm,h]

lemma on_corner (p : Flag F) {a : Tri} (h : a.val 1 = 0) (h' : a.val 2 = 0) :
    flagPoint K p a = vert (K.cornerAt p.1 p.2.1 p.2.2) := by
  have s := a.property.2
  rw [Fin.sum_univ_three] at s
  have e : a.val 0 = 1 := by linarith
  refine Subtype.ext (funext fun j => ?_)
  change (if j = _ then a.val 0 else 0) + (if j = _ then 0 else a.val 1/2) + a.val 2/3 = _
  simp [h,h',e,vert,Pi.single_apply]

lemma side_same {f g : F} {i j : Fin 3} {b c : Bool} {a : Tri} (h : a.val 2 = 0)
    (e : K.side f i = K.side g j) (hb : a.val 0 = 0 ∨ b = c) :
    point K f (flagPoint K (f,i,b) a) = point K g (flagPoint K (g,j,c) a) := by
  rw [on_side K f i b h,on_side K g j c h]
  have : spot b a = spot c a := by
    rcases hb with hb | rfl
    · exact Subtype.ext (by cases b <;> cases c <;> simp [spot,hb])
    · rfl
  rw [this]
  exact Quot.sound (.side e _)

lemma corner_same {p q : Flag F} {a : Tri} (h : a.val 1 = 0) (h' : a.val 2 = 0)
    (e : (flagLabels K p).1 = (flagLabels K q).1) :
    point K p.1 (flagPoint K p a) = point K q.1 (flagPoint K q a) := by
  rw [on_corner K p h h',on_corner K q h h']
  exact Quot.sound (.corner (by rwa [← K.tipMatchesCorner,← K.tipMatchesCorner]))

lemma slices (f : F) {S : Set Tri} (h : ∀ i b, IsClosed (flagPoint K (f,i,b) ⁻¹' S)) : IsClosed S := by
  have : S = ⋃ x : Fin 3 × Bool, flagPoint K (f,x) '' (flagPoint K (f,x) ⁻¹' S) := by
    refine Subset.antisymm (fun P hP => ?_) (iUnion_subset fun x => image_preimage_subset _ _)
    obtain ⟨i,b,a,rfl⟩ := flag_onto K f P
    exact mem_iUnion.mpr ⟨(i,b),a,hP,rfl⟩
  rw [this]
  exact isClosed_iUnion_of_finite fun x => ((h x.1 x.2).isCompact.image (flag_cont K _)).isClosed

/-! ### The first subdivision of a regular pattern -/

lemma corner_injective (h : regularIncidence K) (f : F) : Injective (K.corner f) := by
  intro j k e
  by_contra n
  have third : ∀ j k : Fin 3, ∃ i, j ≠ i ∧ k ≠ i := by decide
  obtain ⟨i,hj,hk⟩ := third j k
  obtain ⟨b,rfl⟩ := flag_at K f hj
  obtain ⟨c,rfl⟩ := flag_at K f hk
  rw [← K.tipMatchesCorner,← K.tipMatchesCorner] at e
  exact n (congrArg _ (h.1 _ e))

lemma meet (h : regularIncidence K) {p q : Flag F} {a : Tri}
    (h0 : a.val 0 = 0 ∨ (flagLabels K p).1 = (flagLabels K q).1)
    (h1 : a.val 1 = 0 ∨ (flagLabels K p).2.1 = (flagLabels K q).2.1)
    (h2 : a.val 2 = 0 ∨ p.1 = q.1) :
    point K p.1 (flagPoint K p a) = point K q.1 (flagPoint K q a) := by
  obtain ⟨f,i,b⟩ := p
  obtain ⟨g,j,c⟩ := q
  by_cases z : a.val 2 = 0
  · by_cases y : a.val 1 = 0
    · refine corner_same K y z (h0.resolve_left fun x => ?_)
      have s := a.property.2
      rw [Fin.sum_univ_three,x,y,z] at s
      norm_num at s
    · have e : K.side f i = K.side g j := h1.resolve_left y
      refine side_same K z e (h0.imp_right fun v => h.1 (K.side f i) (v.trans ?_))
      exact congrArg (fun e => K.tip e c) e.symm
  · obtain rfl : f = g := h2.resolve_left z
    refine congrArg (point K f) (place_congr (h0.imp_right fun v => corner_injective K h f ?_)
      (h1.imp_right fun e => h.2 f e))
    rw [← K.tipMatchesCorner,← K.tipMatchesCorner]
    exact v

variable [DecidableEq V] [DecidableEq E] [DecidableEq F]

def names (p : Flag F) : Finset (NewPoint V E F) :=
  {.inl (flagLabels K p).1,.inr (.inl (flagLabels K p).2.1),.inr (.inr p.1)}

/-- The weight carried by each new point. -/
def heavy : (Σ _ : F, Tri) → NewPoint V E F → ℝ
  | x,.inl v => ∑ j, if K.corner x.1 j = v then peak j x.2 else 0
  | x,.inr (.inl e) => ∑ j, if K.side x.1 j = e then ridge j x.2 else 0
  | x,.inr (.inr f) => if x.1 = f then depth x.2 else 0

lemma pick {ι : Type*} [DecidableEq ι] (g : Fin 3 → ι) (v : ι) (k : Fin 3) (x : ℝ) :
    (∑ j, if g j = v then (if j = k then x else 0) else 0) = if g k = v then x else 0 := by
  rw [Finset.sum_eq_single k (fun j _ h => by simp [h]) (by simp)]
  simp

lemma heavy_flag (p : Flag F) (a : Tri) : heavy K ⟨p.1,flagPoint K p a⟩ = fun
    | .inl v => if (flagLabels K p).1 = v then a.val 0 else 0
    | .inr (.inl e) => if (flagLabels K p).2.1 = e then a.val 1 else 0
    | .inr (.inr f) => if p.1 = f then a.val 2 else 0 := by
  funext x
  rcases x with v | e | f
  · simp only [heavy,flagPoint,place_peak,pick,flagLabels,K.tipMatchesCorner]
  · simp only [heavy,flagPoint,place_ridge,pick,flagLabels]
    rfl
  · simp only [heavy,flagPoint,place_depth]

omit [DecidableEq V] [DecidableEq E] [DecidableEq F] in
lemma vert_flag (f : F) (i : Fin 3) : ∃ p : Flag F, ∃ a : Tri, p.1 = f ∧ a.val 1 = 0 ∧
    a.val 2 = 0 ∧ K.cornerAt p.1 p.2.1 p.2.2 = i ∧ flagPoint K p a = vert i := by
  obtain ⟨b,hb⟩ := flag_at K f (show i ≠ i+1 by revert i; decide)
  refine ⟨(f,i+1,b),vert 0,rfl,by simp [vert],by simp [vert],hb,?_⟩
  rw [on_corner K _ (by simp [vert]) (by simp [vert]),hb]

lemma heavy_same {x y} (h : Glued K x y) : heavy K x = heavy K y := by
  cases h with
  | @side f i g j h t =>
    funext v
    have d := K.distinct
    have o := K.opposite
    rcases v with v | e | f'
    · simp only [heavy,along,span_peak (o _ _ _) (o _ _ _) (d _ _),ite_add_zero,
        Finset.sum_add_distrib,pick,← K.tipMatchesCorner,h]
    · simp only [heavy,along,span_ridge (o _ _ _) (o _ _ _) (d _ _),pick,h]
    · simp only [heavy,along,span_depth (d _ _),ite_self]
  | @corner f i g j h =>
    obtain ⟨p,a,rfl,a1,a2,c,e⟩ := vert_flag K f i
    obtain ⟨q,b,rfl,b1,b2,c',e'⟩ := vert_flag K g j
    have a0 : a.val 0 = 1 := by
      have s := a.property.2; rw [Fin.sum_univ_three] at s; linarith
    have b0 : b.val 0 = 1 := by
      have s := b.property.2; rw [Fin.sum_univ_three] at s; linarith
    rw [← e,← e',heavy_flag,heavy_flag]
    funext v
    rcases v with v | v | v
    · simp only [flagLabels,K.tipMatchesCorner,c,c',h,a0,b0]
    · simp only [a1,b1,ite_self]
    · simp only [a2,b2,ite_self]

lemma names_sum (p : Flag F) (g : NewPoint V E F → ℝ) : ∑ v ∈ names K p, g v =
    g (.inl (flagLabels K p).1) + (g (.inr (.inl (flagLabels K p).2.1)) + g (.inr (.inr p.1))) := by
  rw [names,Finset.sum_insert (by simp),Finset.sum_insert (by simp),Finset.sum_singleton]

/-- Weights on the three names of a flag, in the order corner, side, triangle. -/
def take (p : Flag F) (q : Face (names K p)) : Tri :=
  ⟨![weight q (.inl (flagLabels K p).1),weight q (.inr (.inl (flagLabels K p).2.1)),
    weight q (.inr (.inr p.1))],by
    have n (v) : 0 ≤ weight q v := by
      unfold weight
      split_ifs
      exacts [q.property.1 _,le_rfl]
    refine ⟨fun i => by fin_cases i <;> exact n _,?_⟩
    have s := q.property.2
    have e : ∑ v : ↥(names K p), q.val v = ∑ v ∈ names K p, weight q v := by
      rw [← Finset.sum_coe_sort (names K p) (weight q)]
      exact Finset.sum_congr rfl fun v _ => by unfold weight; rw [dif_pos v.property]
    rw [Fin.sum_univ_three]
    exact (add_assoc _ _ _).trans ((names_sum K p _).symm.trans (e.symm.trans s))⟩

lemma take_weight (p : Flag F) (q : Face (names K p)) : weight q = fun
    | .inl v => if (flagLabels K p).1 = v then (take K p q).val 0 else 0
    | .inr (.inl e) => if (flagLabels K p).2.1 = e then (take K p q).val 1 else 0
    | .inr (.inr f) => if p.1 = f then (take K p q).val 2 else 0 := by
  have off (v) (h : v ∉ names K p) : weight q v = 0 := by simp [weight,h]
  funext x
  rcases x with v | e | f
  · by_cases h : (flagLabels K p).1 = v
    · subst h; simp [take]
    · rw [off _ (by simp [names,Ne.symm h])]; simp [h]
  · by_cases h : (flagLabels K p).2.1 = e
    · subst h; simp [take]
    · rw [off _ (by simp [names,Ne.symm h])]; simp [h]
  · by_cases h : p.1 = f
    · subst h; simp [take]
    · rw [off _ (by simp [names,Ne.symm h])]; simp [h]

lemma take_cont (p : Flag F) : Continuous (take K p) := by
  refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
  fin_cases i <;> exact weight_cont _

lemma take_onto (p : Flag F) : Surjective (take K p) := by
  intro a
  have n := a.property.1
  let w : NewPoint V E F → ℝ := fun
    | .inl _ => a.val 0
    | .inr (.inl _) => a.val 1
    | .inr (.inr _) => a.val 2
  refine ⟨⟨fun v => w v.val,fun v => ?_,?_⟩,?_⟩
  · rcases v with ⟨v | v | v,_⟩
    exacts [n 0,n 1,n 2]
  · rw [Finset.sum_coe_sort (names K p) w,names,Finset.sum_insert (by simp),
      Finset.sum_insert (by simp),Finset.sum_singleton]
    have s := a.property.2
    rw [Fin.sum_univ_three] at s
    simpa [w,add_assoc] using s
  · refine tri_ext ?_ ?_ ?_ <;> simp [take,weight,names,w]

omit [DecidableEq V] [DecidableEq E] [DecidableEq F] in
lemma single_from {ι : Type*} [DecidableEq ι] {k k' : ι} {x y : ℝ}
    (h : ∀ j, (if k = j then x else 0) = if k' = j then y else 0) : x = y ∧ (x = 0 ∨ k = k') :=
  single_same fun j => by simpa [eq_comm] using h j

/-- When every side has two ends and every triangle three sides, the flags triangulate the
space of the pattern. -/
def firstSubdivision (h : regularIncidence K) :
    Triangulation (Flag F) (NewPoint V E F) (Realized K) where
  labels := names K
  three p := by
    rw [names,Finset.card_insert_of_notMem (by simp),Finset.card_insert_of_notMem (by simp),
      Finset.card_singleton]
  unique p q e := by
    refine p081_l12 K h (Prod.ext ?_ (Prod.ext ?_ ?_))
    · have : (.inl (flagLabels K p).1 : NewPoint V E F) ∈ names K q := e ▸ by simp [names]
      simpa [names] using this
    · have : (.inr (.inl (flagLabels K p).2.1) : NewPoint V E F) ∈ names K q := e ▸ by simp [names]
      simpa [names] using this
    · have : (.inr (.inr p.1) : NewPoint V E F) ∈ names K q := e ▸ by simp [names]
      simpa [names,flagLabels] using this
  chart p q := point K p.1 (flagPoint K p (take K p q))
  continuous p := continuous_quot_mk.comp
    (continuous_sigmaMk.comp ((flag_cont K p).comp (take_cont K p)))
  fibers p p' q q' := by
    constructor
    · intro e
      have := congrArg (Quot.lift (heavy K) fun _ _ => heavy_same K) e
      change heavy K ⟨p.1,_⟩ = heavy K ⟨p'.1,_⟩ at this
      rw [heavy_flag,heavy_flag] at this
      rw [take_weight K p q,take_weight K p' q']
      exact this
    · intro e
      rw [take_weight K p q,take_weight K p' q'] at e
      generalize take K p q = a at e ⊢
      generalize take K p' q' = b at e ⊢
      have x : a.val 0 = b.val 0 ∧ (a.val 0 = 0 ∨ (flagLabels K p).1 = (flagLabels K p').1) :=
        single_from fun v => congrFun e (.inl v)
      have y : a.val 1 = b.val 1 ∧ (a.val 1 = 0 ∨ (flagLabels K p).2.1 = (flagLabels K p').2.1) :=
        single_from fun v => congrFun e (.inr (.inl v))
      have z : a.val 2 = b.val 2 ∧ (a.val 2 = 0 ∨ p.1 = p'.1) :=
        single_from fun v => congrFun e (.inr (.inr v))
      obtain rfl := tri_ext x.1 y.1 z.1
      exact meet K h x.2 y.2 z.2
  cover := by
    refine eq_univ_of_forall ?_
    rintro ⟨f,P⟩
    obtain ⟨i,b,a,rfl⟩ := flag_onto K f P
    obtain ⟨q,rfl⟩ := take_onto K (f,i,b) a
    exact mem_iUnion.mpr ⟨(f,i,b),q,rfl⟩
  finalTopology U hU := by
    refine isClosed_coinduced.mpr (isClosed_sigma_iff.mpr fun f => slices K f fun i b => ?_)
    have q : IsQuotientMap (take K (f,i,b)) :=
      .of_surjective_continuous (take_onto K _) (take_cont K _)
    exact q.isClosed_preimage.mp (hU (f,i,b))

end Bary
end
end Kinsey.TopologyOfSurfaces.Chapter04
