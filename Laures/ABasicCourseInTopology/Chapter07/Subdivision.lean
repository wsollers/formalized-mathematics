import Laures.ABasicCourseInTopology.Chapter07.Functors
import Laures.ABasicCourseInTopology.Chapter06.Gluing
import Mathlib.Topology.Subpath

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter07
open Set CategoryTheory Chapter06
open scoped unitInterval
variable {X : Type*} [TopologicalSpace X] {U V : Set X}

structure TwoOpen (U V : Set X) : Prop where
  left : IsOpen U
  right : IsOpen V
  cover : U ∪ V = univ

lemma TwoOpen.mem (o : TwoOpen U V) (x : X) : x ∈ U ∨ x ∈ V :=
  show x ∈ U ∪ V by rw [o.cover]; trivial

def Small (U V : Set X) {T : Type*} (f : T → X) := (∀ s, f s ∈ U) ∨ (∀ s, f s ∈ V)

lemma Small.comp {T S : Type*} {f : T → X} (h : Small U V f) (g : S → T) :
    Small U V (f ∘ g) := h.imp (fun e s => e (g s)) (fun e s => e (g s))

theorem figure_7_6 (o : TwoOpen U V) (p : C(I,X)) :
    ∃ t : ℕ → I, t 0 = 0 ∧ Monotone t ∧ (∃ n, ∀ m ≥ n, t m = 1) ∧
      ∀ n, MapsTo p (Icc (t n) (t (n+1))) U ∨ MapsTo p (Icc (t n) (t (n+1))) V := by
  let c (b : Bool) := p ⁻¹' (if b then U else V)
  have hc : ∀ b, IsOpen (c b) := by
    intro b; cases b
    · exact o.right.preimage p.continuous
    · exact o.left.preimage p.continuous
  obtain ⟨t,z,m,e,h⟩ := exists_monotone_Icc_subset_open_cover_unitInterval hc (by
    intro s _
    rcases o.mem (p s) with u|v
    · exact mem_iUnion.mpr ⟨true,u⟩
    · exact mem_iUnion.mpr ⟨false,v⟩)
  refine ⟨t,z,m,e,fun n => ?_⟩
  rcases h n with ⟨b,hb⟩
  cases b
  · exact Or.inr hb
  · exact Or.inl hb
abbrev PathSubdivision := @figure_7_6

theorem figure_7_7 (o : TwoOpen U V) (H : C(I × I,X)) :
    ∃ t : ℕ → I, t 0 = 0 ∧ Monotone t ∧ (∃ n, ∀ m ≥ n, t m = 1) ∧
      ∀ n m, let rect := Icc (t n) (t (n+1)) ×ˢ Icc (t m) (t (m+1))
             MapsTo H rect U ∨ MapsTo H rect V := by
  let c (b : Bool) := H ⁻¹' (if b then U else V)
  have hc : ∀ b, IsOpen (c b) := by
    intro b; cases b
    · exact o.right.preimage H.continuous
    · exact o.left.preimage H.continuous
  obtain ⟨t,z,m,e,h⟩ := exists_monotone_Icc_subset_open_cover_unitInterval_prod_self hc (by
    intro s _
    rcases o.mem (H s) with u|v
    · exact mem_iUnion.mpr ⟨true,u⟩
    · exact mem_iUnion.mpr ⟨false,v⟩)
  refine ⟨t,z,m,e,fun i j => ?_⟩
  rcases h i j with ⟨b,hb⟩
  cases b
  · exact Or.inr hb
  · exact Or.inl hb
abbrev HomotopyGrid := @figure_7_7

lemma mesh_induction {t : ℕ → I} (z : t 0 = 0) (m : Monotone t)
    (e : ∃ n, ∀ k ≥ n, t k = 1) (P : I → I → Prop)
    (unit : ∀ a, P a a)
    (step : ∀ a b c, a ≤ b → b ≤ c → P a b → P b c → P a c)
    (base : ∀ n a b, t n ≤ a → a ≤ b → b ≤ t (n+1) → P a b)
    {a b : I} (hab : a ≤ b) : P a b := by
  obtain ⟨N,hN⟩ := e
  have h (n : ℕ) : ∀ b, a ≤ b → b ≤ t n → P a b := by
    induction n with
    | zero =>
      intro b ab hb
      rw [z] at hb
      rw [le_antisymm ab (hb.trans (show (0 : I) ≤ a from a.property.1))]
      exact unit _
    | succ n ih =>
      intro b ab hb
      rcases le_total b (t n) with h|h
      · exact ih b ab h
      rcases le_total a (t n) with k|k
      · exact step a _ b k h (ih _ k le_rfl) (base n _ _ le_rfl h hb)
      exact base n _ _ k ab hb
  exact h N b hab (by rw [hN _ le_rfl]; exact b.property.2)

def piece (p : C(I,X)) (a b : I) : Path (p a) (p b) :=
  (⟨p,rfl,rfl⟩ : Path (p 0) (p 1)).subpath a b

lemma piece_eq (p : C(I,X)) (a b t : I) : piece p a b t = p (Icc.convexComb a b t) := rfl

lemma piece_small {p : C(I,X)} {a b : I} (h : a ≤ b)
    (s : MapsTo p (Icc a b) U ∨ MapsTo p (Icc a b) V) : Small U V (piece p a b) := by
  have k (t : I) : Icc.convexComb a b t ∈ Icc a b :=
    ⟨Icc.le_convexComb h t,Icc.convexComb_le h t⟩
  exact s.imp (fun u t => u (k t)) (fun v t => v (k t))

lemma interval_induction (o : TwoOpen U V) (p : C(I,X)) (P : I → I → Prop)
    (step : ∀ a b c, a ≤ b → b ≤ c → P a b → P b c → P a c)
    (base : ∀ a b, a ≤ b → Small U V (piece p a b) → P a b)
    {a b : I} (hab : a ≤ b) : P a b := by
  obtain ⟨t,z,m,e,h⟩ := figure_7_6 o p
  apply mesh_induction z m e P _ step _ hab
  · intro a
    apply base _ _ le_rfl
    simpa [Small,piece] using o.mem (p a)
  · intro n a b ha ab hb
    exact base _ _ ab (piece_small ab ((h n).imp
      (fun hu => hu.mono_left (Icc_subset_Icc ha hb))
      (fun hv => hv.mono_left (Icc_subset_Icc ha hb))))

variable {D : Type*} [Groupoid D] {B : X → D}

lemma compose_heq {a b c a' b' c' : D} (ha : a = a') (hb : b = b') (hc : c = c')
    {f : a ⟶ b} {g : b ⟶ c} {f' : a' ⟶ b'} {g' : b' ⟶ c'}
    (hf : HEq f f') (hg : HEq g g') : HEq (f ≫ g) (f' ≫ g') := by
  subst a' b' c'
  rw [eq_of_heq hf,eq_of_heq hg]

structure LocalData (U V : Set X) (B : X → D) where
  cover : TwoOpen U V
  read : ∀ {x y : X} (p : Path x y), Small U V p → (B x ⟶ B y)
  chart : ∀ W, W = U ∨ W = V → ∃ F : PathGroupoid ↥W ⥤ D,
    (∀ a : W, B a = F.obj ⟨a⟩) ∧
    ∀ {a b : W} (p : Path a b) (h : Small U V (p.map (into W).continuous)),
      HEq (read _ h) (F.map (⟦p⟧ : FundamentalGroupoid.mk a ⟶ FundamentalGroupoid.mk b))

namespace LocalData
variable (L : LocalData U V B)

lemma read_heq {x y x' y' : X} {p : Path x y} {q : Path x' y'}
    (h : Small U V p) (k : Small U V q) (e : ∀ s, p s = q s) :
    HEq (L.read p h) (L.read q k) := by
  have a : x = x' := p.source.symm.trans ((e 0).trans q.source)
  have b : y = y' := p.target.symm.trans ((e 1).trans q.target)
  subst x' y'
  cases Path.ext (funext e)
  rfl

lemma sameChart {T : Type*} [TopologicalSpace T] (f : C(T,X)) (s : Small U V f) :
    ∃ F : PathGroupoid T ⥤ D, (∀ a, B (f a) = F.obj ⟨a⟩) ∧
      ∀ {a b : T} (q : Path a b) {x y : X} (p : Path x y) (h : Small U V p),
        (∀ u, p u = f (q u)) →
        HEq (L.read p h) (F.map (⟦q⟧ : FundamentalGroupoid.mk a ⟶ FundamentalGroupoid.mk b)) := by
  obtain ⟨W,w,h⟩ : ∃ W, (W = U ∨ W = V) ∧ ∀ t, f t ∈ W :=
    s.elim (fun h => ⟨U,.inl rfl,h⟩) (fun h => ⟨V,.inr rfl,h⟩)
  obtain ⟨G,g,k⟩ := L.chart W w
  let i : C(T,W) := ⟨fun t => ⟨f t,h t⟩,f.continuous.subtype_mk _⟩
  refine ⟨FundamentalGroupoid.map i ⋙ G,fun a => g (i a),?_⟩
  intro a b q x y p hp e
  exact (L.read_heq hp (s.comp q) e).trans (k (q.map i.continuous) (s.comp q))

lemma read_const (x : X) (h : Small U V (Path.refl x)) :
    L.read (Path.refl x) h = 𝟙 (B x) := by
  obtain ⟨F,e,k⟩ := L.sameChart (ContinuousMap.const I x) h
  have v := k (Path.refl 0) (Path.refl x) h (fun _ => rfl)
  change HEq _ (F.map (𝟙 (FundamentalGroupoid.mk (0 : I)))) at v
  rw [F.map_id] at v
  have atZero : B x = F.obj ⟨0⟩ := e 0
  exact eq_of_heq (v.trans (by rw [atZero]))

def On (p : C(I,X)) (a b : I) := MapsTo p (Icc a b) U ∨ MapsTo p (Icc a b) V

lemma restrict {p : C(I,X)} {a b c d : I} (s : On (U := U) (V := V) p a b)
    (h : a ≤ c) (k : d ≤ b) : On (U := U) (V := V) p c d :=
  s.imp (fun u => u.mono_left (Icc_subset_Icc h k)) (fun v => v.mono_left (Icc_subset_Icc h k))

lemma on_iff {p : C(I,X)} {a b : I} (h : a ≤ b) :
    On (U := U) (V := V) p a b ↔ Small U V (piece p a b) := by
  have aux (W : Set X) : (∀ s, piece p a b s ∈ W) ↔ MapsTo p (Icc a b) W := by
    rw [← range_subset_iff, piece,Path.range_subpath_of_le _ _ _ h]
    exact image_subset_iff
  exact (or_congr (aux U) (aux V)).symm

lemma read_split (p : C(I,X)) {a b c : I} (ab : a ≤ b) (bc : b ≤ c)
    (s : On (U := U) (V := V) p a c) :
    L.read (piece p a c) (piece_small (ab.trans bc) s) =
      L.read (piece p a b) (piece_small ab (restrict s le_rfl bc)) ≫
      L.read (piece p b c) (piece_small bc (restrict s ab le_rfl)) := by
  let f : C(I,X) := ⟨fun t => p (max a (min t c)),by fun_prop⟩
  have hf (t : I) : max a (min t c) ∈ Icc a c :=
    ⟨le_max_left _ _,max_le (ab.trans bc) (min_le_right _ _)⟩
  obtain ⟨F,e,k⟩ := L.sameChart f (s.imp (fun u t => u (hf t)) (fun v t => v (hf t)))
  have fixed {t : I} (at' : a ≤ t) (tc : t ≤ c) : f t = p t := by
    change p (max a (min t c)) = _
    rw [min_eq_left tc,max_eq_right at']
  have obj {t : I} (at' : a ≤ t) (tc : t ≤ c) : B (p t) = F.obj ⟨t⟩ :=
    (congrArg B (fixed at' tc)).symm.trans (e t)
  have cmp {i j : I} (ai : a ≤ i) (ij : i ≤ j) (jc : j ≤ c) :=
    k (Path.id.subpath i j) (piece p i j) (piece_small ij (restrict s ai jc))
      (fun t => (fixed (ai.trans (Icc.le_convexComb ij t))
        ((Icc.convexComb_le ij t).trans jc)).symm)
  have v := cmp le_rfl (ab.trans bc) le_rfl
  let segment (i j : I) : FundamentalGroupoid.mk i ⟶ FundamentalGroupoid.mk j :=
    ⟦Path.id.subpath i j⟧
  have h : segment a c = segment a b ≫ segment b c :=
    (Path.Homotopic.Quotient.eq.mpr ⟨Path.Homotopy.subpathTransSubpath Path.id a b c⟩).symm
  change HEq _ (F.map (segment a c)) at v
  rw [h,F.map_comp] at v
  exact eq_of_heq (v.trans (compose_heq (obj le_rfl (ab.trans bc)) (obj ab bc)
    (obj (ab.trans bc) le_rfl) (cmp le_rfl ab bc) (cmp ab bc le_rfl)).symm)

inductive Walk (L : LocalData U V B) (p : C(I,X)) : ∀ a b : I, (B (p a) ⟶ B (p b)) → Prop
  | short {a b : I} (h : a ≤ b) (s : Small U V (piece p a b)) :
      Walk L p a b (L.read (piece p a b) s)
  | append {a b c : I} {f : B (p a) ⟶ B (p b)} {g : B (p b) ⟶ B (p c)}
      (ab : a ≤ b) (bc : b ≤ c) (l : Walk L p a b f) (r : Walk L p b c g) :
      Walk L p a c (f ≫ g)

theorem p147_l24 (p : C(I,X)) {a b : I} (h : a ≤ b) : ∃ f, L.Walk p a b f :=
  interval_induction L.cover p (fun a b => ∃ f, L.Walk p a b f)
    (by rintro a b c ab bc ⟨f,l⟩ ⟨g,r⟩; exact ⟨_,.append ab bc l r⟩)
    (fun _ _ ab s => ⟨_,.short ab s⟩) h

variable {L} {p : C(I,X)} {a b : I} {f : B (p a) ⟶ B (p b)}

lemma Walk.local_eq (d : L.Walk p a b f) (ab : a ≤ b) (s : Small U V (piece p a b)) :
    f = L.read _ s := by
  induction d with
  | short => rfl
  | append h k _ _ ih ik =>
    have w := (on_iff ab).mpr s
    rw [ih h (piece_small h (restrict w le_rfl k)),ik k (piece_small k (restrict w h le_rfl))]
    exact (L.read_split p h k w).symm

lemma Walk.cut (d : L.Walk p a b f) (c : I) (ac : a ≤ c) (cb : c ≤ b) :
    ∃ g h, L.Walk p a c g ∧ L.Walk p c b h ∧ f = g ≫ h := by
  induction d with
  | short ab s =>
    have w := (on_iff ab).mpr s
    exact ⟨_,_,.short ac (piece_small ac (restrict w le_rfl cb)),
      .short cb (piece_small cb (restrict w ac le_rfl)),L.read_split p ac cb w⟩
  | @append i j k u v ij jk l r il ir =>
    rcases le_total c j with h|h
    · obtain ⟨g,t,hg,ht,e⟩ := il ac h
      exact ⟨_,_,hg,.append h jk ht r,by rw [e,Category.assoc]⟩
    obtain ⟨t,g,ht,hg,e⟩ := ir h cb
    exact ⟨_,_,.append ij h l ht,hg,by rw [e,Category.assoc]⟩

lemma Walk.unique (d : L.Walk p a b f) {g} (e : L.Walk p a b g) : f = g := by
  induction d with
  | short ab s => exact (e.local_eq ab s).symm
  | @append i j k u v ij jk l r il ir =>
    obtain ⟨s,t,hs,ht,h⟩ := e.cut j ij jk
    rw [h,il hs,ir ht]

variable (L)
def trace (p : C(I,X)) {a b : I} (h : a ≤ b) := (L.p147_l24 p h).choose

theorem p148_l04 (d : L.Walk p a b f) (h : a ≤ b) : f = L.trace p h :=
  d.unique (L.p147_l24 p h).choose_spec

lemma trace_short (h : a ≤ b) (s : Small U V (piece p a b)) : L.trace p h = L.read _ s :=
  (L.p147_l24 p h).choose_spec.local_eq h s

lemma trace_split (p : C(I,X)) {a b c : I} (h : a ≤ b) (k : b ≤ c) :
    L.trace p (h.trans k) = L.trace p h ≫ L.trace p k :=
  (L.p148_l04 (.append h k (L.p147_l24 p h).choose_spec (L.p147_l24 p k).choose_spec) _).symm

end LocalData
abbrev DecomposeArrow := @LocalData.p147_l24
abbrev IndependentOfSubdivision := @LocalData.p148_l04
end Laures.ABasicCourseInTopology.Chapter07
