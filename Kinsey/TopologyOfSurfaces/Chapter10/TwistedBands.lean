import Kinsey.TopologyOfSurfaces.Chapter10.SphereComplements

/-! Around an embedded twisted band, the loops that miss the band are twice the loops that miss its rim. -/

namespace Kinsey.TopologyOfSurfaces.Chapter10.Removal
open Set unitInterval Topology Chapter09.Small
noncomputable section
variable {R : Type*} [CommRing R] {X : Type*} [TopologicalSpace X] {n : ℕ}

section Steps
variable {U V S T : Set X}

lemma fill {A : Set X} (h : Clear R A (n+1)) {x y : Ch R (n+1) X} (hx : x ∈ On R A (n+1))
    (hy : y ∈ On R A (n+1)) (e : bd x = bd y) : ∃ w ∈ On R A (n+2), bd w = x - y :=
  h ⟨Submodule.sub_mem _ hx hy,by change bd _ = 0; rw [bd_sub,e,sub_self]⟩

/-- A cycle cut twice: across `U ∪ V`, and then across `U ∩ V = S ∪ T`. -/
structure Tower (R : Type*) [CommRing R] (U V S T : Set X) (n : ℕ) (p q : Ch R (n+2) X)
    (u v : Ch R (n+1) X) : Prop where
  p_on : p ∈ On R U (n+2)
  q_on : q ∈ On R V (n+2)
  u_on : u ∈ On R S (n+1)
  v_on : v ∈ On R T (n+1)
  bd_p : bd p = u - v
  bd_q : bd q = u - v
  same : bd u = bd v

lemma descend (hU : IsOpen U) (hV : IsOpen V) (hS : IsOpen S) (hT : IsOpen T) (e : U ∩ V = S ∪ T)
    {c : Ch R (n+2) X} (hc : c ∈ Cyc R (U ∪ V) (n+2)) : ∃ p q u v, Tower R U V S T n p q u v ∧
      bd u ∈ Cyc R (S ∩ T) n ∧ c - (p - q) ∈ Bounds R (U ∪ V) (n+2) := by
  obtain ⟨p,hp,q,hq,same,cy,k⟩ := parts hU hV hc
  rw [e] at cy
  obtain ⟨u,hu,v,hv,same',cy',w,hw,l⟩ := parts hS hT cy
  have hw' : w ∈ On R U (n+2) ⊓ On R V (n+2) := by rw [← on_inter,e]; exact hw
  refine ⟨p-w,q-w,u,v,⟨Submodule.sub_mem _ hp hw'.1,Submodule.sub_mem _ hq hw'.2,hu,hv,?_,?_,same'⟩,
    cy',by rwa [sub_sub_sub_cancel_right]⟩
  · rw [bd_sub,l]; abel
  · rw [bd_sub,l,same]; abel

lemma ascend (e : U ∩ V = S ∪ T) (cS : Clear R S n) (cT : Clear R T n) (cU : Clear R U (n+1))
    (cV : Clear R V (n+1)) {z : Ch R n X} (hz : z ∈ Cyc R (S ∩ T) n) :
    ∃ p q u v, Tower R U V S T n p q u v ∧ bd u = z := by
  obtain ⟨u,hu,eu⟩ := cS (cyc_mono inter_subset_left hz)
  obtain ⟨v,hv,ev⟩ := cT (cyc_mono inter_subset_right hz)
  have cy : u - v ∈ Cyc R (U ∩ V) (n+1) := e ▸ ⟨Submodule.sub_mem _ (on_mono subset_union_left hu)
    (on_mono subset_union_right hv),by change bd _ = 0; rw [bd_sub,eu,ev,sub_self]⟩
  obtain ⟨p,hp,ep⟩ := cU (cyc_mono inter_subset_left cy)
  obtain ⟨q,hq,eq⟩ := cV (cyc_mono inter_subset_right cy)
  exact ⟨p,q,u,v,⟨hp,hq,hu,hv,ep,eq,eu.trans ev.symm⟩,eu⟩
end Steps

/-- Complements of the pieces of a band. The halves D, D' meet in the cross cuts A, B. The rim is made
of the arcs F (over E, E') and F' (over G, G'), which meet in the points Q, Q' of B; P and P' lie on A. -/
structure Layout (R : Type*) [CommRing R] (D D' A B E E' G G' F F' P P' Q Q' : Set X) : Prop where
  openD : IsOpen D ∧ IsOpen D'
  openA : IsOpen A ∧ IsOpen B
  openF : IsOpen F ∧ IsOpen F'
  openQ : IsOpen Q ∧ IsOpen Q'
  clearD : Acyclic R D ∧ Acyclic R D'
  clearA : Acyclic R A ∧ Acyclic R B
  clearE : Acyclic R E ∧ Acyclic R E'
  clearG : Acyclic R G ∧ Acyclic R G'
  clearF : Acyclic R F ∧ Acyclic R F'
  clearP : Acyclic R P ∧ Acyclic R P'
  clearQ : Acyclic R Q ∧ Acyclic R Q'
  cut : B ∩ A = D ∪ D'
  apart : B ∪ A = univ
  ends : Q ∩ Q' = F ∪ F'
  two : Q ∪ Q' = univ
  rim : D ∩ D' ⊆ F ∧ D ∩ D' ⊆ F'
  onE : D ⊆ E ∧ F ⊆ E
  onE' : D' ⊆ E' ∧ F ⊆ E'
  onG : D ⊆ G ∧ F' ⊆ G
  onG' : D' ⊆ G' ∧ F' ⊆ G'
  atP : E ⊆ P ∧ E' ⊆ P ∧ A ⊆ P
  atP' : G ⊆ P' ∧ G' ⊆ P' ∧ A ⊆ P'
  atQ : E ⊆ Q ∧ G' ⊆ Q ∧ B ⊆ Q
  atQ' : G ⊆ Q' ∧ E' ⊆ Q' ∧ B ⊆ Q'

namespace Layout
variable {D D' A B E E' G G' F F' P P' Q Q' : Set X} (L : Layout R D D' A B E E' G G' F F' P P' Q Q')
include L

lemma twice {b a p₀ q₀ : Ch R 3 X} {u v u₀ v₀ : Ch R 2 X} (s : Tower R B A D D' 1 b a u v)
    (r : Tower R Q Q' F F' 1 p₀ q₀ u₀ v₀) (h : (b - a) - (p₀ - q₀) ∈ Bounds R univ 3) :
    bd u - (2:R) • bd u₀ ∈ Bounds R (F ∩ F') 1 := by
  have hz : bd u ∈ Cyc R (D ∩ D') 1 := bd_cyc (by
    rw [on_inter]; exact ⟨bd_on s.u_on,s.same ▸ bd_on s.v_on⟩)
  obtain ⟨u₁,hu₁,eu⟩ := L.clearF.1 1 (cyc_mono L.rim.1 hz)
  obtain ⟨v₁,hv₁,ev⟩ := L.clearF.2 1 (cyc_mono L.rim.2 hz)
  obtain ⟨e1,h1,k1⟩ := fill (L.clearE.1 2) (on_mono L.onE.1 s.u_on) (on_mono L.onE.2 hu₁) eu.symm
  obtain ⟨e2,h2,k2⟩ := fill (L.clearE.2 2) (on_mono L.onE'.1 s.v_on) (on_mono L.onE'.2 hu₁)
    (s.same.symm.trans eu.symm)
  obtain ⟨e3,h3,k3⟩ := fill (L.clearG.1 2) (on_mono L.onG.1 s.u_on) (on_mono L.onG.2 hv₁) ev.symm
  obtain ⟨e4,h4,k4⟩ := fill (L.clearG.2 2) (on_mono L.onG'.1 s.v_on) (on_mono L.onG'.2 hv₁)
    (s.same.symm.trans ev.symm)
  obtain ⟨x,_,hx⟩ := fill (L.clearP.1 3) (on_mono L.atP.2.2 s.q_on)
    (Submodule.sub_mem _ (on_mono L.atP.1 h1) (on_mono L.atP.2.1 h2))
    (by rw [s.bd_q,bd_sub,k1,k2]; abel)
  obtain ⟨x',_,hx'⟩ := fill (L.clearP.2 3) (on_mono L.atP'.2.2 s.q_on)
    (Submodule.sub_mem _ (on_mono L.atP'.1 h3) (on_mono L.atP'.2.1 h4))
    (by rw [s.bd_q,bd_sub,k3,k4]; abel)
  obtain ⟨y,_,hy⟩ := h
  have hp : e4 - e1 + b - (2:R) • p₀ ∈ On R Q 3 := Submodule.sub_mem _ (Submodule.add_mem _
    (Submodule.sub_mem _ (on_mono L.atQ.2.1 h4) (on_mono L.atQ.1 h1)) (on_mono L.atQ.2.2 s.p_on))
    (Submodule.smul_mem _ _ r.p_on)
  have hq : e3 - e2 - b - (2:R) • q₀ ∈ On R Q' 3 := Submodule.sub_mem _ (Submodule.sub_mem _
    (Submodule.sub_mem _ (on_mono L.atQ'.1 h3) (on_mono L.atQ'.2.1 h2)) (on_mono L.atQ'.2.2 s.p_on))
    (Submodule.smul_mem _ _ r.q_on)
  have bp : bd (e4 - e1 + b - (2:R) • p₀) = (u₁ - (2:R) • u₀) - (v₁ - (2:R) • v₀) := by
    rw [bd_sub,bd_add,bd_sub,bd_smul,k4,k1,s.bd_p,r.bd_p,smul_sub]; abel
  have bq : bd (e3 - e2 - b - (2:R) • q₀) = (u₁ - (2:R) • u₀) - (v₁ - (2:R) • v₀) := by
    rw [bd_sub,bd_sub,bd_sub,bd_smul,k3,k2,s.bd_p,r.bd_q,smul_sub]; abel
  have g := glue L.openQ.1 L.openQ.2 hp hq (bp.trans bq.symm) (by
    rw [L.two]
    refine ⟨x + x' + (2:R) • y,by rw [on_univ]; exact Submodule.mem_top,?_⟩
    rw [bd_add,bd_add,bd_smul,hx,hx',hy,smul_sub,smul_sub,smul_sub]
    simp only [two_smul]; abel)
  rw [bp,L.ends] at g
  have k := glue L.openF.1 L.openF.2 (Submodule.sub_mem _ hu₁ (Submodule.smul_mem _ (2:R) r.u_on))
    (Submodule.sub_mem _ hv₁ (Submodule.smul_mem _ (2:R) r.v_on))
    (by rw [bd_sub,bd_sub,bd_smul,bd_smul,eu,ev,r.same]) g
  rwa [bd_sub,bd_smul,eu] at k

theorem halve {z : Ch R 1 X} (hz : z ∈ Cyc R (D ∩ D') 1) :
    ∃ y ∈ Cyc R (F ∩ F') 1, z - (2:R) • y ∈ Bounds R (F ∩ F') 1 := by
  obtain ⟨b,a,u,v,s,rfl⟩ := ascend L.cut (L.clearD.1 1) (L.clearD.2 1) (L.clearA.2 2) (L.clearA.1 2) hz
  obtain ⟨p,q,u₀,v₀,r,cy,h⟩ := descend (c := b - a) L.openQ.1 L.openQ.2 L.openF.1 L.openF.2 L.ends
    ⟨by rw [L.two]; rw [on_univ]; exact Submodule.mem_top,by change bd _ = 0; rw [bd_sub,s.bd_p,s.bd_q,sub_self]⟩
  rw [L.two] at h
  exact ⟨_,cy,L.twice s r h⟩

theorem double {y : Ch R 1 X} (hy : y ∈ Cyc R (F ∩ F') 1) :
    ∃ z ∈ Cyc R (D ∩ D') 1, z - (2:R) • y ∈ Bounds R (F ∩ F') 1 := by
  obtain ⟨p,q,u₀,v₀,r,rfl⟩ := ascend L.ends (L.clearF.1 1) (L.clearF.2 1) (L.clearQ.1 2) (L.clearQ.2 2) hy
  obtain ⟨b,a,u,v,s,cy,h⟩ := descend (c := p - q) L.openA.2 L.openA.1 L.openD.1 L.openD.2 L.cut
    ⟨by rw [L.apart]; rw [on_univ]; exact Submodule.mem_top,by change bd _ = 0; rw [bd_sub,r.bd_p,r.bd_q,sub_self]⟩
  rw [L.apart] at h
  refine ⟨_,cy,L.twice s r ?_⟩
  rw [← neg_sub]; exact Submodule.neg_mem _ h
end Layout

section Images
variable [T2Space X] (point : ∀ p : X, Acyclic R ({p}ᶜ : Set X))
include point

lemma acyclic_arc {f : I → X} (hc : Continuous f) (hi : Function.Injective f) : Acyclic R (range f)ᶜ :=
  acyclic_levels hc hi continuous_id fun t => by
    rw [preimage_id,image_singleton]; exact point _
lemma acyclic_sheet {f : I × I → X} (hc : Continuous f) (hi : Function.Injective f) :
    Acyclic R (range f)ᶜ :=
  acyclic_levels hc hi continuous_fst fun t => by
    have e : f '' (Prod.fst ⁻¹' {t}) = range fun s => f (t,s) := by
      ext x
      constructor
      · rintro ⟨⟨a,s⟩,h,rfl⟩; exact ⟨s,by rw [show a = t from h]⟩
      · rintro ⟨s,rfl⟩; exact ⟨(t,s),rfl,rfl⟩
    rw [e]
    exact acyclic_arc point (hc.comp (by fun_prop)) fun a b h => congrArg Prod.snd (hi h)
end Images

/-- A strip in the space whose ends are joined after a half turn. -/
structure Strip (b : I × I → X) : Prop where
  cont : Continuous b
  seam : ∀ s, b (1,s) = b (0,σ s)
  fiber : ∀ p q, b p = b q → p = q ∨ (p.1 = 0 ∧ q.1 = 1 ∨ p.1 = 1 ∧ q.1 = 0) ∧ q.2 = σ p.2

def lo (t : I) : I := ⟨t.1/2,by constructor <;> linarith [t.2.1,t.2.2]⟩
def hi (t : I) : I := ⟨(1+t.1)/2,by constructor <;> linarith [t.2.1,t.2.2]⟩
lemma lo_cont : Continuous lo := (by fun_prop : Continuous fun t : I => t.1/2).subtype_mk _
lemma hi_cont : Continuous hi := (by fun_prop : Continuous fun t : I => (1+t.1)/2).subtype_mk _
lemma lo_range : range lo = {t | t.1 ≤ 1/2} := by
  ext t
  constructor
  · rintro ⟨s,rfl⟩; change s.1/2 ≤ 1/2; linarith [s.2.2]
  · intro h
    exact ⟨⟨2*t.1,by linarith [t.2.1],by linarith [show t.1 ≤ 1/2 from h]⟩,Subtype.ext (by change 2*t.1/2 = _; ring)⟩
lemma hi_range : range hi = {t | 1/2 ≤ t.1} := by
  ext t
  constructor
  · rintro ⟨s,rfl⟩; change 1/2 ≤ (1+s.1)/2; linarith [s.2.1]
  · intro h
    exact ⟨⟨2*t.1-1,by linarith [show 1/2 ≤ t.1 from h],by linarith [t.2.2]⟩,
      Subtype.ext (by change (1+(2*t.1-1))/2 = _; ring)⟩
lemma lo_inj : Function.Injective lo := fun s t h => Subtype.ext (by
  have : s.1/2 = t.1/2 := congrArg Subtype.val h
  linarith)
lemma hi_inj : Function.Injective hi := fun s t h => Subtype.ext (by
  have : (1+s.1)/2 = (1+t.1)/2 := congrArg Subtype.val h
  linarith)
def mid : I := ⟨1/2,by norm_num,by norm_num⟩

namespace Strip
variable [T2Space X] {b : I × I → X} (h : Strip b)
include h

omit [T2Space X] in
lemma inj_lo {p q : I × I} (hp : p.1.1 ≤ 1/2) (hq : q.1.1 ≤ 1/2) (e : b p = b q) : p = q := by
  rcases h.fiber p q e with e | ⟨⟨_,k⟩ | ⟨k,_⟩,_⟩
  · exact e
  · rw [k] at hq; norm_num at hq
  · rw [k] at hp; norm_num at hp
omit [T2Space X] in
lemma inj_hi {p q : I × I} (hp : 1/2 ≤ p.1.1) (hq : 1/2 ≤ q.1.1) (e : b p = b q) : p = q := by
  rcases h.fiber p q e with e | ⟨⟨k,_⟩ | ⟨_,k⟩,_⟩
  · exact e
  · rw [k] at hp; norm_num at hp
  · rw [k] at hq; norm_num at hq
omit [T2Space X] in
lemma inj_row {s t t' : I} (hs : s ≠ σ s) (e : b (t,s) = b (t',s)) : t = t' := by
  rcases h.fiber _ _ e with e | ⟨_,k⟩
  · exact congrArg Prod.fst e
  · exact absurd k hs

/-- The pieces of a strip in a space where points, hence cells, have acyclic complements. -/
theorem layout (point : ∀ p : X, Acyclic R ({p}ᶜ : Set X)) :
    Layout R (b '' {p | p.1.1 ≤ 1/2})ᶜ (b '' {p | 1/2 ≤ p.1.1})ᶜ (b '' {p | p.1 = mid})ᶜ
      (b '' {p | p.1 = 0})ᶜ (b '' {p | p.1.1 ≤ 1/2 ∧ p.2 = 1})ᶜ (b '' {p | 1/2 ≤ p.1.1 ∧ p.2 = 1})ᶜ
      (b '' {p | p.1.1 ≤ 1/2 ∧ p.2 = 0})ᶜ (b '' {p | 1/2 ≤ p.1.1 ∧ p.2 = 0})ᶜ
      (b '' {p | p.2 = 1})ᶜ (b '' {p | p.2 = 0})ᶜ (b '' {(mid,1)})ᶜ (b '' {(mid,0)})ᶜ
      (b '' {(0,1)})ᶜ (b '' {(0,0)})ᶜ := by
  have op {S : Set (I × I)} (hS : IsClosed S) : IsOpen (b '' S)ᶜ :=
    (hS.isCompact.image h.cont).isClosed.isOpen_compl
  have pt (p : I × I) : Acyclic R (b '' {p})ᶜ := by rw [image_singleton]; exact point _
  have arc {S : Set (I × I)} (f : I → I × I) (hf : Continuous f) (e : range f = S)
      (i : Function.Injective (b ∘ f)) : Acyclic R (b '' S)ᶜ := by
    rw [← e,← range_comp]; exact acyclic_arc point (h.cont.comp hf) i
  have sheet {S : Set (I × I)} (f : I × I → I × I) (hf : Continuous f) (e : range f = S)
      (i : Function.Injective (b ∘ f)) : Acyclic R (b '' S)ᶜ := by
    rw [← e,← range_comp]; exact acyclic_sheet point (h.cont.comp hf) i
  have loLe (t : I) : (lo t).1 ≤ 1/2 := lo_range.le (mem_range_self t)
  have hiGe (t : I) : 1/2 ≤ (hi t).1 := hi_range.le (mem_range_self t)
  have row {s : I} {g : I → I} {C : Set I} (e : range g = C) :
      range (fun t => (g t,s)) = {p | p.1 ∈ C ∧ p.2 = s} := by
    ext ⟨t,r⟩
    rw [← e]
    constructor
    · rintro ⟨u,k⟩; cases k; exact ⟨⟨u,rfl⟩,rfl⟩
    · rintro ⟨⟨u,rfl⟩,rfl⟩; exact ⟨u,rfl⟩
  have col (t : I) : range (fun s : I => (t,s)) = {p | p.1 = t} := by
    ext ⟨u,r⟩
    constructor
    · rintro ⟨s,k⟩; cases k; rfl
    · rintro rfl; exact ⟨r,rfl⟩
  have full (s : I) : range (fun t : I => (t,s)) = {p | p.2 = s} := by
    ext ⟨u,r⟩
    constructor
    · rintro ⟨s,k⟩; cases k; rfl
    · rintro rfl; exact ⟨u,rfl⟩
  have tall {g : I → I} {C : Set I} (e : range g = C) :
      range (fun p : I × I => (g p.1,p.2)) = {p | p.1 ∈ C} := by
    ext ⟨t,r⟩
    rw [← e]
    constructor
    · rintro ⟨u,k⟩; cases k; exact ⟨_,rfl⟩
    · rintro ⟨u,rfl⟩; exact ⟨(u,r),rfl⟩
  have h0 : (0 : I) ≠ σ 0 := by simp
  have h1 : (1 : I) ≠ σ 1 := by simp
  have mono {S T : Set (I × I)} (k : S ⊆ T) : (b '' T)ᶜ ⊆ (b '' S)ᶜ := compl_subset_compl.mpr (image_mono k)
  have one {p : I × I} {S : Set (I × I)} (k : p ∈ S) : (b '' S)ᶜ ⊆ (b '' {p})ᶜ :=
    mono (singleton_subset_iff.mpr k)
  have s0 : b (1,0) = b (0,1) := by rw [h.seam,symm_zero]
  have s1 : b (1,1) = b (0,0) := by rw [h.seam,symm_one]
  have cF : Continuous fun p : I × I => p.1.1 := by fun_prop
  refine ⟨⟨op (isClosed_le cF continuous_const),op (isClosed_le continuous_const cF)⟩,
    ⟨op (isClosed_eq continuous_fst continuous_const),op (isClosed_eq continuous_fst continuous_const)⟩,
    ⟨op (isClosed_eq continuous_snd continuous_const),op (isClosed_eq continuous_snd continuous_const)⟩,
    ⟨op isClosed_singleton,op isClosed_singleton⟩,
    ⟨sheet _ (by have := lo_cont; fun_prop) (tall lo_range) ?_,
      sheet _ (by have := hi_cont; fun_prop) (tall hi_range) ?_⟩,
    ⟨arc _ (by fun_prop) (col mid) ?_,arc _ (by fun_prop) (col 0) ?_⟩,
    ⟨arc _ (by have := lo_cont; fun_prop) (row lo_range) ?_,
      arc _ (by have := hi_cont; fun_prop) (row hi_range) ?_⟩,
    ⟨arc _ (by have := lo_cont; fun_prop) (row lo_range) ?_,
      arc _ (by have := hi_cont; fun_prop) (row hi_range) ?_⟩,
    ⟨arc _ (by fun_prop) (full 1) ?_,arc _ (by fun_prop) (full 0) ?_⟩,
    ⟨pt _,pt _⟩,⟨pt _,pt _⟩,?_,?_,?_,?_,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_,?_⟩,
    ⟨?_,?_,?_⟩,⟨?_,?_,?_⟩,⟨?_,?_,?_⟩⟩
  · intro p q e
    have k : (lo p.1,p.2) = (lo q.1,q.2) := h.inj_lo (loLe p.1) (loLe q.1) e
    exact Prod.ext (lo_inj ((Prod.mk.inj k).1)) ((Prod.mk.inj k).2)
  · intro p q e
    have k : (hi p.1,p.2) = (hi q.1,q.2) := h.inj_hi (hiGe p.1) (hiGe q.1) e
    exact Prod.ext (hi_inj ((Prod.mk.inj k).1)) ((Prod.mk.inj k).2)
  · intro p q e
    exact congrArg Prod.snd (h.inj_lo (p := (mid,p)) (q := (mid,q)) le_rfl le_rfl e)
  · intro p q e
    exact congrArg Prod.snd (h.inj_lo (p := (0,p)) (q := (0,q)) (by norm_num) (by norm_num) e)
  · exact fun p q e => lo_inj (h.inj_row h1 e)
  · exact fun p q e => hi_inj (h.inj_row h1 e)
  · exact fun p q e => lo_inj (h.inj_row h0 e)
  · exact fun p q e => hi_inj (h.inj_row h0 e)
  · exact fun p q e => h.inj_row h1 e
  · exact fun p q e => h.inj_row h0 e
  · rw [← compl_union,← compl_inter]
    congr 1
    ext x
    constructor
    · rintro (⟨⟨t,s⟩,k,rfl⟩ | ⟨⟨t,s⟩,k,rfl⟩)
      · obtain rfl : t = 0 := k
        exact ⟨⟨_,by change (0:ℝ) ≤ 1/2; norm_num,rfl⟩,(1,σ s),by change (1:ℝ)/2 ≤ 1; norm_num,
          by rw [h.seam,symm_symm]⟩
      · obtain rfl : t = mid := k
        exact ⟨⟨_,le_refl (1/2 : ℝ),rfl⟩,_,le_refl (1/2 : ℝ),rfl⟩
    · rintro ⟨⟨p,hp,rfl⟩,q,hq,e⟩
      rcases h.fiber q p e with rfl | ⟨⟨k,_⟩ | ⟨_,k⟩,_⟩
      · exact Or.inr ⟨q,Subtype.ext (le_antisymm hp hq),rfl⟩
      · rw [mem_setOf_eq,k] at hq; norm_num at hq
      · exact Or.inl ⟨p,k,rfl⟩
  · rw [← compl_inter,← compl_empty,compl_inj_iff,← disjoint_iff_inter_eq_empty,disjoint_left]
    rintro _ ⟨p,hp,rfl⟩ ⟨q,hq,e⟩
    have hp : p.1 = 0 := hp
    have hq : q.1 = mid := hq
    have k := congrArg Prod.fst (h.inj_lo (by rw [hq]; exact le_rfl) (by rw [hp]; norm_num) e)
    rw [hp,hq] at k
    exact absurd (congrArg Subtype.val k) (by change (1/2:ℝ) ≠ 0; norm_num)
  · rw [← compl_union,← compl_inter]
    congr 1
    ext x
    rw [image_singleton,image_singleton]
    constructor
    · rintro (rfl | rfl)
      · exact ⟨⟨_,rfl,rfl⟩,(1,0),rfl,s0⟩
      · exact ⟨⟨(1,1),rfl,s1⟩,_,rfl,rfl⟩
    · rintro ⟨⟨⟨t,s⟩,hp,rfl⟩,⟨t',s'⟩,hq,e⟩
      obtain rfl : s = 1 := hp
      obtain rfl : s' = 0 := hq
      rcases h.fiber _ _ e with k | ⟨⟨_,k⟩ | ⟨_,k⟩,_⟩
      · exact absurd (congrArg Prod.snd k) (by simp)
      · obtain rfl : t = 1 := k
        exact Or.inr s1
      · obtain rfl : t = 0 := k
        exact Or.inl rfl
  · rw [← compl_inter,image_singleton,image_singleton,singleton_inter_eq_empty.mpr,compl_empty]
    intro e
    exact absurd (congrArg Prod.snd (h.inj_lo (by norm_num) (by norm_num) (mem_singleton_iff.mp e))) (by simp)
  · rw [← compl_union,← image_union]
    exact mono fun p _ => (le_total p.1.1 (1/2)).imp id id
  · rw [← compl_union,← image_union]
    exact mono fun p _ => (le_total p.1.1 (1/2)).imp id id
  · exact mono fun p hp => hp.1
  · exact mono fun p hp => hp.2
  · exact mono fun p hp => hp.1
  · exact mono fun p hp => hp.2
  · exact mono fun p hp => hp.1
  · exact mono fun p hp => hp.2
  · exact mono fun p hp => hp.1
  · exact mono fun p hp => hp.2
  · exact one ⟨le_refl (1/2:ℝ),rfl⟩
  · exact one ⟨le_refl (1/2:ℝ),rfl⟩
  · exact one rfl
  · exact one ⟨le_refl (1/2:ℝ),rfl⟩
  · exact one ⟨le_refl (1/2:ℝ),rfl⟩
  · exact one rfl
  · exact one ⟨by norm_num,rfl⟩
  · rw [image_singleton,← s0,← image_singleton]
    exact one ⟨by norm_num,rfl⟩
  · exact one rfl
  · exact one ⟨by norm_num,rfl⟩
  · rw [image_singleton,← s1,← image_singleton]
    exact one ⟨by norm_num,rfl⟩
  · exact one rfl
end Strip

end
end Kinsey.TopologyOfSurfaces.Chapter10.Removal
