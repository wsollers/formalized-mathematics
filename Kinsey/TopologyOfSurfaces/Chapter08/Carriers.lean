import Kinsey.TopologyOfSurfaces.Chapter08.Stars

namespace Kinsey.TopologyOfSurfaces.Chapter08
open Chapter06 Chapter07 Set
open scoped Classical
noncomputable section

variable {V W U X Y Z : Type} {K : Supports V X} {L : Supports W Y} {M : Supports U Z}

def cone (v : V) : Alternating V →ₗ[ℤ] Alternating V :=
  (signs V).mapQ (signs V) (prepend v) (fun _ h => Rel.head v h)

lemma coneWord (v : V) (t : List V) : cone v (word t) = word (v::t) := by
  change (signs V).mkQ (prepend v (atom t)) = _
  rw [prepend,onAtom]; rfl

lemma coneDiff (v : V) (z : Alternating V) :
    diff V (cone v z) = z - cone v (diff V z) := by
  obtain ⟨a,rfl⟩ := (signs V).mkQ_surjective z
  change (signs V).mkQ (((deletion V).comp (prepend v)) a) =
    (signs V).mkQ a - (signs V).mkQ (prepend v (deletion V a))
  rw [coneIdentity,LinearMap.sub_apply,LinearMap.id_apply,
    LinearMap.comp_apply,map_sub]

def letters (t : List V) : Set V := {v | v ∈ t}
lemma lettersCons (v : V) (t : List V) : letters (v::t) = insert v (letters t) := by
  ext; simp [letters]

abbrev Op (V W : Type) := Alternating V →ₗ[ℤ] Alternating W

def varyingRaw (A : Set V → Op V W) :=
  definition_6_7 (fun t : List V => A (letters t) (word t))

/-- A linear operation may depend on the unordered support of its input
generator. In particular a different cone point may be used on each face. -/
lemma varyingRel (A : Set V → Op V W) {c : Chain (List V)} (h : Rel V c) :
    varyingRaw A c = 0 := by
  induction h generalizing A with
  | zero => exact map_zero _
  | plus _ _ a b => rw [map_add,a,b,add_zero]
  | scale scalar _ ih =>
    rw [map_smul,ih]
    exact smul_zero scalar
  | head v _ ih =>
    have e : (varyingRaw A).comp (prepend v) =
        varyingRaw (fun s => (A (insert v s)).comp (cone v)) := by
      apply cells_ext
      intro t
      simp [varyingRaw,prepend,coneWord,lettersCons]
    rw [← LinearMap.comp_apply,e]; exact ih _
  | repeated v t =>
    rw [varyingRaw,onAtom,p160_l02 _ (by simp),map_zero]
  | flip v w t =>
    have z : word (v::w::t) + word (w::v::t) = 0 := by
      rw [word,word,← map_add]
      exact (Submodule.Quotient.mk_eq_zero _).mpr (Rel.flip _ _ _)
    rw [map_add,varyingRaw,onAtom,onAtom,
      show letters (v::w::t) = letters (w::v::t) by
        ext; simp [letters,or_left_comm],← map_add,z,map_zero]

def varying (A : Set V → Op V W) : Op V W :=
  (signs V).liftQ (varyingRaw A) (fun _ h => varyingRel A h)

lemma varyingWord (A : Set V → Op V W) (t : List V) :
    varying A (word t) = A (letters t) (word t) := by
  change varyingRaw A (atom t) = _
  rw [varyingRaw,onAtom]

def Fits (K : Supports V X) (s : Set V) := ∃ x, s ⊆ K.face x

def block (B : Set V → Prop) (n : ℕ) := Submodule.span ℤ
  {z | ∃ t : List V, t.length = n ∧ B (letters t) ∧ z = word t}

lemma inBlock {B : Set V → Prop} {t : List V} {n} (hl : t.length = n)
    (h : B (letters t)) : word t ∈ block B n :=
  Submodule.subset_span ⟨t,hl,h,rfl⟩

lemma viaWords {B : Set V → Prop} {n} {z : Alternating V} (hz : z ∈ block B n)
    (f : Op V W) {N : Submodule ℤ (Alternating W)}
    (h : ∀ t : List V, t.length = n → B (letters t) → f (word t) ∈ N) : f z ∈ N := by
  have sub : block B n ≤ N.comap f := by
    apply Submodule.span_le.mpr
    rintro _ ⟨t,ht,hs,rfl⟩
    exact h t ht hs
  exact sub hz

lemma eqWords {B : Set V → Prop} {n} {z : Alternating V} (hz : z ∈ block B n)
    (f g : Op V W)
    (h : ∀ t : List V, t.length = n → B (letters t) → f (word t) = g (word t)) : f z = g z := by
  have e : (f-g) z ∈ (⊥ : Submodule ℤ (Alternating W)) :=
    viaWords hz (f-g) (fun t ht hs => by simp [h t ht hs])
  simpa [sub_eq_zero] using e

lemma onOmissions (t : List V) (f : Op V W) {N : Submodule ℤ (Alternating W)}
    (h : ∀ u : List V, u.length+1 = t.length → letters u ⊆ letters t → f (word u) ∈ N) :
    f (diff V (word t)) ∈ N := by
  change f ((signs V).mkQ (deletion V (atom t))) ∈ N
  rw [deletion,onAtom]
  exact omit_mem N t (f.comp (signs V).mkQ) (fun u hu hsub => h u hu (fun i hi => hsub i hi))

lemma faceDiff {n} {z : Alternating V} (h : z ∈ block (Fits K) (n+1)) :
    diff V z ∈ block (Fits K) n := by
  apply viaWords h (diff V)
  rintro t ht ⟨x,hx⟩
  apply onOmissions t LinearMap.id
  exact fun u hu he => inBlock (by omega) (show Fits K _ from ⟨x,he.trans hx⟩)

lemma supported_eq (K : Supports V X) (k : ℕ) :
    supported K k = block (Fits K) (k+1) := by
  unfold supported block Fits letters
  simp only [Set.subset_def,Set.mem_setOf_eq]

/-- Auxiliary grading by word length, with the empty word in length zero.
The actual homology below has no outgoing map on vertices. -/
structure Morph (K : Supports V X) (L : Supports W Y) where
  m : ℕ → Op V W
  empty : m 0 (word []) = word []
  closed : ∀ n z, z ∈ block (Fits K) n → m n z ∈ block (Fits L) n
  comm : ∀ n z, z ∈ block (Fits K) (n+1) → diff W (m (n+1) z) = m n (diff V z)

namespace Morph

def vertex {f : V → W} (h : OnFaces K L f) : Morph K L where
  m _ := push f
  empty := pushWord f []
  closed := by
    intro n z hz
    apply viaWords hz (push f)
    rintro t ht ⟨x,hx⟩
    obtain ⟨y,hy⟩ := h x
    rw [pushWord]
    apply inBlock (by simpa using ht)
    refine ⟨y,?_⟩
    intro w hw
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hw
    rw [hy]
    exact mem_image_of_mem f (hx hv)
  comm _ z _ := LinearMap.congr_fun (p160_l09 f) z

def identity (K : Supports V X) : Morph K K where
  m _ := LinearMap.id
  empty := rfl
  closed _ _ h := h
  comm _ _ _ := rfl

def thenMap (a : Morph K L) (b : Morph L M) : Morph K M where
  m n := (b.m n).comp (a.m n)
  empty := by rw [LinearMap.comp_apply,a.empty,b.empty]
  closed n z h := b.closed n _ (a.closed n z h)
  comm n z h := by rw [LinearMap.comp_apply,b.comm _ _ (a.closed _ _ h),a.comm n z h]; rfl

variable [TopologicalSpace X] [TopologicalSpace Y]

def restriction (a : Morph K L) (k : ℕ) : (simplices K).C k →ₗ[ℤ] (simplices L).C k :=
  ((a.m (k+1)).comp (supported K k).subtype).codRestrict (supported L k) fun z =>
    (supported_eq L k).ge (a.closed (k+1) z.val ((supported_eq K k).le z.property))

def arrow (a : Morph K L) (k : ℕ) : Arrow ((simplices K).window k) ((simplices L).window k) :=
  Chapter07.System.arrow (S := simplices K) (T := simplices L) a.restriction (by
    intro j z
    have supportedChain := (supported_eq K (j+1)).le (z : supported K (j+1)).property
    exact Subtype.ext (a.comm (j+1) _ supportedChain)) k

end Morph

structure Carrier (K : Supports V X) (L : Supports W Y) where
  holds : Set V → Set W → Prop
  mono : ∀ {s t u}, s ⊆ t → holds s u → holds t u
  valid : ∀ {s t}, Fits K s → holds s t → Fits L t
  base : ∀ {s}, Fits K s → holds s ∅
  apex : ∀ s, Fits K s → s.Nonempty → ∃ w, ∀ t, holds s t → holds s (insert w t)

namespace Carrier
variable (A : Carrier K L)

def op (s : Set V) : Op W W :=
  if h : Fits K s ∧ s.Nonempty then cone (A.apex s h.1 h.2).choose else 0

lemma step {s : Set V} (hs : Fits K s) (hn : s.Nonempty) {n} {z : Alternating W}
    (hz : z ∈ block (A.holds s) n) (dz : diff W z = 0) :
    A.op s z ∈ block (A.holds s) (n+1) ∧ diff W (A.op s z) = z := by
  rw [op,dif_pos (And.intro hs hn)]
  refine ⟨?_,by rw [coneDiff,dz,map_zero,sub_zero]⟩
  apply viaWords hz
  intro t ht h
  rw [coneWord]
  apply inBlock (by simp [ht])
  rw [lettersCons]
  exact (A.apex s hs hn).choose_spec _ h

def carries (a : Morph K L) := ∀ t : List V, Fits K (letters t) →
  a.m t.length (word t) ∈ block (A.holds (letters t)) t.length

lemma enlarge {s t : Set V} (h : s ⊆ t) (n) : block (A.holds s) n ≤ block (A.holds t) n := by
  apply Submodule.span_le.mpr
  rintro _ ⟨u,hu,hb,rfl⟩
  exact inBlock hu (A.mono h hb)

lemma inside {s : Set V} (hs : Fits K s) (n) : block (A.holds s) n ≤ block (Fits L) n := by
  apply Submodule.span_le.mpr
  rintro _ ⟨u,hu,hb,rfl⟩
  exact inBlock hu (A.valid hs hb)

lemma smaller {s t : Set V} (h : s ⊆ t) (ht : Fits K t) : Fits K s :=
  ht.imp fun _ he => h.trans he

lemma nonempty {t : List V} {n} (h : t.length = n+1) : (letters t).Nonempty := by
  cases t with
  | nil => simp at h
  | cons v _ => exact ⟨v,List.mem_cons_self⟩

def bridge (a b : Morph K L) : ℕ → Op V W
  | 0 => 0
  | n+1 => varying (fun s => (A.op s).comp
      (b.m (n+1) - a.m (n+1) - (bridge a b n).comp (diff V)))

lemma bridgeStep (a b : Morph K L) (ha : A.carries a) (hb : A.carries b) (n : ℕ) :
    (∀ t : List V, t.length = n → Fits K (letters t) →
      A.bridge a b n (word t) ∈ block (A.holds (letters t)) (n+1)) ∧
    ∀ z ∈ block (Fits K) n,
      diff W (A.bridge a b n z) + A.bridge a b (n-1) (diff V z) = b.m n z - a.m n z := by
  induction n with
  | zero =>
    refine ⟨fun t _ _ => (block _ _).zero_mem,fun z hz => ?_⟩
    change ((diff W).comp (A.bridge a b 0) + (A.bridge a b 0).comp (diff V)) z =
      (b.m 0 - a.m 0) z
    apply eqWords hz
    intro t ht _
    obtain rfl := List.length_eq_zero_iff.mp ht
    simp [bridge,a.empty,b.empty]
  | succ n ih =>
    have main (t : List V) (ht : t.length = n+1) (hs : Fits K (letters t)) :
        A.bridge a b (n+1) (word t) ∈ block (A.holds (letters t)) (n+1+1) ∧
        diff W (A.bridge a b (n+1) (word t)) =
          b.m (n+1) (word t) - a.m (n+1) (word t) - A.bridge a b n (diff V (word t)) := by
      rw [bridge,varyingWord,LinearMap.comp_apply,LinearMap.sub_apply,
        LinearMap.sub_apply,LinearMap.comp_apply]
      apply A.step hs (nonempty ht)
      · have ca := ha t hs
        have cb := hb t hs
        rw [ht] at ca cb
        apply (block _ _).sub_mem ((block _ _).sub_mem cb ca)
        apply onOmissions
        exact fun u hu he => A.enlarge he _ (ih.1 u (by omega) (smaller he hs))
      · have hw := inBlock ht hs
        have e := ih.2 _ (faceDiff hw)
        rw [diff_sq,map_zero,add_zero] at e
        rw [map_sub,map_sub,b.comm _ _ hw,a.comm _ _ hw,e,sub_self]
    refine ⟨fun t ht hs => (main t ht hs).1,fun z hz => ?_⟩
    change ((diff W).comp (A.bridge a b (n+1)) + (A.bridge a b n).comp (diff V)) z =
      (b.m (n+1) - a.m (n+1)) z
    apply eqWords hz
    intro t ht hs
    simp only [LinearMap.add_apply,LinearMap.sub_apply,LinearMap.comp_apply,
      (main t ht hs).2,sub_add_cancel]

end Carrier
end
end Kinsey.TopologyOfSurfaces.Chapter08
