import Kinsey.TopologyOfSurfaces.Chapter08.Cylinder
import Kinsey.TopologyOfSurfaces.Chapter08.Subdivision

namespace Kinsey.TopologyOfSurfaces.Chapter08
open Chapter06 Chapter07 Set
open scoped Classical
noncomputable section

namespace Carrier
variable {V W X Y : Type} {K : Supports V X} {L : Supports W Y}
  (A : Carrier K L) (seed : V → W)

def send : ℕ → Op V W
  | 0 => push seed
  | n+1 => varying fun s => (A.op s).comp ((send n).comp (diff V))

lemma sendStep (n) :
    (∀ t : List V, t.length = n → Fits K (letters t) →
      A.send seed n (word t) ∈ block (A.holds (letters t)) n) ∧
    ∀ z ∈ block (Fits K) n,
      diff W (A.send seed n z) = A.send seed (n-1) (diff V z) := by
  induction n with
  | zero =>
    constructor
    · intro t ht hs
      obtain rfl := List.length_eq_zero_iff.mp ht
      rw [send,pushWord]
      exact inBlock rfl (show A.holds (letters []) (letters ([] : List W)) by
        simpa [letters] using A.base hs)
    · exact fun z _ => LinearMap.congr_fun (p160_l09 seed) z
  | succ n ih =>
    have main (t : List V) (ht : t.length = n+1) (hs : Fits K (letters t)) :
        A.send seed (n+1) (word t) ∈ block (A.holds (letters t)) (n+1) ∧
        diff W (A.send seed (n+1) (word t)) = A.send seed n (diff V (word t)) := by
      rw [send,varyingWord,LinearMap.comp_apply,LinearMap.comp_apply]
      apply A.step hs (nonempty ht)
      · apply onOmissions
        exact fun u hu he => A.enlarge he _ (ih.1 u (by omega) (smaller he hs))
      · rw [ih.2 _ (faceDiff (inBlock ht hs)),diff_sq,map_zero]
    refine ⟨fun t ht hs => (main t ht hs).1,fun z hz =>
      eqWords hz ((diff W).comp (A.send seed (n+1))) ((A.send seed n).comp (diff V))
        (fun t ht hs => (main t ht hs).2)⟩

def subdivision : Morph K L where
  m := A.send seed
  empty := pushWord seed []
  closed n _ hz := viaWords hz (A.send seed n)
    (fun t ht hs => A.inside hs _ ((A.sendStep seed n).1 t ht hs))
  comm n _ hz := (A.sendStep seed (n+1)).2 _ hz

lemma subdivides : A.carries (A.subdivision seed) :=
  fun t ht => (A.sendStep seed _).1 t rfl ht

end Carrier

def selfCarrier {V X : Type} (K : Supports V X) : Carrier K K where
  holds s t := t ⊆ s
  mono h k := k.trans h
  valid h k := Carrier.smaller k h
  base := fun _ => empty_subset _
  apex := by
    rintro s _ ⟨v,hv⟩
    exact ⟨v,fun _ h => insert_subset hv h⟩

namespace Frame
variable {X : Type} [TopologicalSpace X] {K : Frame X}

def underlying (t : Set K.Tile) : Set K.V := {v | ∃ r ∈ t, v ∈ r.val}

lemma underlying_mono {s t : Set K.Tile} (h : s ⊆ t) :
    underlying s ⊆ underlying t :=
  fun _ ⟨r,hr,hv⟩ => ⟨r,h hr,hv⟩

def FlagUnder (K : Frame X) (s : Set K.V) (t : Set K.Tile) :=
  underlying t ⊆ s ∧ ∀ r ∈ t, ∀ u ∈ t, r.val ⊆ u.val ∨ u.val ⊆ r.val

lemma flagFits {s : Set K.V} {t : Set K.Tile} (hs : Fits K.support s)
    (h : K.FlagUnder s t) : Fits K.sd.support t := by
  obtain ⟨x,hx⟩ := hs
  rcases t.eq_empty_or_nonempty with e|hn
  · exact ⟨x,by rw [e]; exact empty_subset _⟩
  obtain ⟨y,hy⟩ := K.realizeFlag x t.toFinset (by simpa using hn)
    (fun r hr _ hv => hx (h.1 ⟨r,by simpa using hr,hv⟩))
    (fun r hr u hu => h.2 r (by simpa using hr) u (by simpa using hu))
  refine ⟨y,?_⟩
  intro r hr
  change r ∈ K.sd.active y
  rw [hy]
  exact Set.mem_toFinset.mpr hr

def flags (K : Frame X) : Carrier K.support K.sd.support where
  holds := K.FlagUnder
  mono h a := ⟨a.1.trans h,a.2⟩
  valid := flagFits
  base := by
    intro s _
    constructor
    · rintro v ⟨r,hr,_⟩
      exact False.elim hr
    · intro r hr
      exact False.elim hr
  apex := by
    rintro s ⟨x,hx⟩ hn
    obtain ⟨y,hy⟩ := K.support.lower x s hx hn
    let r : K.Tile := ⟨K.active y,y,rfl⟩
    have er : (r.val : Set K.V) = s := hy
    refine ⟨r,fun t ht => ⟨?_,?_⟩⟩
    · rintro v ⟨u,hu,hv⟩
      rcases hu with hu|hu
      · rw [← er,← hu]
        exact hv
      · exact ht.1 ⟨u,hu,hv⟩
    · have below (u : K.Tile) (hu : u ∈ t) : u.val ⊆ r.val := by
        intro v hv
        change v ∈ (r.val : Set K.V)
        rw [er]
        exact ht.1 ⟨u,hu,hv⟩
      intro u hu v hv
      rcases hu with hu|hu <;> rcases hv with hv|hv
      · rw [hu,hv]; exact .inl (Finset.Subset.refl _)
      · rw [hu]; exact .inr (below _ hv)
      · rw [hv]; exact .inl (below _ hu)
      · exact ht.2 _ hu _ hv

lemma original {t : Set K.Tile} (h : Fits K.sd.support t) :
    Fits K.support (underlying t) := by
  obtain ⟨x,hx⟩ := h
  exact ⟨x,fun v ⟨s,hs,hv⟩ => oldFace (K := K) (s := s) (x := x) (hx hs) hv⟩

def compositeFlags (K : Frame X) : Carrier K.sd.support K.sd.support where
  holds s t := K.FlagUnder (underlying s) t
  mono h a := K.flags.mono (underlying_mono h) a
  valid h := K.flags.valid (original h)
  base h := K.flags.base (original h)
  apex := by
    rintro s h ⟨u,hu⟩
    obtain ⟨v,hv⟩ := tile_live u
    exact K.flags.apex _ (original h) ⟨v,u,hu,hv⟩

def seed (K : Frame X) (v : K.V) : K.Tile := ⟨{v},K.singleton v⟩
def subdivide (K : Frame X) := K.flags.subdivision K.seed
def project (K : Frame X) := Morph.vertex K.projection.2.1

lemma lettersMap {V W : Type} (f : V → W) (t : List V) :
    letters (t.map f) = f '' letters t := by ext; simp [letters,List.mem_map]

lemma contained (t : Set K.Tile) : K.select '' t ⊆ underlying t := by
  rintro _ ⟨s,hs,rfl⟩
  exact ⟨s,hs,selects s⟩

lemma leftChain (K : Frame X) :
    ChainHomotopic (K.subdivide.thenMap K.project).action (Morph.identity K.support).action := by
  apply (selfCarrier K.support).homotopy
  · intro t ht
    change push K.select (K.subdivide.m t.length (word t)) ∈ _
    apply viaWords (K.flags.subdivides K.seed t ht) (push K.select)
    intro u hu he
    rw [pushWord]
    apply inBlock (by simpa using hu)
    rw [lettersMap]
    exact (contained _).trans he.1
  · exact fun t _ => inBlock rfl (show letters t ⊆ letters t from Subset.rfl)

lemma rightChain (K : Frame X) :
    ChainHomotopic (K.project.thenMap K.subdivide).action
      (Morph.identity K.sd.support).action := by
  apply K.compositeFlags.homotopy
  · intro t ht
    change K.subdivide.m t.length (push K.select (word t)) ∈ _
    rw [pushWord]
    have e : letters (t.map K.select) ⊆ underlying (letters t) := by
      rw [lettersMap]; exact contained _
    have a := K.flags.subdivides K.seed _ (Carrier.smaller e (original ht))
    rw [List.length_map] at a
    exact K.flags.enlarge e _ a
  · rintro t ⟨x,hx⟩
    apply inBlock rfl
    exact ⟨Subset.rfl,fun s hs u hu =>
      flag (K := K) (s := s) (t := u) (x := x) (hx hs) (hx hu)⟩

end Frame
end
end Kinsey.TopologyOfSurfaces.Chapter08
