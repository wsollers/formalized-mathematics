import Kinsey.TopologyOfSurfaces.Chapter07.Alternation
import Mathlib.Data.Set.Card

namespace Kinsey.TopologyOfSurfaces.Chapter07
open Set Chapter06
noncomputable section
variable {V W T X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- Only support data of the realization are used. Vertices label actual
points; every nonempty subset of a support is itself realized. -/
structure Supports (V X : Type) where
  face : X → Set V
  finite : ∀ x, (face x).Finite
  inhabited : ∀ x, (face x).Nonempty
  lower : ∀ x s, s ⊆ face x → s.Nonempty → ∃ y, face y = s
  vertex : V → X
  point : ∀ v, face (vertex v) = {v}
  unique : ∀ x v, face x = {v} → x = vertex v

variable {K : Supports V X} {L : Supports W Y} {M : Supports T Z}

def OnFaces (K : Supports V X) (L : Supports W Y) (f : V → W) :=
  ∀ x, ∃ y, L.face y = f '' K.face x

def p157_l14 (K : Supports V X) (L : Supports W Y) (p : X → Y) (f : V → W) :=
  Continuous p ∧ ∀ x, p '' {z | K.face z = K.face x} = {y | L.face y = f '' K.face x}
abbrev SimplicialBySupports := @p157_l14

def stratum (K : Supports V X) (x : X) := {z | K.face z = K.face x}

structure Realized (K : Supports V X) : Prop where
  compact : ∀ x, IsCompact (closure (stratum K x))
  incidence : ∀ z x, z ∈ closure (stratum K x) ↔ K.face z ⊆ K.face x

theorem p157_l14_cells [T2Space Y] (a : Realized K) (b : Realized L)
    (p : X → Y) (hc : Continuous p) :
    (∀ x, ∃ y, p '' stratum K x = stratum L y ∧ (L.face y).ncard ≤ (K.face x).ncard) ↔
      ∃ f : V → W, p157_l14 K L p f := by
  constructor
  · intro h
    have cells (x) : p '' stratum K x = stratum L (p x) := by
      obtain ⟨y,hy,_⟩ := h x
      have he : L.face (p x) = L.face y := show p x ∈ stratum L y by
        rw [← hy]; exact ⟨x,rfl,rfl⟩
      rw [hy]; simp [stratum,he]
    have faces (x z) (hz : K.face z ⊆ K.face x) : L.face (p z) ⊆ L.face (p x) := by
      apply (b.incidence _ _).mp
      rw [← cells,← image_closure_of_isCompact (a.compact _) hc.continuousOn]
      exact ⟨z,(a.incidence _ _).mpr hz,rfl⟩
    have one (v : V) : ∃ w, L.face (p (K.vertex v)) = {w} := by
      obtain ⟨w,hw⟩ := L.inhabited (p (K.vertex v))
      have hu : stratum K (K.vertex v) = {K.vertex v} :=
        Set.ext fun x => ⟨fun h => K.unique x v (h.trans (K.point v)),fun e => by
          rw [mem_singleton_iff] at e; subst x; rfl⟩
      have he : L.vertex w ∈ closure (stratum L (p (K.vertex v))) :=
        (b.incidence _ _).mpr (by rw [L.point]; exact singleton_subset_iff.mpr hw)
      rw [← cells,hu,image_singleton,isClosed_singleton.closure_eq,mem_singleton_iff] at he
      exact ⟨w,he ▸ L.point w⟩
    choose f hf using one
    refine ⟨f,hc,fun x => ?_⟩
    have eq : L.face (p x) = f '' K.face x := by
      apply Subset.antisymm
      · intro w hw
        have hn : L.vertex w ∈ closure (stratum L (p x)) :=
          (b.incidence _ _).mpr (by rw [L.point]; exact singleton_subset_iff.mpr hw)
        rw [← cells,← image_closure_of_isCompact (a.compact _) hc.continuousOn] at hn
        obtain ⟨z,hz,he⟩ := hn
        obtain ⟨v,hv⟩ := K.inhabited z
        have hs := faces z (K.vertex v) (by rw [K.point]; exact singleton_subset_iff.mpr hv)
        rw [hf,he,L.point] at hs
        exact ⟨v,(a.incidence _ _).mp hz hv,hs (mem_singleton _)⟩
      · rintro _ ⟨v,hv,rfl⟩
        exact faces x (K.vertex v) (by rw [K.point]; exact singleton_subset_iff.mpr hv)
          (by rw [hf]; exact mem_singleton _)
    change p '' stratum K x = _
    rw [cells,stratum,eq]
  · rintro ⟨f,hf⟩ x
    have he : L.face (p x) = f '' K.face x := by
      show p x ∈ {y | L.face y = f '' K.face x}
      rw [← hf.2 x]; exact ⟨x,rfl,rfl⟩
    refine ⟨p x,?_,by rw [he]; exact ncard_image_le (K.finite x)⟩
    simpa only [stratum,he] using hf.2 x
abbrev SimplexImagesFromCellularity := @p157_l14_cells

-- vertex values fix image supports, not the map: Errata Kinsey-019
theorem p157_l15 (p : X → Y) (f : V → W) (h : p157_l14 K L p f) :
    (∀ x, L.face (p x) = f '' K.face x) ∧ (∀ v, p (K.vertex v) = L.vertex (f v)) := by
  have he (x) : L.face (p x) = f '' K.face x := by
    show p x ∈ {y | L.face y = f '' K.face x}
    rw [← h.2 x]
    exact ⟨x,rfl,rfl⟩
  refine ⟨he,fun v => L.unique _ _ ?_⟩
  rw [he,K.point,image_singleton]
abbrev VerticesDetermineSimplexImage := @p157_l15

theorem p157_l16 (x : X) (f : V → W) :
    (f '' K.face x).ncard < (K.face x).ncard ↔ ¬ InjOn f (K.face x) := by
  have le := Set.ncard_image_le (f := f) (K.finite x)
  exact (lt_iff_le_and_ne.trans (and_iff_right le)).trans
    (not_congr (Set.ncard_image_iff (K.finite x)))
abbrev DimensionDropExactlyCollision := @p157_l16

def supported (K : Supports V X) (k : ℕ) : Submodule ℤ (Alternating V) :=
  Submodule.span ℤ {z | ∃ t : List V, t.length = k+1 ∧
    (∃ x, ∀ v ∈ t, v ∈ K.face x) ∧ z = word t}

lemma omit_mem {A : Type} [AddCommGroup A] (P : Submodule ℤ A)
    (t : List V) (φ : Chain (List V) →ₗ[ℤ] A)
    (h : ∀ s : List V, s.length+1 = t.length → (∀ v ∈ s, v ∈ t) → φ (atom s) ∈ P) :
    φ (omissions t) ∈ P := by
  induction t generalizing φ with
  | nil => simp [omissions]
  | cons v t ih =>
    rw [omissions,map_sub]
    apply P.sub_mem (h t rfl (fun _ hv => List.mem_cons_of_mem _ hv))
    apply ih (φ.comp (prepend v))
    intro s hs sub
    rw [LinearMap.comp_apply,show prepend v (atom s) = atom (v::s) by simp [prepend]]
    apply h _ (by simp [hs])
    intro w hw
    rcases List.mem_cons.mp hw with rfl|hw
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (sub w hw)

lemma diff_mem (K : Supports V X) (k : ℕ) :
    supported K (k+1) ≤ (supported K k).comap (diff V) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨t,ht,⟨x,hx⟩,rfl⟩
  change (signs V).mkQ (deletion V (atom t)) ∈ supported K k
  rw [deletion,onAtom]
  apply omit_mem
  exact fun s hs h => Submodule.subset_span ⟨s,by omega,⟨x,fun v hv => hx v (h v hv)⟩,rfl⟩

def simplices (K : Supports V X) : System where
  C k := ↥(supported K k)
  d k := ((diff V).comp (supported K (k+1)).subtype).codRestrict _
    (fun x => diff_mem K k x.property)
  square _ x := Subtype.ext (diff_sq x.val)

def onSimplices {f : V → W} (h : OnFaces K L f) (k : ℕ) :
    (simplices K).C k →ₗ[ℤ] (simplices L).C k :=
  ((push f).comp (supported K k).subtype).codRestrict (supported L k) (by
    have incl : supported K k ≤ (supported L k).comap (push f) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨t,ht,⟨x,hx⟩,rfl⟩
      obtain ⟨y,hy⟩ := h x
      refine Submodule.subset_span ⟨t.map f,by simpa using ht,⟨y,?_⟩,pushWord _ _⟩
      intro w hw
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hw
      rw [hy]
      exact mem_image_of_mem f (hx u hu)
    exact fun x => incl x.property)

theorem lemma_7_6_a {f : V → W} (h : OnFaces K L f) (k : ℕ)
    (x : (simplices K).C (k+1)) :
    (simplices L).d k (onSimplices h (k+1) x) =
      onSimplices h k ((simplices K).d k x) :=
  Subtype.ext (LinearMap.congr_fun (p160_l09 f) (x : supported K (k+1)).val)
abbrev SimplicialBoundaryNaturality := @lemma_7_6_a

theorem lemma_7_6_b {f : V → W} (h : OnFaces K L f) (k : ℕ) :
    definition_7_7 (onSimplices h (k+1)) (onSimplices h k)
      ((simplices K).d k) ((simplices L).d k) :=
  funext (lemma_7_6_a h k)
abbrev CommutativeBoundarySquare := @lemma_7_6_b

def simplicialArrow {f : V → W} (h : OnFaces K L f) (k : ℕ) :=
  System.arrow (S := simplices K) (T := simplices L) (onSimplices h) (lemma_7_6_a h) k

def theorem_7_8 {f : V → W} (h : OnFaces K L f) (k : ℕ) :
    ((simplices K).window k).H →ₗ[ℤ] ((simplices L).window k).H :=
  (simplicialArrow h k).onH
abbrev SimplicialHomologyMap := @theorem_7_8

lemma OnFaces.comp {f : V → W} {g : W → T} (hg : OnFaces L M g) (hf : OnFaces K L f) :
    OnFaces K M (g ∘ f) := by
  intro x
  obtain ⟨y,hy⟩ := hf x
  obtain ⟨z,hz⟩ := hg y
  exact ⟨z,by rw [hz,hy,Set.image_comp]⟩

theorem corollary_7_9 {f : V → W} {g : W → T} (hf : OnFaces K L f)
    (hg : OnFaces L M g) (k : ℕ) :
    theorem_7_8 (hg.comp hf) k = (theorem_7_8 hg k).comp (theorem_7_8 hf k) := by
  apply LinearMap.ext
  intro x
  obtain ⟨c,rfl⟩ := (relations ((simplices K).window k).d
    ((simplices K).window k).b).mkQ_surjective x
  apply congrArg (cls ((simplices M).window k))
  apply Subtype.ext
  exact Subtype.ext (LinearMap.congr_fun (p158_l14 f g) (c.val : supported K k).val)
abbrev SimplicialHomologyComposition := @corollary_7_9

lemma inverseActs {f : V → W} {g : W → V} (hf : OnFaces K L f) (hg : OnFaces L K g)
    (h : Function.LeftInverse g f) (k : ℕ) :
    ∀ x, (simplicialArrow hg k).mid ((simplicialArrow hf k).mid x) = x := by
  intro x
  have he : (push g).comp (push f) = LinearMap.id := by
    rw [← p158_l14,show g ∘ f = id from funext h,pushId]
  exact Subtype.ext (LinearMap.congr_fun he (x : supported K k).val)

lemma inverseFaces (p : X ≃ₜ Y) (f : V → W) (h : p157_l14 K L p f) :
    ∃ e : V ≃ W, (⇑e = f) ∧ OnFaces L K e.symm := by
  obtain ⟨he,hv⟩ := p157_l15 _ _ h
  have inj : Function.Injective f := by
    intro a b hab
    have ht : K.vertex a = K.vertex b := p.injective (by rw [hv,hv,hab])
    exact singleton_eq_singleton_iff.mp (by rw [← K.point a,ht,K.point])
  have surj : Function.Surjective f := by
    intro w
    obtain ⟨x,hx⟩ := p.surjective (L.vertex w)
    have eq := he x
    rw [hx,L.point] at eq
    have hw : w ∈ f '' K.face x := by rw [← eq]; exact mem_singleton w
    obtain ⟨v,_,hvw⟩ := hw
    exact ⟨v,hvw⟩
  let e := Equiv.ofBijective f ⟨inj,surj⟩
  refine ⟨e,rfl,fun y => ⟨p.symm y,?_⟩⟩
  have eq : L.face y = e '' K.face (p.symm y) := by
    change L.face y = f '' K.face (p.symm y)
    simpa using he (p.symm y)
  rw [eq,image_image]
  simp

theorem exercise_7_3 (p : X ≃ₜ Y) (f : V → W) (h : p157_l14 K L p f) (k : ℕ) :
    ∃ g : W → V, ∃ hg : OnFaces L K g,
      Function.LeftInverse (theorem_7_8 hg k) (theorem_7_8
        (show OnFaces K L f from fun x => ⟨p x,(p157_l15 _ _ h).1 x⟩) k) ∧
      Function.RightInverse (theorem_7_8 hg k) (theorem_7_8
        (show OnFaces K L f from fun x => ⟨p x,(p157_l15 _ _ h).1 x⟩) k) := by
  obtain ⟨e,rfl,he⟩ := inverseFaces p f h
  have hf : OnFaces K L e := fun x => ⟨p x,(p157_l15 _ _ h).1 x⟩
  exact ⟨e.symm,he,cancelOnH _ _ (inverseActs hf he e.left_inv k),
    cancelOnH _ _ (inverseActs he hf e.right_inv k)⟩
abbrev InverseHomologyActionFromVertices := @exercise_7_3

theorem corollary_7_10 (p : X ≃ₜ Y) (f : V → W) (h : p157_l14 K L p f) (k : ℕ) :
    Function.Bijective (theorem_7_8
      (show OnFaces K L f from fun x => ⟨p x,(p157_l15 _ _ h).1 x⟩) k) := by
  obtain ⟨_,_,a,b⟩ := exercise_7_3 p f h k
  exact ⟨a.injective,b.surjective⟩
abbrev HomeomorphismInducesIsomorphism := @corollary_7_10

end
end Kinsey.TopologyOfSurfaces.Chapter07
