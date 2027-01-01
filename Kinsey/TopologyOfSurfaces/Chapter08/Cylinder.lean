import Kinsey.TopologyOfSurfaces.Chapter08.Carriers

namespace Kinsey.TopologyOfSurfaces.Chapter08
open Chapter06 Chapter07
noncomputable section

abbrev Graded := Chapter07.System
variable {S T : Graded}

structure Action (S T : Graded) where
  m : ∀ k, S.C k →ₗ[ℤ] T.C k
  comm : ∀ k z, T.d k (m (k+1) z) = m k (S.d k z)

def Action.arrow (a : Action S T) := Chapter07.System.arrow (S := S) (T := T) a.m a.comm

def cylinderGroup (S : Graded) : ℕ → Type
  | 0 => S.C 0 × S.C 0
  | k+1 => S.C (k+1) × S.C (k+1) × S.C k

instance (S : Graded) (k : ℕ) : AddCommGroup (cylinderGroup S k) := by
  cases k <;> unfold cylinderGroup <;> infer_instance

def cylD (S : Graded) : ∀ k, cylinderGroup S (k+1) →ₗ[ℤ] cylinderGroup S k
  | 0 => integral (C := S.C 1 × S.C 1 × S.C 0) (A := S.C 0 × S.C 0)
      (fun z => (S.d 0 z.1 - z.2.2,S.d 0 z.2.1 + z.2.2))
      (by intros; apply Prod.ext <;> simp <;> abel)
  | k+1 => integral (C := S.C (k+2) × S.C (k+2) × S.C (k+1))
      (A := S.C (k+1) × S.C (k+1) × S.C k)
      (fun z => (S.d (k+1) z.1 - z.2.2,S.d (k+1) z.2.1 + z.2.2,-S.d k z.2.2))
      (by
        intros
        apply Prod.ext
        · simp <;> abel
        · apply Prod.ext <;> simp <;> abel)

def p185_l05 (S : Graded) : Graded where
  C := cylinderGroup S
  d := cylD S
  square := by
    intro k z
    cases k with
    | zero =>
      change (S.d 0 (S.d 1 z.1 - z.2.2) - -S.d 0 z.2.2,
        S.d 0 (S.d 1 z.2.1 + z.2.2) + -S.d 0 z.2.2) = ((0 : S.C 0),0)
      simp [S.square]
    | succ k =>
      change (S.d (k+1) (S.d (k+2) z.1 - z.2.2) - -S.d (k+1) z.2.2,
        S.d (k+1) (S.d (k+2) z.2.1 + z.2.2) + -S.d (k+1) z.2.2,
        -S.d k (-S.d (k+1) z.2.2)) = ((0 : S.C (k+1)),0,(0 : S.C k))
      simp [S.square]
abbrev ProductCellChains := p185_l05

def lower (S : Graded) : ∀ k, S.C k →ₗ[ℤ] (ProductCellChains S).C k
  | 0 => LinearMap.id.prod 0
  | _+1 => LinearMap.id.prod 0

def upper (S : Graded) : ∀ k, S.C k →ₗ[ℤ] (ProductCellChains S).C k
  | 0 => (0 : S.C 0 →ₗ[ℤ] S.C 0).prod LinearMap.id
  | k+1 => (0 : S.C (k+1) →ₗ[ℤ] S.C (k+1)).prod (LinearMap.id.prod 0)

def prism (S : Graded) (k : ℕ) : S.C k →ₗ[ℤ] (ProductCellChains S).C (k+1) :=
  (0 : S.C k →ₗ[ℤ] S.C (k+1)).prod
    ((0 : S.C k →ₗ[ℤ] S.C (k+1)).prod LinearMap.id)

theorem p185_l09 (S : Graded) (x : S.C 0) :
    (ProductCellChains S).d 0 (prism S 0 x) = upper S 0 x - lower S 0 x := by
  change (S.d 0 0 - x,S.d 0 0 + x) = (0 - x,x - 0)
  simp
abbrev OrientedVerticalEdge := p185_l09

theorem p185_l17 (S : Graded) (k : ℕ) (x : S.C (k+1)) :
    (ProductCellChains S).d (k+1) (prism S (k+1) x) =
      upper S (k+1) x - lower S (k+1) x - prism S k (S.d k x) := by
  change (S.d (k+1) 0 - x,S.d (k+1) 0 + x,-S.d k x) =
    (0 - x - 0,x - 0 - 0,(0 : S.C k) - 0 - S.d k x)
  simp
abbrev OrientedPrismBoundary := p185_l17

def definition_8_13_chains (a b : Action S T) :=
  ∃ F : Action (ProductCellChains S) T, ∀ k x,
    F.m k (lower S k x) = a.m k x ∧ F.m k (upper S k x) = b.m k x
abbrev ChainHomotopic := @definition_8_13_chains

def Equations (a b : Action S T) (G : ∀ k, S.C k →ₗ[ℤ] T.C (k+1)) :=
  (∀ x, T.d 0 (G 0 x) = b.m 0 x - a.m 0 x) ∧
    ∀ k x, T.d (k+1) (G (k+1) x) + G k (S.d k x) = b.m (k+1) x - a.m (k+1) x

-- Indices in `Equations` changed because of Errata Kinsey-009.
theorem lemma_8_17_corrected (a b : Action S T) (h : ChainHomotopic a b) :
    ∃ G, Equations a b G := by
  obtain ⟨F,hF⟩ := h
  refine ⟨fun k => (F.m (k+1)).comp (prism S k),?_,?_⟩
  · intro x
    rw [LinearMap.comp_apply,F.comm,p185_l09,map_sub,(hF _ _).1,(hF _ _).2]
  · intro k x
    rw [LinearMap.comp_apply,LinearMap.comp_apply,F.comm,p185_l17,map_sub,map_sub,
      (hF _ _).1,(hF _ _).2,sub_add_cancel]
abbrev DegreeRaisingPrismMaps := @lemma_8_17_corrected

def interpolate (a b : Action S T) (G : ∀ k, S.C k →ₗ[ℤ] T.C (k+1)) :
    ∀ k, (ProductCellChains S).C k →ₗ[ℤ] T.C k
  | 0 => integral (C := S.C 0 × S.C 0) (fun z => a.m 0 z.1 + b.m 0 z.2)
      (by intros; simp <;> abel)
  | k+1 => integral (C := S.C (k+1) × S.C (k+1) × S.C k)
      (fun z => a.m (k+1) z.1 + b.m (k+1) z.2.1 + G k z.2.2)
      (by intros; simp <;> abel)

lemma cylinderOf {a b : Action S T} {G} (h : Equations a b G) : ChainHomotopic a b := by
  have comm : ∀ k z, T.d k (interpolate a b G (k+1) z) =
      interpolate a b G k ((ProductCellChains S).d k z) := by
    intro k z
    cases k with
    | zero =>
      change T.d 0 (a.m 1 z.1 + b.m 1 z.2.1 + G 0 z.2.2) =
        a.m 0 (S.d 0 z.1 - z.2.2) + b.m 0 (S.d 0 z.2.1 + z.2.2)
      rw [map_add,map_add,a.comm,b.comm,h.1,map_sub,map_add]
      abel
    | succ k =>
      change T.d (k+1) (a.m (k+2) z.1 + b.m (k+2) z.2.1 + G (k+1) z.2.2) =
        a.m (k+1) (S.d (k+1) z.1 - z.2.2) + b.m (k+1) (S.d (k+1) z.2.1 + z.2.2)
          + G k (-S.d k z.2.2)
      rw [map_add,map_add,a.comm,b.comm,eq_sub_of_add_eq (h.2 k z.2.2),map_sub,map_add,map_neg]
      abel
  refine ⟨⟨interpolate a b G,comm⟩,?_⟩
  intro k x
  cases k with
  | zero =>
    change a.m 0 x + b.m 0 0 = a.m 0 x ∧ a.m 0 0 + b.m 0 x = b.m 0 x
    simp
  | succ k =>
    change a.m (k+1) x + b.m (k+1) 0 + G k 0 = a.m (k+1) x ∧
      a.m (k+1) 0 + b.m (k+1) x + G k 0 = b.m (k+1) x
    simp

theorem theorem_8_18 (a b : Action S T) (h : ChainHomotopic a b) (k : ℕ) :
    (a.arrow k).onH = (b.arrow k).onH := by
  obtain ⟨G,hG⟩ := lemma_8_17_corrected a b h
  apply LinearMap.ext
  intro x
  obtain ⟨z,rfl⟩ := (relations (S.window k).d (S.window k).b).mkQ_surjective x
  symm
  apply (p137_l05 _ _ ((b.arrow k).cycles z) ((a.arrow k).cycles z)).mpr
  refine ⟨G k z.val,?_⟩
  change T.d k (G k z.val) = b.m k z.val - a.m k z.val
  cases k with
  | zero => exact hG.1 _
  | succ k =>
    have hz : S.d k z.val = 0 := z.property
    simpa only [hz,map_zero,add_zero] using hG.2 k z.val
abbrev HomotopicActionsAgreeOnClasses := @theorem_8_18

variable {V W X Y : Type} {K : Supports V X} {L : Supports W Y}
  [TopologicalSpace X] [TopologicalSpace Y]

def Morph.action (a : Morph K L) : Action (simplices K) (simplices L) where
  m := a.restriction
  comm j z := (a.arrow j).upper z

lemma Carrier.homotopy (A : Carrier K L) {a b : Morph K L} (ha : A.carries a)
    (hb : A.carries b) : ChainHomotopic a.action b.action := by
  have closed (k : ℕ) (z : supported K k) :
      A.bridge a b (k+1) z.val ∈ supported L (k+1) := by
    rw [supported_eq]
    have supportedChain := (supported_eq K k).le z.property
    apply viaWords supportedChain
    exact fun t ht hs => A.inside hs _ ((A.bridgeStep a b ha hb _).1 t ht hs)
  let G := fun k => ((A.bridge a b (k+1)).comp (supported K k).subtype).codRestrict
    (supported L (k+1)) (closed k)
  apply cylinderOf (G := G)
  constructor
  · intro z
    have supportedChain := (supported_eq K 0).le (z : supported K 0).property
    apply Subtype.ext
    have e := (A.bridgeStep a b ha hb 1).2 _ supportedChain
    rw [show 1-1 = (0 : ℕ) by decide,show A.bridge a b 0 = 0 from rfl,
      LinearMap.zero_apply,add_zero] at e
    exact e
  · intro k z
    have supportedChain := (supported_eq K (k+1)).le (z : supported K (k+1)).property
    exact Subtype.ext ((A.bridgeStep a b ha hb (k+2)).2 _ supportedChain)

end
end Kinsey.TopologyOfSurfaces.Chapter08
