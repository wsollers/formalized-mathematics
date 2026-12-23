import Kinsey.TopologyOfSurfaces.Chapter06.Traversals
import Mathlib.Analysis.Normed.Module.RCLike.Real

namespace Kinsey.TopologyOfSurfaces.Chapter06
noncomputable section

variable {M N U : Type} [AddCommGroup M] [AddCommGroup N] [AddCommGroup U]

lemma injectiveTop (b : U →ₗ[ℤ] M) (h : ∀ x, b x = 0 → x = 0) :
    Computes b (0 : Null →ₗ[ℤ] U) Null :=
  computation_6_15_3a _ _ (by simp) h

lemma noCells (d : Null →ₗ[ℤ] N) (b : U →ₗ[ℤ] Null) :
    Computes d b Null :=
  computation_6_15_3a _ _ (fun y => by rw [Subsingleton.elim (b y) 0,map_zero])
    (fun _ _ => Subsingleton.elim _ _)

def segment : ℤ →ₗ[ℤ] Pair :=
  integral (fun z => (-z,z)) (by intros; simp [add_comm])

def total : Pair →ₗ[ℤ] ℤ := integral (fun z => z.1 + z.2) (by intros; simp; omega)

theorem p139_l02 (z : Pair) : Homologous segment z (total z,0) ∧
    ∀ t, Homologous segment z (t,0) → t = total z := by
  refine ⟨⟨z.2,by ext <;> simp [segment,total] <;> omega⟩,?_⟩
  rintro t ⟨y,h⟩
  simp [segment,Prod.ext_iff] at h
  simp [total]; omega
abbrev CollapseToFirstVertex := p139_l02

lemma oneComponent {d : M →ₗ[ℤ] Pair} (φ : M → ℤ)
    (hd : ∀ x, d x = (-φ x,φ x)) (onto : Function.Surjective φ) :
    Computes (0 : Pair →ₗ[ℤ] Null) d ℤ := by
  apply computation_6_15 _ _ (fun _ => rfl) total
  · exact fun t => ⟨(t,0),rfl,by simp [total]⟩
  · intro z _
    constructor
    · intro h
      obtain ⟨y,hy⟩ := onto z.2
      change z.1 + z.2 = 0 at h
      exact ⟨y,by rw [hd,hy]; ext <;> simp <;> omega⟩
    · rintro ⟨y,rfl⟩
      simp [total,hd]

lemma segmentBase : Computes (0 : Pair →ₗ[ℤ] Null) segment ℤ :=
  oneComponent id (fun _ => rfl) Function.surjective_id

lemma segmentMiddle (U : Type) [AddCommGroup U] :
    Computes segment (0 : U →ₗ[ℤ] ℤ) Null :=
  computation_6_15_3a _ _ (by simp) (fun _ h => congrArg Prod.snd h)

theorem example_6_16 : Answer segment (0 : ℤ →ₗ[ℤ] ℤ) ℤ Null ℤ :=
  ⟨freeResult _ _ _,segmentMiddle ℤ,segmentBase⟩
abbrev BigonSphereHomology := example_6_16

abbrev vacant (n i : ℕ) := if i = 0 ∨ i = n then 1 else 0
abbrev sphereCells (n i : ℕ) := Chain (Fin (vacant n i))

theorem example_6_17 (n : ℕ) (hn : 1 < n) :
    (∀ i, Computes (0 : sphereCells n i →ₗ[ℤ] sphereCells n (i-1))
      (0 : sphereCells n (i+1) →ₗ[ℤ] sphereCells n i) (sphereCells n i)) ∧
    (∀ i, (i = 0 ∨ i = n) → Nonempty (sphereCells n i ≃ₗ[ℤ] ℤ)) ∧
    (∀ i, 1 ≤ i → i < n → Subsingleton (sphereCells n i)) := by
  refine ⟨fun _ => freeResult _ _ _,?_,?_⟩
  · intro i h
    unfold sphereCells vacant
    rw [if_pos h]
    exact ⟨(Finsupp.linearEquivFunOnFinite ℤ ℤ _).trans (LinearEquiv.funUnique (Fin 1) ℤ ℤ)⟩
  · intro i hi h
    unfold sphereCells vacant
    rw [if_neg (by omega)]
    exact ⟨fun x y => Finsupp.ext (fun j => Fin.elim0 j)⟩
abbrev CollapsedRimSphere := example_6_17

theorem p140_l02 (n : ℕ) :
    frontier (Metric.closedBall (0 : Chapter02.Point (n+1)) 1) =
      Metric.sphere (0 : Chapter02.Point (n+1)) 1 :=
  frontier_closedBall _ one_ne_zero
abbrev EuclideanBallFrontier := p140_l02

def ballSlot (n k : ℕ) : Submodule ℤ ℤ :=
  if k = 0 ∨ k = n ∨ k = n+1 then ⊤ else ⊥

/-- `fill n k` enters degree k. The only nonzero incidence is the
degree-one attaching map of the interior onto the skin. -/
def fill (n k : ℕ) : ballSlot n (k+1) →ₗ[ℤ] ballSlot n k :=
  if h : k = n then
    (ballSlot n (k+1)).subtype.codRestrict (ballSlot n k) (by simp [ballSlot,h])
  else 0

lemma fill_zero {n k} (h : k ≠ n) : fill n k = 0 := by simp [fill,h]

lemma fill_val (n : ℕ) (x : ballSlot n (n+1)) : (fill n n x).val = x.val := by
  simp [fill]

theorem p136_l19 (z : ballSlot 2 2) : Homologous (fill 2 2) z 0 :=
  (p136_l09 _ _).mpr ⟨⟨z.val,by simp [ballSlot]⟩,Subtype.ext (fill_val _ _)⟩
abbrev EverySkinMultipleBounds := p136_l19

def ballOut (n : ℕ) : (k : ℕ) → ballSlot n k →ₗ[ℤ] ballSlot n (k-1)
  | 0 => 0
  | j+1 => fill n j

theorem example_6_18 (n : ℕ) (hn : 0 < n) :
    Computes (ballOut n 0) (fill n 0) ℤ ∧
    ∀ i, 1 ≤ i → i ≤ n+1 → Computes (ballOut n i) (fill n i) Null := by
  constructor
  · rw [fill_zero (show 0 ≠ n by omega)]
    apply computation_6_15 _ _ (fun _ => rfl) (ballSlot n 0).subtype
    · exact fun z => ⟨⟨z,by simp [ballSlot]⟩,rfl,rfl⟩
    · exact fun x _ => ⟨fun h => ⟨0,Subtype.ext h.symm⟩,fun ⟨_,h⟩ => congrArg Subtype.val h.symm⟩
  · rintro (_|k) hi hk
    · omega
    change Computes (fill n k) (fill n (k+1)) Null
    by_cases h : k = n
    · subst k
      rw [fill_zero (show n+1 ≠ n by omega)]
      apply computation_6_15_3a _ _ (by simp)
      intro x hx
      exact Subtype.ext ((fill_val n x).symm.trans (congrArg Subtype.val hx))
    rw [fill_zero h]
    apply exactResult _ _ (fun _ => rfl)
    intro x _
    by_cases e : k+1 = n
    · subst n
      exact ⟨⟨x.val,by simp [ballSlot]⟩,Subtype.ext (fill_val _ _)⟩
    · have emptySlot : ballSlot n (k+1) = ⊥ := by
        unfold ballSlot
        exact if_neg (by omega)
      have inBottom : x.val ∈ (⊥ : Submodule ℤ ℤ) := emptySlot.le x.property
      have valueZero : x.val = 0 := (Submodule.mem_bot ℤ).mp inBottom
      exact ⟨0,(map_zero _).trans (Subtype.ext valueZero.symm)⟩
abbrev BallByFillingSphere := example_6_18

theorem p140_l24 : Answer segment (0 : Null →ₗ[ℤ] ℤ) Null Null ℤ :=
  ⟨noCells _ _,segmentMiddle Null,segmentBase⟩
abbrev ClosedIntervalHomology := p140_l24

theorem p140_l26 : Answer (0 : Null →ₗ[ℤ] ℤ) (0 : Null →ₗ[ℤ] Null) Null Null ℤ :=
  ⟨noCells _ _,noCells _ _,freeResult _ _ _⟩
abbrev PointHomology := p140_l26

theorem p141_l04 : Answer (0 : Null →ₗ[ℤ] Pair) (0 : Null →ₗ[ℤ] Null) Null Null Pair :=
  ⟨noCells _ _,noCells _ _,freeResult _ _ _⟩
abbrev ZeroSphereHomology := p141_l04

end
end Kinsey.TopologyOfSurfaces.Chapter06
