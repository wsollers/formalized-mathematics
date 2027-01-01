import Kinsey.TopologyOfSurfaces.Chapter06.Balls
import Kinsey.TopologyOfSurfaces.Chapter04.Ordering

namespace Kinsey.TopologyOfSurfaces.Chapter06
noncomputable section
open Chapter04

structure Sides (I E : Type) where
  left : E → I
  right : E → I
  clash : E → Bool

namespace Sides
variable {I E : Type} (s : Sides I E)

def boundary : (I → ℤ) →ₗ[ℤ] (E → ℤ) :=
  integral (fun x e => if s.clash e then x (s.left e) + x (s.right e)
    else x (s.left e) - x (s.right e))
    (by intro x y; funext e; simp only [Pi.add_apply]; split <;> omega)

def connected := ∀ p : I → Prop, (∀ e, p (s.left e) ↔ p (s.right e)) →
  ∀ i j, p i → p j

theorem p143_l09 {V X : Type} [DecidableEq V] [Finite I] [TopologicalSpace X]
    [T2Space X] (T : Triangulation I V X) (hs : TriangulatedSurface T)
    (hc : PreconnectedSpace X)
    (he : ∀ i j, adjacent T.labels i j → ∃ e, (s.left e = i ∧ s.right e = j) ∨
      (s.left e = j ∧ s.right e = i)) : s.connected := by
  intro p h i j hi
  by_contra hj
  obtain ⟨u,hu,v,hv,h₁⟩ := cut_edge T hc hs {i | p i} ⟨i,hi⟩ ⟨j,hj⟩
  obtain ⟨e,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ := he u v h₁
  · exact hv ((h e).mp hu)
  · exact hv ((h e).mpr hu)
abbrev ConnectedDualFromTriangulation := @p143_l09

theorem figure_6_25 (e : E) (h : s.clash e = false) :
    s.boundary (fun _ => 1) e = 0 := by simp [boundary,h]
abbrev SharedEdgeVanishes := @figure_6_25

theorem figure_6_26 (e : E) (h : s.clash e = true) :
    s.boundary (fun _ => 1) e = 2 := by norm_num [boundary,h]
abbrev SharedEdgeDoubles := @figure_6_26

theorem p142_l32 (e : E) (h : s.clash e = true) :
    s.boundary (fun _ => 1) e = 2 ∧ s.boundary (fun _ => -1) e = -2 :=
  ⟨s.figure_6_26 e h,by norm_num [boundary,h]⟩
abbrev DoubledSharedEdgeOccurs := @p142_l32

def coherent := ∃ t : I → ℤ, (∀ i, t i = 1 ∨ t i = -1) ∧
  ∀ e, t (s.left e) = if s.clash e then -t (s.right e) else t (s.right e)

lemma transport (x : I → ℤ) :
    s.boundary x = 0 ↔ ∀ e, x (s.left e) =
      if s.clash e then -x (s.right e) else x (s.right e) := by
  rw [funext_iff]
  apply forall_congr'
  intro e
  simp only [boundary,integral_apply,Pi.zero_apply]
  split <;> omega

theorem p143_l16 (hc : s.connected) (x : I → ℤ) (hx : s.boundary x = 0)
    (i j : I) : x j = x i ∨ x j = -x i := by
  apply hc (fun k => x k = x i ∨ x k = -x i) _ i j (Or.inl rfl)
  intro e
  have h := (s.transport x).mp hx e
  split at h <;> omega
abbrev CoefficientsPropagateUpToSign := @p143_l16

theorem theorem_6_20_coherent (i : I) (hc : s.connected) (ho : s.coherent) :
    Computes s.boundary (0 : Null →ₗ[ℤ] (I → ℤ)) ℤ := by
  obtain ⟨t,sign,ht⟩ := ho
  apply computation_6_15 _ _ (by simp) (integral (fun x : I → ℤ => x i) (by intros; rfl))
  · intro z
    refine ⟨(z * t i) • t,?_,?_⟩
    · rw [map_smul,(s.transport t).mpr ht,smul_zero]
    · rcases sign i with h | h <;> simp [h]
  · intro x hx
    constructor
    · intro hz
      change x i = 0 at hz
      refine ⟨0,?_⟩
      funext j
      have h := s.p143_l16 hc x hx i j
      change 0 = x j
      omega
    · rintro ⟨_,rfl⟩
      rfl
abbrev CoherentTopClass := @theorem_6_20_coherent

theorem theorem_6_20_incoherent (hc : s.connected) (ho : ¬ s.coherent) :
    Computes s.boundary (0 : Null →ₗ[ℤ] (I → ℤ)) Null := by
  apply injectiveTop
  intro x hx
  funext i
  change x i = 0
  by_contra hi
  apply ho
  let sign (j : I) : ℤ := if x j = x i then 1 else -1
  refine ⟨sign,?_,?_⟩
  · intro j
    dsimp only [sign]
    split <;> simp
  intro e
  dsimp only [sign]
  have a := s.p143_l16 hc x hx i (s.left e)
  have b := s.p143_l16 hc x hx i (s.right e)
  have c := (s.transport x).mp hx e
  split_ifs at c ⊢ <;> omega
abbrev IncoherentTopGroupVanishes := @theorem_6_20_incoherent

theorem figure_6_27 (n : ℕ) (x : ℕ → ℤ) (h : ∀ i < n, x (i+1) = x i)
    (twist : x n = -x 0) : x 0 = 0 := by
  have eq (m) (hm : m ≤ n) : x m = x 0 := by
    induction m with
    | zero => rfl
    | succ m ih => rw [h m hm,ih (by omega)]
  have := eq n le_rfl
  omega
abbrev TwistedStripObstruction := figure_6_27

end Sides
end
end Kinsey.TopologyOfSurfaces.Chapter06
