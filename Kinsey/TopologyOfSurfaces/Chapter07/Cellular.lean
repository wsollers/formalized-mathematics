import Kinsey.TopologyOfSurfaces.Chapter04.Cells
import Kinsey.TopologyOfSurfaces.Chapter06.Boundary

namespace Kinsey.TopologyOfSurfaces.Chapter07
open Set Chapter04 Chapter06
noncomputable section

variable {I J H X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

theorem p150_l18 (f : X → Y) (hf : Continuous f) (s : Set X) :
    (IsPreconnected s → IsPreconnected (f '' s)) ∧ (IsCompact s → IsCompact (f '' s)) :=
  ⟨fun h => h.image f hf.continuousOn,fun h => h.image hf⟩
abbrev ContinuousImageProperties := @p150_l18

-- Surjective f: added because of Errata Kinsey-037.
theorem p152_l03 (f : X → Y) (hf : Continuous f) (hs : Function.Surjective f)
    [PreconnectedSpace X] : PreconnectedSpace Y :=
  ⟨by simpa [hs.range_eq] using (p150_l18 f hf univ).1 isPreconnected_univ⟩
abbrev ConnectedSurjectionTarget := @p152_l03

/-- The ambient spaces are the realizations; indices run just over the cells present. -/
def definition_7_1_a (K : Cells I X) (L : Cells J Y) (f : X → Y) :=
  Continuous f ∧ ∀ i, ∃ j, f '' K.core i = L.core j ∧ L.dim j ≤ K.dim i
abbrev Cellular := @definition_7_1_a

structure Route (d : I → ℕ) (e : J → ℕ) where
  dest : I → J
  le : ∀ i, e (dest i) ≤ d i
  forward : I → Bool

def definition_7_1_b (K : Cells I X) (L : Cells J Y) (f : X → Y)
    (r : Route K.dim L.dim) :=
  Continuous f ∧ ∀ i, f '' K.core i = L.core (r.dest i)
abbrev DirectedCellular := @definition_7_1_b

theorem p152_l13 (K : Cells I X) (L : Cells J Y) (f : X → Y) :
    definition_7_1_a K L f ↔
    ∀ signs : I → Bool, ∃ r : Route K.dim L.dim, r.forward = signs ∧
      definition_7_1_b K L f r := by
  constructor
  · rintro ⟨hf,h⟩ s
    choose g hg hd using h
    exact ⟨⟨g,hd,s⟩,rfl,hf,hg⟩
  · intro h
    obtain ⟨r,_,hf,hr⟩ := h (fun _ => true)
    exact ⟨hf,fun i => ⟨_,hr i,r.le i⟩⟩
abbrev BothSignsPermitted := @p152_l13

theorem p152_l21 (K : Cells I X) (L : Cells J Y) (h : ∀ i, CellCondition K i)
    (j : J) (y : Y) (hj : L.core j = {y}) (hd : L.dim j = 0) :
    definition_7_1_a K L (fun _ => y) := by
  refine ⟨continuous_const,fun i => ⟨j,?_,by simp [hd]⟩⟩
  rw [hj]
  exact (core_nonempty K (h i)).image_const _
abbrev ConstantToVertex := @p152_l21

-- Not cellular: added because of Errata Kinsey-038.
theorem figure_7_7_obstruction (K : Cells I X) (L : Cells J Y) (f : X → Y)
    (s : Set X) (hs : IsConnected s) (ht : ¬ IsConnected (f '' s)) :
    ¬ Continuous f ∧ ¬ definition_7_1_a K L f := by
  have h : ¬ Continuous f := fun hc => ht (hs.image f hc.continuousOn)
  exact ⟨h,fun hf => h hf.1⟩
abbrev DisconnectedPatchObstruction := @figure_7_7_obstruction

variable {d : I → ℕ} {e : J → ℕ} {a : H → ℕ}

abbrev Layer (d : I → ℕ) (k : ℕ) := {i // d i = k}

def Route.column (r : Route d e) (k : ℕ) (i : Layer d k) : Chain (Layer e k) :=
  if h : e (r.dest i.val) = k then signed ⟨r.dest i.val,h⟩ (r.forward i.val) else 0

def definition_7_2 (r : Route d e) (k : ℕ) :
    Chain (Layer d k) →ₗ[ℤ] Chain (Layer e k) := definition_6_7 (r.column k)
abbrev CellularChains := @definition_7_2

theorem p154_l22 (r : Route d e) (k : ℕ) (i : Layer d k)
    (h : e (r.dest i.val) = k) :
    definition_7_2 r k (atom i) = signed ⟨r.dest i.val,h⟩ (r.forward i.val) := by
  simp [definition_7_2,Route.column,h]
abbrev KeepDegreeWithSign := @p154_l22

theorem p154_l27 (r : Route d e) (k : ℕ) (i : Layer d k)
    (h : e (r.dest i.val) < k) : definition_7_2 r k (atom i) = 0 := by
  simp [definition_7_2,Route.column,h.ne]
abbrev DropDimensionGivesZero := @p154_l27

theorem theorem_7_3 (r : Route d e) (k : ℕ) (x y : Chain (Layer d k)) :
    definition_7_2 r k (x + y) = definition_7_2 r k x + definition_7_2 r k y :=
  map_add _ x y
abbrev CellularAdditivity := @theorem_7_3

def Route.thenMap (r : Route d e) (s : Route e a) : Route d a where
  dest i := s.dest (r.dest i)
  le i := (s.le _).trans (r.le _)
  forward i := r.forward i == s.forward (r.dest i)

theorem p158_l07 {Z : Type} [TopologicalSpace Z] (K : Cells I X) (L : Cells J Y)
    (M : Cells H Z) (f : X → Y) (g : Y → Z) (r : Route K.dim L.dim) (s : Route L.dim M.dim)
    (hf : definition_7_1_b K L f r) (hg : definition_7_1_b L M g s) :
    definition_7_1_b K M (g ∘ f) (r.thenMap s) := by
  refine ⟨hg.1.comp hf.1,fun i => ?_⟩
  calc
    (g ∘ f) '' K.core i = g '' (f '' K.core i) := (image_image g f (K.core i)).symm
    _ = g '' L.core (r.dest i) := by rw [hf.2 i]
    _ = M.core ((r.thenMap s).dest i) := hg.2 (r.dest i)
abbrev CompositeCellImages := @p158_l07

theorem theorem_7_5 (r : Route d e) (s : Route e a) (k : ℕ) :
    definition_7_2 (r.thenMap s) k = (definition_7_2 s k).comp (definition_7_2 r k) := by
  apply cells_ext
  intro i
  rw [LinearMap.comp_apply]
  rcases lt_or_eq_of_le ((r.le i.val).trans_eq i.property) with h|h
  · rw [p154_l27 r k i h,map_zero]
    exact p154_l27 _ _ _ (lt_of_le_of_lt (s.le _) h)
  · rw [p154_l22 r k i h]
    cases hr : r.forward i.val <;> cases hs : s.forward (r.dest i.val) <;>
      simp [definition_7_2,Route.column,Route.thenMap,signed,hr,hs] <;> split <;> simp
abbrev CompositionOnChains := @theorem_7_5

end
end Kinsey.TopologyOfSurfaces.Chapter07
