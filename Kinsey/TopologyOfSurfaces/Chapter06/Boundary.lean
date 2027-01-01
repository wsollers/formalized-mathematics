import Kinsey.TopologyOfSurfaces.Chapter06.Chains
import Kinsey.TopologyOfSurfaces.Chapter05.Forests

namespace Kinsey.TopologyOfSurfaces.Chapter06
noncomputable section

open Chapter05
variable {I J V E F : Type} {A : Type} [AddCommGroup A]

def definition_6_7 (f : I → A) : Chain I →ₗ[ℤ] A := Finsupp.lift A ℤ I f
abbrev ExtendCells := @definition_6_7

@[simp] lemma onAtom (f : I → A) (i : I) : definition_6_7 f (atom i) = f i := by
  simp [definition_6_7,atom]

lemma cells_ext {f g : Chain I →ₗ[ℤ] A} (h : ∀ i, f (atom i) = g (atom i)) : f = g :=
  (Finsupp.lift A ℤ I).symm.injective (funext h)

lemma onGenerators (f : Chain I →ₗ[ℤ] A) (h : ∀ i, f (atom i) = 0) :
    ∀ c, f c = 0 := by
  have hf : f = 0 := cells_ext h
  simp [hf]

theorem exercise_6_3 (f : I → A) (x y : Chain I) :
    definition_6_7 f (x + y) = definition_6_7 f x + definition_6_7 f y :=
  map_add _ _ _
abbrev BoundaryIsAdditive := @exercise_6_3

def signed (e : E) (forward : Bool) : Chain E :=
  if forward then atom e else -atom e

def rim : List (E × Bool) → Chain E
  | [] => 0
  | (e,s) :: w => signed e s + rim w

def ends (L : Links V E) (e : E) := atom (L e true) - atom (L e false)
def incidence (L : Links V E) := definition_6_7 (ends L)
def faces (w : F → List (E × Bool)) := definition_6_7 (fun t => rim (w t))

-- Each boundary drops one degree because of Errata Kinsey-011.
def definition_6_6_corrected (L : Links V E) (w : F → List (E × Bool)) :
    (V → Chain Empty) × (E → Chain V) × (F → Chain E) :=
  (fun _ => 0, ends L, fun t => rim (w t))
abbrev CellBoundaries := @definition_6_6_corrected

def p127_l15 (w : F → List (E × Bool)) (f g : F) :=
  ∃ e s t, (e,s) ∈ w f ∧ (e,t) ∈ w g
abbrev ShareAnEdge := @p127_l15

def p127_l17 (L : Links V E) (a b : E) := ∃ i j, L a i = L b j
abbrev ShareAnEnd := @p127_l17

theorem figure_6_6 (L : Links V E) (a : E) :
    incidence L (atom a) = atom (L a true) - atom (L a false) ∧
    (incidence L (atom a) = 0 ↔ L a true = L a false) := by
  rw [incidence,onAtom,ends,sub_eq_zero]
  exact ⟨rfl,(Finsupp.single_left_injective (one_ne_zero : (1 : ℤ) ≠ 0)).eq_iff⟩
abbrev EndpointDifference := @figure_6_6

theorem figure_6_7 (a b c : E) :
    rim [(a,true),(b,true),(c,false)] = atom a + atom b - atom c := by
  simp [rim,signed] <;> abel
abbrev TriangleTraversal := @figure_6_7

theorem figure_6_8 (a b c d e : E) :
    let σ := rim [(a,true),(b,true),(c,false)]
    let τ := rim [(d,true),(e,false),(b,false)]
    (σ + τ = atom a - atom c + atom d - atom e) ∧
    (σ - τ = atom a + (2 : ℤ) • atom b - atom c - atom d + atom e) := by
  simp only [rim,signed,if_true,Bool.false_eq_true,if_false]
  constructor <;> abel
abbrev InternalEdgeSigns := @figure_6_8

theorem figure_6_10 (a : E) : rim [(a,true),(a,false)] = 0 := by simp [rim,signed]
abbrev BigonCancels := @figure_6_10

theorem figure_6_11 (a b : E) :
    rim [(a,true),(b,true),(a,false),(b,false)] = 0 := by
  simp [rim,signed] <;> abel
abbrev HandleCancels := @figure_6_11

theorem figure_6_12 (a b : E) :
    rim [(a,true),(b,true),(a,false),(b,true)] = (2 : ℤ) • atom b ∧
    (2 : ℤ) • atom b ≠ 0 := by
  constructor
  · simp [rim,signed] <;> abel
  · intro h
    have := congrArg (fun c : Chain E => c b) h
    norm_num [atom] at this
abbrev ReversedSeamDoubles := @figure_6_12

/-- Edge occurrences, rather than the set of distinct labels, must fit end to end. -/
def Walk (L : Links V E) : V → List (E × Bool) → V → Prop
  | x, [], y => x = y
  | x, (e,s) :: w, y => L e (!s) = x ∧ Walk L (L e s) w y

lemma telescope (L : Links V E) (w : List (E × Bool)) (x y : V)
    (h : Walk L x w y) : incidence L (rim w) = atom y - atom x := by
  induction w generalizing x with
  | nil => change x = y at h; simp [rim,h]
  | cons p w ih =>
    obtain ⟨e,s⟩ := p
    rw [Walk] at h
    rw [rim,map_add,ih _ h.2,← h.1]
    cases s <;> simp [signed,incidence,ends] <;> abel

theorem theorem_6_10_polygon (L : Links V E) (w : F → List (E × Bool))
    (hw : ∀ t, ∃ x, Walk L x (w t) x) (c : Chain F) :
    incidence L (faces w c) = 0 := by
  apply onGenerators ((incidence L).comp (faces w)) _ c
  intro t
  obtain ⟨x,h⟩ := hw t
  rw [LinearMap.comp_apply,faces,onAtom,telescope L _ x x h,sub_self]
abbrev PolygonBoundarySquared := @theorem_6_10_polygon

end
end Kinsey.TopologyOfSurfaces.Chapter06
