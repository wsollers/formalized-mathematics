import Mathlib.Computability.PartrecCode
import Mathlib.Data.PFun

noncomputable section
namespace Manin.ACourseInLogicForMathematicians.Chapter09

open Nat.Partrec (Code)

abbrev item_9_2_1 (X Y : Type) := X →. Y
abbrev PartialMap := @item_9_2_1

theorem item_9_2_1_domain {X Y Z : Type} (f : X →. Y) (g : Y →. Z) :
    (g.comp f).Dom = f.preimage g.Dom := PFun.dom_comp g f
abbrev CompositionDomain := @item_9_2_1_domain

theorem item_9_2_1_id {X Y : Type} (f : X →. Y) : (PFun.id Y).comp f = f ∧ f.comp (PFun.id X) = f :=
  ⟨PFun.id_comp f, PFun.comp_id f⟩
abbrev PartialIdentities := @item_9_2_1_id

theorem item_9_2_1_assoc {X Y Z W : Type} (f : X →. Y) (g : Y →. Z) (h : Z →. W) :
    (h.comp g).comp f = h.comp (g.comp f) := PFun.comp_assoc h g f
abbrev PartialAssociativity := @item_9_2_1_assoc

theorem item_9_2_1_empty {X Y Z : Type} (f : X →. Y) (g : Y →. Z) :
    g.comp (fun _ : X => Part.none) = (fun _ => Part.none) ∧
    PFun.comp (fun _ : Y => (Part.none : Part Z)) f = (fun _ => Part.none) := by
  constructor
  · funext x
    exact Part.bind_none g
  · funext x
    apply Part.ext
    intro z
    simp [Part.mem_bind_iff]
abbrev EmptyMapsAbsorb := @item_9_2_1_empty

def item_9_2_1_point {X Y : Type} (f : X → Option Y) (x : Option X) := x.bind f
abbrev PointedExtension := @item_9_2_1_point

theorem item_9_2_1_pointed {X Y : Type} (f : X → Option Y) :
    ∃! g : Option X → Option Y, g none = none ∧ ∀ x, g (some x) = f x := by
  refine ⟨item_9_2_1_point f, ⟨rfl, fun _ => rfl⟩, ?_⟩
  intro g h
  funext x
  cases x with
  | none => exact h.1
  | some a => exact h.2 a
abbrev PointedExtensionUnique := @item_9_2_1_pointed

def item_9_3_2_a {P : Type} [Primcodable P] (ev : P → ℕ →. ℕ) := Partrec₂ ev
abbrev UnaryProgrammingMethod := @item_9_3_2_a

def item_9_3_2_b {Q : Type} [Primcodable Q] (ev : Q → ℕ →. ℕ) := item_9_3_2_a ev ∧
  (∀ f : ℕ →. ℕ, Partrec f → ∃ q, ev q = f) ∧
  ∀ p : ℕ → ℕ →. ℕ, item_9_3_2_a p → ∃ c : ℕ → Q, Computable c ∧ ∀ k, ev (c k) = p k
abbrev UnaryVersal := @item_9_3_2_b

theorem item_9_3_3_nat : item_9_3_2_b Code.eval := by
  refine ⟨Code.eval_part, fun f h => Code.exists_code.mp (Partrec.nat_iff.mp h), ?_⟩
  intro p hp
  obtain ⟨c, hc⟩ := Code.exists_code.mp (Partrec₂.unpaired'.mpr hp)
  refine ⟨Code.curry c, (Code.primrec₂_curry.comp (Primrec.const c) Primrec.id).to_comp, ?_⟩
  intro k
  funext x
  simp [Code.eval_curry, hc, Nat.unpaired]
abbrev UniversalInterpreter := @item_9_3_3_nat

theorem item_9_3_4 : Primrec₂ Code.comp ∧ ∀ p q, Code.eval (Code.comp p q) = (Code.eval p).comp (Code.eval q) :=
  ⟨Code.primrec₂_comp, fun _ _ => by funext n; simp only [Code.eval, PFun.comp_apply, Part.bind_eq_bind]⟩
abbrev CompileComposition := @item_9_3_4

theorem item_9_3_4_syntax : Code.comp (Code.comp .zero .zero) .zero ≠ Code.comp .zero (Code.comp .zero .zero) ∧
    Code.eval (Code.comp (Code.comp .zero .zero) .zero) =
      Code.eval (Code.comp .zero (Code.comp .zero .zero)) := by
  constructor
  · intro h
    cases h
  · simp only [item_9_3_4.2, PFun.comp_assoc]
abbrev CompositionNotSyntacticallyAssociative := @item_9_3_4_syntax

structure item_9_5_3 (F V : Type) [Finite F] [Finite V] where
  boundary : F → V
  mate : F → F
  reverse : Function.Involutive mate
abbrev FlagGraph := @item_9_5_3

variable {F V : Type} [Finite F] [Finite V]

theorem item_9_5_3_a (g : item_9_5_3 F V) [IsEmpty V] : IsEmpty F := ⟨fun f => isEmptyElim (g.boundary f)⟩
abbrev NoVerticesNoFlags := @item_9_5_3_a

def item_9_5_3_isolated : item_9_5_3 Empty Unit := ⟨fun _ => (), id, fun _ => rfl⟩
abbrev IsolatedVertex := @item_9_5_3_isolated

def item_9_5_3_b (g : item_9_5_3 F V) (v : V) : item_9_5_3 {f // g.boundary f = v} Unit :=
  ⟨fun _ => (), id, fun _ => rfl⟩
abbrev VertexCorolla := @item_9_5_3_b

def item_9_5_3_tail (g : item_9_5_3 F V) := {f : F | g.mate f = f}
abbrev Tails := @item_9_5_3_tail

def item_9_5_3_edge (g : item_9_5_3 F V) := {e : Set F | ∃ f, g.mate f ≠ f ∧ e = {f, g.mate f}}
abbrev Edges := @item_9_5_3_edge

theorem item_9_5_3_halves (g : item_9_5_3 F V) (f : F) :
    ({g.mate f, g.mate (g.mate f)} : Set F) = {f, g.mate f} := by
  rw [g.reverse f, Set.pair_comm]
abbrev SameEdgeFromEitherHalf := @item_9_5_3_halves

def item_9_5_5_a (g : item_9_5_3 F V) (input : F → Bool) := ∀ f, g.mate f ≠ f → input f ≠ input (g.mate f)
abbrev Orientation := @item_9_5_5_a

def item_9_5_5_loop (g : item_9_5_3 F V) (f : F) := g.mate f ≠ f ∧ g.boundary f = g.boundary (g.mate f)
abbrev LoopFlag := @item_9_5_5_loop

theorem item_9_5_5_nocycle {R : V → V → Prop} (height : V → ℕ)
    (down : ∀ {u v}, R u v → height v < height u) (v : V) : ¬Relation.TransGen R v v := by
  have step : ∀ {a b}, Relation.TransGen R a b → height b < height a := by
    intro a b h
    induction h with
    | single e => exact down e
    | tail _ e ih => exact lt_trans (down e) ih
  exact fun h => (lt_irrefl (height v)) (step h)
abbrev HeightPrecludesCycles := @item_9_5_5_nocycle

abbrev item_9_5_5_c (_ : item_9_5_3 F V) (S : Type) := V → S
abbrev VertexLabeling := @item_9_5_5_c

def item_9_5_5_d {I : Type} (g : item_9_5_3 F V) (c : F → I) := ∀ f, c (g.mate f) = c f
abbrev CompatibleFlowColors := @item_9_5_5_d

structure item_9_5_6 {F' V' : Type} [Finite F'] [Finite V'] (g : item_9_5_3 F V) (h : item_9_5_3 F' V') where
  vertices : V ≃ V'
  flags : F' ≃ F
  boundary : ∀ f, vertices (g.boundary (flags f)) = h.boundary f
  mate : ∀ f, flags (h.mate f) = g.mate (flags f)
abbrev GraphIsomorphism := @item_9_5_6

def item_9_5_6_comp {F' V' F'' V'' : Type} [Finite F'] [Finite V'] [Finite F''] [Finite V'']
    {g : item_9_5_3 F V} {h : item_9_5_3 F' V'} {k : item_9_5_3 F'' V''}
    (a : item_9_5_6 g h) (b : item_9_5_6 h k) : item_9_5_6 g k where
  vertices := a.vertices.trans b.vertices
  flags := b.flags.trans a.flags
  boundary f := (congrArg b.vertices (a.boundary (b.flags f))).trans (b.boundary f)
  mate f := (congrArg a.flags (b.mate f)).trans (a.mate (b.flags f))
abbrev ComposeGraphIsomorphisms := @item_9_5_6_comp

end Manin.ACourseInLogicForMathematicians.Chapter09
