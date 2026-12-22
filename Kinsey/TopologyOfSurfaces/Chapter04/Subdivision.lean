import Kinsey.TopologyOfSurfaces.Chapter04.Triangles
import Mathlib.Data.Fin.VecNotation

namespace Kinsey.TopologyOfSurfaces.Chapter04
open Function Set

variable {V E F : Type*}

/-- Before subdivision different occurrences of an edge can have the
same label, and its two endpoints need not be distinct. -/
structure Incidences (V E F : Type*) where
  tip : E → Bool → V
  side : F → Fin 3 → E
  corner : F → Fin 3 → V
  cornerAt : F → Fin 3 → Bool → Fin 3
  tipMatchesCorner : ∀ f i b, tip (side f i) b = corner f (cornerAt f i b)
  distinct : ∀ f i, cornerAt f i false ≠ cornerAt f i true
  opposite : ∀ f i b, cornerAt f i b ≠ i

abbrev Flag (F : Type*) := F × Fin 3 × Bool
abbrev NewPoint (V E F : Type*) := V ⊕ E ⊕ F
abbrev NewSide (E F : Type*) := (F × Fin 3) ⊕ (F × Fin 3) ⊕ (E × Bool)

variable (K : Incidences V E F)

def flagLabels (p : Flag F) : V × E × F :=
  (K.tip (K.side p.1 p.2.1) p.2.2,K.side p.1 p.2.1,p.1)

def definition_4_10 : Incidences (NewPoint V E F) (NewSide E F) (Flag F) where
  tip
    | .inl (f,i),false => .inr (.inl (K.side f i))
    | .inl (f,_),true => .inr (.inr f)
    | .inr (.inl (f,i)),false => .inl (K.corner f i)
    | .inr (.inl (f,_)),true => .inr (.inr f)
    | .inr (.inr (e,b)),false => .inl (K.tip e b)
    | .inr (.inr (e,_)),true => .inr (.inl e)
  side p := ![.inl (p.1,p.2.1),.inr (.inl (p.1,K.cornerAt p.1 p.2.1 p.2.2)),
    .inr (.inr (K.side p.1 p.2.1,p.2.2))]
  corner p := ![.inl (flagLabels K p).1,.inr (.inl (flagLabels K p).2.1),.inr (.inr p.1)]
  cornerAt _ := ![fun b : Bool => if b then 2 else 1,fun b : Bool => if b then 2 else 0,
    fun b : Bool => if b then 1 else 0]
  tipMatchesCorner p i b := by
    fin_cases i <;> cases b <;> simp [flagLabels, K.tipMatchesCorner]
  distinct f i := by fin_cases i <;> decide
  opposite f i b := by fin_cases i <;> cases b <;> decide
abbrev BarycentricSubdivision := @definition_4_10

theorem figure_4_37 [Fintype F] : Fintype.card (Flag F) = Fintype.card F * 6 := by
  simp [Flag]
abbrev SixFlagsPerTriangle := @figure_4_37

def regularIncidence : Prop :=
  (∀ e, Injective (K.tip e)) ∧ ∀ f, Injective (K.side f)

theorem p081_l12 (h : regularIncidence K) : Injective (flagLabels K) := by
  rintro ⟨f,i,b⟩ ⟨g,j,c⟩ e
  simp only [flagLabels,Prod.mk.injEq] at e
  obtain ⟨hv,he,rfl⟩ := e
  obtain rfl := h.2 _ he
  obtain rfl := h.1 _ hv
  rfl
abbrev FirstFlagsUniqueForRegularIncidence := @p081_l12

theorem p081_l16 {e : E} {f : F} {i : Fin 3} (hi : K.side f i = e)
    (h : K.tip e false = K.tip e true) : ¬ Injective (flagLabels K) := by
  intro inj
  have he : (f,i,false) = (f,i,true) := inj (by simp [flagLabels,hi,h])
  simp at he
abbrev LoopObstructsFirstSubdivision := @p081_l16

lemma subdivided_regular : regularIncidence (definition_4_10 K) := by
  constructor
  · rintro (⟨f,i⟩ | ⟨f,i⟩ | ⟨e,b⟩) a c h <;>
      cases a <;> cases c <;> simp [definition_4_10] at *
  · intro f i j h
    fin_cases i <;> fin_cases j <;> simp [definition_4_10] at *

theorem p081_l17_flags : Injective (flagLabels (definition_4_10 K)) :=
  p081_l12 _ (subdivided_regular K)
abbrev SecondSubdivisionHasUniqueFlags := @p081_l17_flags

theorem figure_4_39 [Fintype F] (hf : Fintype.card F = 4) :
    Fintype.card (Flag F) = 24 ∧ Fintype.card (Flag (Flag F)) = 144 := by
  norm_num [Flag,hf]
abbrev TorusFanSubdivisionCounts := @figure_4_39

theorem figure_4_36 :
    ¬ Injective (fun _ : Bool => ({0,1,2} : Finset (Fin 3))) :=
  fun hi => Bool.false_ne_true (hi (show ({0,1,2} : Finset (Fin 3)) = {0,1,2} from rfl))
abbrev DuplicateTriangleNames := @figure_4_36

end Kinsey.TopologyOfSurfaces.Chapter04
