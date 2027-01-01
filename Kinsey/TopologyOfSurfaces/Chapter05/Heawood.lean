import Kinsey.TopologyOfSurfaces.Chapter05.Coloring
import Kinsey.TopologyOfSurfaces.Chapter05.Meshes
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.FieldSimp

namespace Kinsey.TopologyOfSurfaces.Chapter05
open Finset
noncomputable section

def root (χ : ℤ) := (7 + Real.sqrt (49 - 24 * (χ : ℝ))) / 2
def definition_5_24 (χ : ℤ) := ⌊root χ⌋₊
abbrev Heawood := definition_5_24

theorem p119_l16 (χ : ℤ) (n : ℕ) : n ≤ Heawood χ ↔ (n : ℝ) ≤ root χ :=
  Nat.le_floor_iff (by unfold root; positivity)
abbrev GreatestIntegerCriterion := p119_l16

private lemma entry (χ : ℤ) (k : ℕ)
    (h : (2*(k : ℝ)-7)^2 ≤ 49 - 24 * (χ : ℝ))
    (h' : 49 - 24 * (χ : ℝ) < (2*(k : ℝ)-5)^2) (hk : 3 ≤ k) :
    Heawood χ = k := by
  apply (Nat.floor_eq_iff (by unfold root; positivity : 0 ≤ root χ)).mpr
  have lo := Real.le_sqrt_of_sq_le h
  have hk' : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hi := (Real.sqrt_lt' (by linarith : (0 : ℝ) < 2*k-5)).mpr h'
  unfold root
  constructor <;> linarith

theorem table_5_3 :
    Heawood 2 = 4 ∧ Heawood 1 = 6 ∧ Heawood 0 = 7 ∧
    Heawood (-1) = 7 ∧ Heawood (-2) = 8 := by
  refine ⟨?_,?_,?_,?_,?_⟩ <;> apply entry <;> norm_num
abbrev HeawoodValues := table_5_3

theorem p120_l14 {χ : ℤ} (hc : χ ≤ 0) :
    7 ≤ Heawood χ ∧ 6 * ((Heawood χ : ℤ) + 1 - χ) <
      ((Heawood χ : ℤ) + 1) * Heawood χ := by
  have hc' : (χ : ℝ) ≤ 0 := by exact_mod_cast hc
  have h₁ : (7 : ℝ) ≤ Real.sqrt (49 - 24 * (χ : ℝ)) :=
    Real.le_sqrt_of_sq_le (by linarith)
  have lb : 7 ≤ Heawood χ := (p119_l16 _ _).mpr (by unfold root; norm_num; linarith)
  have lt : root χ < (Heawood χ : ℝ) + 1 := Nat.lt_floor_add_one _
  unfold root at lt
  have h₂ := Real.lt_sq_of_sqrt_lt
    (show Real.sqrt (49 - 24 * (χ : ℝ)) < 2 * (Heawood χ : ℝ) - 5 by linarith)
  have h₃ : 6 * ((Heawood χ : ℝ) + 1 - χ) < ((Heawood χ : ℝ)+1) * Heawood χ :=
    by nlinarith
  exact ⟨lb,by exact_mod_cast h₃⟩
abbrev StrictThresholdAfterFloor := @p120_l14

theorem theorem_5_25_incidence {V E F : Type} [DecidableEq V] [DecidableEq E] [DecidableEq F]
    [Fintype V] [Fintype E] [Fintype F] (M : RegionData V E F) (h : M.chi ≤ 1) :
    M.p115_l24.Colorable (Heawood M.chi) := by
  by_cases pos : 0 < M.chi
  · rw [show M.chi = 1 by omega,table_5_3.2.1]
    exact M.theorem_5_23_incidence pos
  obtain ⟨lo,lt⟩ := p120_l14 (le_of_not_gt pos)
  apply M.p120_l10 _ (by omega)
  intro n hn
  have gap : 0 ≤ (n : ℤ) - Heawood M.chi - 1 := by omega
  have lower : 0 ≤ (Heawood M.chi : ℤ) - 6 := by omega
  nlinarith [mul_nonneg gap lower]
abbrev NonsphericalHeawoodIncidenceBound := @theorem_5_25_incidence

theorem lemma_5_21_reduced (v e f : ℕ) (hf : 0 < f) (h : 3*v ≤ 2*e) :
    2*(e : ℝ)/f ≤ 6 * (1 - (euler v e f : ℝ)/f) := by
  have pos : 0 < (f : ℝ) := by exact_mod_cast hf
  have h' : 3*(v : ℝ) ≤ 2*e := by exact_mod_cast h
  unfold euler
  push_cast
  field_simp
  linarith
abbrev JunctionBoundForReducedMaps := lemma_5_21_reduced

def foldedRim : RegionData Bool Unit Unit where
  vertex := fun _ b => b
  country := fun _ _ => ()
  primal := by
    refine ⟨⟨false⟩,fun x y p hp => ?_⟩
    have h : p false = p true := hp () (mem_univ _)
    cases x <;> cases y <;> simp [h]
  dual := ⟨⟨()⟩,fun x y p _ => congrArg p (Subsingleton.elim x y)⟩
  circuit := fun _ _ _ h => (h.1 rfl).elim

theorem lemma_5_21_counterexample :
    foldedRim.chi = 2 ∧ ¬ (2*(1 : ℝ)/1 ≤ 6 * (1 - (foldedRim.chi : ℝ)/1)) := by
  have h : foldedRim.chi = 2 := by simpa [RegionData.chi,euler] using figure_5_15
  rw [h]
  norm_num
abbrev SphereBigonViolatesUnrestrictedEstimate := lemma_5_21_counterexample

theorem p118_l05 {V E F : Type} [DecidableEq V] [DecidableEq E] [DecidableEq F]
    [Fintype V] [Fintype E] [Fintype F] (M : RegionData V E F)
    (h : Relation.EqvGen Move ⟨Fintype.card V,Fintype.card E,Fintype.card F⟩ ⟨1,2,1⟩) :
    M.p115_l24.Colorable 7 := by
  apply M.theorem_5_22_incidence
  exact (p112_l09 h).trans (by decide)
abbrev SevenColorsAfterSquareDiagramReduction := @p118_l05

theorem p116_l33 (F E : Type) [Fintype E] [Fintype F] [DecidableEq F]
    (d : Links F E) :
    ∑ x : F, (univ.filter fun i : E × Bool => d i.1 i.2 = x).card = 2 * Fintype.card E := by
  have h := card_eq_sum_card_fiberwise (s := univ) (t := univ)
    (f := fun i : E × Bool => d i.1 i.2) (fun _ _ => mem_univ _)
  simpa [mul_comm] using h.symm
abbrev TotalCountrySideOccurrences := p116_l33

-- `junctions` (three edge ends at every vertex) added because of Errata Kinsey-005
theorem lemma_5_21_corrected {V E F : Type} [DecidableEq V] [DecidableEq F]
    [Fintype V] [Fintype E] [Fintype F] (M : RegionData V E F)
    (junctions : ∀ v, 3 ≤ (univ.filter fun i : E × Bool => M.vertex i.1 i.2 = v).card) :
    2*(Fintype.card E : ℝ)/Fintype.card F ≤ 6 * (1 - (M.chi : ℝ)/Fintype.card F) := by
  letI : Nonempty F := M.dual.1
  refine lemma_5_21_reduced _ _ _ Fintype.card_pos ?_
  have h := sum_le_sum fun v (_ : v ∈ univ) => junctions v
  rw [p116_l33 V E M.vertex,sum_const,card_univ,smul_eq_mul] at h
  omega
abbrev JunctionBoundForMaps := @lemma_5_21_corrected

inductive Neighbor
  | kentucky | virginia | carolina | georgia | alabama | mississippi | arkansas | missouri
  deriving DecidableEq

open Neighbor in
theorem figure_5_28 :
    let border : Fin 8 → Neighbor :=
      ![kentucky,virginia,carolina,georgia,alabama,mississippi,arkansas,missouri]
    (univ.image border).card = 8 ∧
    (univ.image fun i => ({border i,border (i+1)} : Finset _)).card = 8 := by decide
abbrev EightDistinctTennesseeContacts := figure_5_28

theorem p116_l09 : (⊥ : SimpleGraph Unit).Colorable 1 :=
  by simpa using (⊥ : SimpleGraph Unit).colorable_of_fintype
abbrev OneCountryOneColor := p116_l09

theorem p116_l14 {A B : Type} (G : SimpleGraph A) (H : SimpleGraph B)
    (e : A ≃ B) (he : ∀ a b, G.Adj a b ↔ H.Adj (e a) (e b)) (n : ℕ) :
    G.Colorable n ↔ H.Colorable n := by
  constructor
  · rintro ⟨c⟩
    refine ⟨SimpleGraph.Coloring.mk (fun b => c (e.symm b)) (fun {x y} h => c.valid ?_)⟩
    exact (he _ _).mpr (by simpa using h)
  · rintro ⟨c⟩
    exact ⟨SimpleGraph.Coloring.mk (fun a => c (e a)) fun {_ _} h => c.valid ((he _ _).mp h)⟩
abbrev TransportRegionColoring := @p116_l14

def contacts {m n : ℕ} (L : Chapter04.Mesh m n) : SimpleGraph (Fin n) where
  Adj a b := a ≠ b ∧ ∃ i, a ∈ L i ∧ b ∈ L i
  symm := ⟨fun _ _ ⟨h,i,ha,hb⟩ => ⟨h.symm,i,hb,ha⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private lemma sharp {m n : ℕ} (L : Chapter04.Mesh m n)
    (full : ∀ a b : Fin n, a ≠ b → ∃ i, a ∈ L i ∧ b ∈ L i) (k : ℕ) :
    (contacts L).Colorable k ↔ n ≤ k := by
  constructor
  · rintro ⟨c⟩
    have inj : Function.Injective c := fun {a b} eq =>
      Classical.byContradiction fun h => c.valid (show (contacts L).Adj a b from
        ⟨h,full a b h⟩) eq
    simpa using Fintype.card_le_of_injective c inj
  · intro h
    exact SimpleGraph.Colorable.mono h (by simpa using (contacts L).colorable_of_fintype)

theorem figure_5_30 (k : ℕ) : (contacts cyclicSeven).Colorable k ↔ 7 ≤ k :=
  sharp _ (by decide) k
abbrev SevenMutuallyAdjacentCountries := figure_5_30

theorem figure_5_31 (k : ℕ) : (contacts tetra).Colorable k ↔ 4 ≤ k :=
  sharp _ (by decide) k
abbrev FourMutuallyAdjacentCountries := figure_5_31

theorem exercise_5_19_incidence (k : ℕ) : (contacts Chapter04.mesh₃).Colorable k ↔ 6 ≤ k :=
  sharp _ (by decide) k
abbrev SixCountryDual := exercise_5_19_incidence

theorem exercise_5_18_incidence {k : ℕ} (h : (contacts twistedEight).Colorable k) : 6 ≤ k := by
  let f : Fin 6 → Fin 8 := ![0,1,2,3,5,6]
  have full : ∀ a b, a ≠ b → f a ≠ f b ∧
      ∃ i, f a ∈ twistedEight i ∧ f b ∈ twistedEight i := by decide
  obtain ⟨c⟩ := h
  have inj : Function.Injective (c ∘ f) := by
    intro a b he
    exact Classical.byContradiction fun hn => c.valid
      (show (contacts twistedEight).Adj (f a) (f b) from full a b hn) he
  simpa using Fintype.card_le_of_injective _ inj
abbrev SixCliqueInEightVertexExample := @exercise_5_18_incidence

theorem exercise_5_20_incidence (k : ℕ) :
    (contacts (fun i : Fin 9 => Chapter04.mesh₃ i.succ)).Colorable k ↔ 6 ≤ k :=
  sharp _ (by decide) k
abbrev PuncturedSixCountryDual := exercise_5_20_incidence

end
end Kinsey.TopologyOfSurfaces.Chapter05
