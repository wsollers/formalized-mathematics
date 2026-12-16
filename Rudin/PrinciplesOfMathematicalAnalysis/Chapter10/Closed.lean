import Rudin.PrinciplesOfMathematicalAnalysis.Chapter10.Independence
import Rudin.PrinciplesOfMathematicalAnalysis.Chapter10.Squared

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter10
open Filter Topology Set
noncomputable section

open MeasureTheory Function
local notation "R" n:max => Fin n → ℝ
variable {k n : ℕ}
local notation "vec" i:max => (Pi.single i (1 : ℝ))
local notation "Q" => example_10_4_simplex

local notation "S" => definition_10_26_simplex
local notation "J" => definition_10_11_jacobian
local notation "F" => definition_10_11_integral
variable {p : Fin (k+1) → R n}

variable {A : (Fin k → Fin n) → (R n) → ℝ}
local notation "V" => helper_vertices

local notation "face" => definition_10_30_face
local notation "d" => definition_10_18
local notation "Jm" => definition_10_14_sign
variable {f : (R (k+1)) → ℝ}

local notation "Cint" => definition_10_30_integral
local notation "bd" => definition_10_30_total
local notation "chain" => definition_10_30_chain
local notation "eqf" => definition_10_13
variable {E : Set (R n)} {C : List (ℤˣ × ((R (k+1)) → R n))}
variable {B : (Fin (k+1) → Fin n) → (R n) → ℝ}

def definition_10_34 (E : Set (R n)) (B : (Fin (k+1) → Fin n) → (R n) → ℝ) :=
  IsOpen E ∧ ∃ A : (Fin k → Fin n) → (R n) → ℝ, (∀ I, ContDiffOn ℝ 1 (A I) E) ∧ eqf E B (d A)
noncomputable abbrev ExactForm := @definition_10_34

def definition_10_34_closed (E : Set (R n)) (A : (Fin k → Fin n) → (R n) → ℝ) :=
  IsOpen E ∧ (∀ I, ContDiffOn ℝ 1 (A I) E) ∧ eqf E (d A) 0
noncomputable abbrev ClosedForm := @definition_10_34_closed

theorem helper_boundary_chain (h : chain E C) : chain E (bd C) := by
  intro z hz
  obtain ⟨y,b,v⟩ := List.mem_flatMap.mp hz
  obtain ⟨w,q,rfl⟩ := List.mem_map.mp v
  exact definition_10_30_regular (h y b) w q
noncomputable abbrev RegularTotalBoundary := @helper_boundary_chain

theorem helper_equal_integrals {D : List (ℤˣ × ((R k) → R n))}
    {H : (Fin k → Fin n) → (R n) → ℝ} (h : chain E D) (e : eqf E A H) :
    Cint D A = Cint D H := by
  unfold definition_10_30_integral
  congr 1
  refine List.map_congr_left fun z hz => ?_
  have p := h z hz
  exact congrArg (((z.1 : ℤ) : ℝ) * ·) (e _ _ (.inr rfl) p.2.1
    (fun x hx => (p.2.2 x hx).of_le (by decide)))
noncomputable abbrev EqualFormsOnChain := @helper_equal_integrals

theorem helper_zero_chain (D : List (ℤˣ × ((R k) → R n))) : Cint D 0 = 0 := by
  induction D with
  | nil => rfl
  | cons z D ih =>
    unfold definition_10_30_integral at *
    rw [List.map_cons,List.sum_cons,ih]
    simp [definition_10_11_integral]
noncomputable abbrev ZeroFormOnChain := @helper_zero_chain

theorem remarks_10_35_b (h : chain E C) (a : ∀ I, ContDiffOn ℝ 1 (A I) E)
    (e : eqf E B (d A)) : Cint C B = Cint (bd C) A :=
  (helper_equal_integrals h e).trans (theorem_10_33 h a)
noncomputable abbrev ExactBoundaryFormula := @remarks_10_35_b

theorem remarks_10_35_same {D : List (ℤˣ × ((R (k+1)) → R n))}
    (h : chain E C) (j : chain E D) (e : definition_10_34 E B)
    (p : ∀ A : (Fin k → Fin n) → (R n) → ℝ, (∀ I, ContinuousOn (A I) E) →
      Cint (bd C) A = Cint (bd D) A) : Cint C B = Cint D B := by
  obtain ⟨_,A,a,b⟩ := e
  rw [remarks_10_35_b h a b,remarks_10_35_b j a b]
  exact p _ fun I => (a I).continuousOn
noncomputable abbrev SameBoundaryExactIntegrals := @remarks_10_35_same

theorem remarks_10_35_cycle (h : chain E C) (e : definition_10_34 E B)
    (p : ∀ A : (Fin k → Fin n) → (R n) → ℝ, (∀ I, ContinuousOn (A I) E) →
      Cint (bd C) A = 0) : Cint C B = 0 := by
  obtain ⟨_,A,a,b⟩ := e
  rw [remarks_10_35_b h a b]
  exact p _ fun I => (a I).continuousOn
noncomputable abbrev ExactVanishesOnCycles := @remarks_10_35_cycle

theorem remarks_10_35_c (h : chain E C) (a : definition_10_34_closed E A) :
    Cint (bd C) A = 0 := by
  rw [← theorem_10_33 h a.2.1,helper_equal_integrals h a.2.2,helper_zero_chain]
noncomputable abbrev ClosedVanishesOnBoundaries := @remarks_10_35_c

theorem remarks_10_35_d {D : List (ℤˣ × ((R (k+2)) → R n))}
    (h : chain E D) (o : IsOpen E) (a : ∀ I, ContDiffOn ℝ 2 (A I) E) :
    Cint (bd (bd D)) A = 0 := by
  have c (I) : ContDiffOn ℝ 1 (d A I) E := by
    intro x hx
    exact ((((a _).contDiffAt (o.mem_nhds hx)).fderiv_right (m := 1) le_rfl).clm_apply
      contDiffAt_const).contDiffWithinAt
  rw [← theorem_10_33 (helper_boundary_chain h) (A := A) (fun I => (a I).of_le (by decide)),
    ← theorem_10_33 h c,helper_equal_integrals h (theorem_10_20_b o a),helper_zero_chain]
noncomputable abbrev BoundarySquaredSmooth := @remarks_10_35_d

theorem helper_chain_compact {D : List (ℤˣ × ((R k) → R n))} (h : chain E D) :
    ∃ K : Set (R n), IsCompact K ∧ K ⊆ E ∧ ∀ z ∈ D, MapsTo z.2 (Q k) K := by
  induction D with
  | nil => exact ⟨∅,isCompact_empty,empty_subset _,by simp⟩
  | cons z D ih =>
    obtain ⟨K,c,b,p⟩ := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    have v := h z (by simp)
    have w : ContinuousOn z.2 (Q k) := fun x hx => (v.2.2 x hx).continuousAt.continuousWithinAt
    refine ⟨z.2 '' Q k ∪ K,(example_10_4_compact.image_of_continuousOn w).union c,
      union_subset v.2.1.image_subset b,?_⟩
    intro y hy x hx
    rcases List.mem_cons.mp hy with rfl|u
    · exact Or.inl (mem_image_of_mem _ hx)
    exact Or.inr (p y u hx)
noncomputable abbrev CompactChainCarrier := @helper_chain_compact

theorem remarks_10_35_boundary {D : List (ℤˣ × ((R (k+2)) → R n))}
    (h : chain E D) (a : ∀ I, ContinuousOn (A I) E) : Cint (bd (bd D)) A = 0 := by
  have j := helper_boundary_chain (helper_boundary_chain h)
  obtain ⟨K,b,r,m⟩ := helper_chain_compact j
  haveI := isCompact_iff_compactSpace.mp b
  refine helper_chain_dense (D := []) (fun z hz => ⟨m z hz,fun x hx =>
    ((j z hz).2.2 x hx).of_le (by decide)⟩) (by simp) ?_ (fun I => (a I).mono r)
  intro B c
  apply remarks_10_35_d (E := univ) _ isOpen_univ (fun I => (c I).contDiffOn)
  exact fun z hz => ⟨isOpen_univ,mapsTo_univ _ _,(h z hz).2.2⟩
noncomputable abbrev BoundarySquared := @remarks_10_35_boundary

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter10
