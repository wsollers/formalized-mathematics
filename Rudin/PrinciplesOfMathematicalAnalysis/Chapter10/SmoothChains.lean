import Rudin.PrinciplesOfMathematicalAnalysis.Chapter10.Chains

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

variable {m : ℕ} {T : (R n) → R m} {E : Set (R n)} {W : Set (R m)}

def definition_10_30 (W : Set (R m)) (Φ : (R k) → R m) : Prop :=
  IsOpen W ∧ MapsTo Φ (Q k) W ∧ ∀ x ∈ Q k, ContDiffAt ℝ 2 Φ x
noncomputable abbrev SmoothSimplex := @definition_10_30

theorem definition_10_30_image (o : IsOpen E) (w : IsOpen W) (c : ContDiffOn ℝ 2 T E)
    (h : MapsTo T E W) (p : Fin (k+1) → R n) (s : MapsTo (S p) (Q k) E) :
    definition_10_30 W (T ∘ S p) := by
  refine ⟨w,h.comp s,fun x hx => (c.contDiffAt (o.mem_nhds (s hx))).comp x ?_⟩
  unfold definition_10_26_simplex
  fun_prop
noncomputable abbrev SmoothSimplexImage := @definition_10_30_image

def definition_10_30_chain (W : Set (R m)) (C : List (ℤˣ × ((R k) → R m))) : Prop :=
  ∀ z ∈ C, definition_10_30 W z.2
noncomputable abbrev SmoothChain := @definition_10_30_chain

def definition_10_30_integral (C : List (ℤˣ × ((R k) → R n)))
    (A : (Fin k → Fin n) → (R n) → ℝ) :=
  (C.map fun z => ((z.1 : ℤ) : ℝ) * F A (Q k) z.2).sum
noncomputable abbrev SmoothChainIntegral := @definition_10_30_integral

def definition_10_30_transform (T : (R n) → R m) (C : List (ℤˣ × (Fin (k+1) → R n))) :=
  C.map fun z => (z.1,T ∘ S z.2)
noncomputable abbrev TransformAffineChain := @definition_10_30_transform

def definition_10_30_face (j : Fin (k+2)) := S (V (k+1) ∘ j.succAbove)
noncomputable abbrev StandardFace := @definition_10_30_face

def definition_10_30_boundary (Φ : (R (k+1)) → R n) :=
  List.ofFn fun j : Fin (k+2) => ((-1:ℤˣ)^j.val, Φ ∘ definition_10_30_face j)
noncomputable abbrev SmoothSimplexBoundary := @definition_10_30_boundary

theorem helper_affine_compose (a : definition_10_26 T) (p : Fin (k+1) → R n) :
    T ∘ S p = S (T ∘ p) := by
  obtain ⟨L,t⟩ := a
  funext x
  rw [comp_apply,helper_weights_affine,helper_weights_affine,t,map_sum]
  simp only [comp_apply,show ∀ i, T (p i) = T 0 + L (p i) from fun i => t _,
    smul_add,Finset.sum_add_distrib,← Finset.sum_smul,helper_weights_sum,one_smul,map_smul]
noncomputable abbrev ComposeAffineSimplex := @helper_affine_compose

theorem definition_10_30_restrict (p : Fin (k+2) → R n) (j : Fin (k+2)) :
    S p ∘ definition_10_30_face j = S (p ∘ j.succAbove) := by
  have a : definition_10_26 (S p) := by
    obtain ⟨L,b,_⟩ := definition_10_26_linear p
    exact ⟨L,fun x => by rw [(definition_10_26_vertices p).1,b]⟩
  have h : S p ∘ V (k+1) = p := by
    funext i
    refine Fin.cases ?_ (fun l => ?_) i
    · exact (definition_10_26_vertices p).1
    exact (definition_10_26_vertices p).2 l
  rw [definition_10_30_face,helper_affine_compose a,← comp_assoc,h]
noncomputable abbrev AffineFaceRestriction := @definition_10_30_restrict

theorem definition_10_30_compat (T : (R n) → R m) (p : Fin (k+2) → R n) :
    definition_10_30_boundary (T ∘ S p) = definition_10_30_transform T (definition_10_29 p) := by
  unfold definition_10_30_boundary definition_10_30_transform definition_10_29
  rw [List.map_ofFn]
  congr 1
  funext j
  rw [comp_apply,comp_assoc,definition_10_30_restrict]
noncomputable abbrev BoundaryOfTransformedSimplex := @definition_10_30_compat

def definition_10_30_total (C : List (ℤˣ × ((R (k+1)) → R n))) :=
  C.flatMap fun z => (definition_10_30_boundary z.2).map fun w => (z.1*w.1,w.2)
noncomputable abbrev SmoothChainBoundary := @definition_10_30_total

theorem definition_10_30_maps (j : Fin (k+2)) :
    MapsTo (definition_10_30_face j) (Q k) (Q (k+1)) := by
  intro x hx
  rw [definition_10_30_face,helper_weights_affine,example_10_4_tetrahedron,
    ← Finset.univ.centerMass_eq_of_sum_1 _ (helper_weights_sum x)]
  refine Finset.univ.centerMass_mem_convexHull
    (fun i _ => (helper_weights_nonneg x).mp hx i)
    ((helper_weights_sum x).symm ▸ zero_lt_one) ?_
  intro i _
  simp only [comp_apply]
  generalize j.succAbove i = l
  cases l using Fin.cases with
  | zero => simp [helper_vertices]
  | succ i => exact Set.mem_insert_of_mem _ ⟨i,by simp [helper_vertices]⟩
noncomputable abbrev FaceInSimplex := @definition_10_30_maps

theorem definition_10_30_regular {Φ : (R (k+1)) → R m} (h : definition_10_30 W Φ) :
    definition_10_30_chain W (definition_10_30_boundary Φ) := by
  intro z hz
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hz
  refine ⟨h.1,h.2.1.comp (definition_10_30_maps j),fun x hx =>
    (h.2.2 _ (definition_10_30_maps j hx)).comp x ?_⟩
  unfold definition_10_30_face definition_10_26_simplex
  fun_prop
noncomputable abbrev SmoothBoundaryChain := @definition_10_30_regular

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter10
