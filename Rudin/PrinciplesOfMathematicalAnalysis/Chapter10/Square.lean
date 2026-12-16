import Rudin.PrinciplesOfMathematicalAnalysis.Chapter10.PositiveBoundary
import Rudin.PrinciplesOfMathematicalAnalysis.Chapter10.Transport
import Mathlib.Analysis.Convex.Measure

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

local notation "I" => Icc (0 : R 2) 1

def definition_10_31_union (t : List ((R (k+1)) → R (k+1))) :=
  t.flatMap definition_10_31_image
noncomputable abbrev PiecewisePositiveBoundary := @definition_10_31_union

def definition_10_31_reflection (u : R 2) : R 2 := 1 - u
noncomputable abbrev SquareReflection := @definition_10_31_reflection

local notation "T" => definition_10_31_reflection

theorem definition_10_31_square :
    I = Q 2 ∪ T '' Q 2 := by
  ext x
  constructor
  · intro h
    by_cases a : ∑ i, x i ≤ 1
    · exact Or.inl ⟨h.1,a⟩
    right
    refine ⟨1-x,⟨sub_nonneg.mpr h.2,?_⟩,sub_sub_cancel _ _⟩
    simp [Fin.sum_univ_two] at a ⊢
    linarith
  rintro (h|⟨u,h,rfl⟩)
  · exact example_10_4_cube h
  exact ⟨sub_nonneg.mpr (example_10_4_cube h).2,sub_le_self _ h.1⟩
noncomputable abbrev SquareTriangulation := @definition_10_31_square

theorem definition_10_31_jacobian (x : R 2) :
    (fderiv ℝ T x).det = 1 := by
  have h : HasFDerivAt T (-ContinuousLinearMap.id ℝ (R 2)) x :=
    (hasFDerivAt_id (𝕜 := ℝ) x).const_sub 1
  rw [h.fderiv]
  change LinearMap.det (-LinearMap.id : (R 2) →ₗ[ℝ] (R 2)) = _
  rw [← LinearMap.det_toMatrix']
  simp [Matrix.det_fin_two]
noncomputable abbrev ReflectionJacobian := @definition_10_31_jacobian

theorem helper_simplex_frontier (k : ℕ) : volume (frontier (Q k)) = 0 := by
  have h : Convex ℝ (Q k) := by rw [example_10_4_tetrahedron]; exact convex_convexHull _ _
  exact h.addHaar_frontier volume
noncomputable abbrev NullSimplexFrontier := @helper_simplex_frontier

theorem definition_10_31_disjoint : AEDisjoint volume (Q 2) (T '' Q 2) := by
  apply measure_mono_null _ (helper_simplex_frontier 2)
  rintro x ⟨h,⟨u,g,rfl⟩⟩
  refine ⟨subset_closure h,?_⟩
  intro m
  have a : ∀ᶠ r : ℝ in 𝓝 0, T u + (fun _ => r) ∈ Q 2 := by
    have c : Continuous (fun r : ℝ => T u + (fun _ : Fin 2 => r)) := by fun_prop
    have v : Tendsto (fun r : ℝ => T u + (fun _ : Fin 2 => r)) (𝓝 0) (𝓝 (T u)) := by
      simpa [show (fun _ : Fin 2 => (0 : ℝ)) = 0 from rfl] using c.tendsto 0
    exact v.eventually (mem_interior_iff_mem_nhds.mp m)
  obtain ⟨r,b,p⟩ := ((a.filter_mono (nhdsWithin_le_nhds (s := Ioi 0))).and
    self_mem_nhdsWithin).exists
  have w := b.2
  have z := g.2
  simp [definition_10_31_reflection,Fin.sum_univ_two] at w z
  linarith [show 0 < r from p]
noncomputable abbrev TriangulationNullOverlap := @definition_10_31_disjoint

theorem helper_top_jacobian {g : (R k) → R k} {x : R k} (h : DifferentiableAt ℝ g x)
    (L : Fin k → Fin k) :
    J L g x = J L id (g x) * (fderiv ℝ g x).det := by
  let P : (R k) →L[ℝ] (R k) := ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (L i)
  exact theorem_10_9_chain (P := P) P.differentiableAt h
noncomputable abbrev TopJacobianFactor := @helper_top_jacobian

theorem helper_top_substitution {g : (R k) → R k} (h : InjOn g (Q k))
    (c : ∀ x ∈ Q k, DifferentiableAt ℝ g x)
    (p : ∀ x ∈ interior (Q k), 0 ≤ (fderiv ℝ g x).det)
    (A : (Fin k → Fin k) → (R k) → ℝ) :
    F A (Q k) g = F A (g '' Q k) id := by
  unfold definition_10_11_integral
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume example_10_4_closed.measurableSet
    (f' := fderiv ℝ g) (fun x hx => (c x hx).hasFDerivAt.hasFDerivWithinAt) h]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem example_10_4_closed.measurableSet,
    ae_restrict_of_ae (show ∀ᵐ x ∂volume, x ∉ frontier (Q k) from
      by simpa [ae_iff] using helper_simplex_frontier k)] with x hx b
  have a : x ∈ interior (Q k) := by
    by_contra z; exact b ⟨subset_closure hx,z⟩
  simp only [smul_eq_mul,abs_of_nonneg (p x a),id_eq,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro L _
  rw [helper_top_jacobian (c x hx)]
  ring
noncomputable abbrev PositiveTopSubstitution := @helper_top_substitution

theorem definition_10_31_split (A : (Fin 2 → Fin 2) → (R 2) → ℝ)
    (c : ∀ L, ContinuousOn (A L) I) :
    F A I id = F A (Q 2) id + F A (Q 2) T := by
  have d : Differentiable ℝ T := by unfold definition_10_31_reflection; fun_prop
  have j : Injective T := fun _ _ h => by simpa [definition_10_31_reflection] using h
  have w : IntegrableOn (fun x => ∑ L, A L (id x) * J L id x) I :=
    helper_form_integrable (.inl ⟨0,1,zero_le_one,rfl⟩) (mapsTo_id _)
      (fun _ _ => contDiffAt_id) c
  have b : T '' Q 2 ⊆ I := by rw [definition_10_31_square]; exact subset_union_right
  rw [helper_top_substitution (g := T) j.injOn (fun x _ => d x)
    (fun x _ => by rw [definition_10_31_jacobian]; exact zero_le_one) A]
  unfold definition_10_11_integral
  conv_lhs => rw [definition_10_31_square]
  exact setIntegral_union₀ definition_10_31_disjoint
    (example_10_4_compact.image d.continuous).isClosed.measurableSet.nullMeasurableSet
    (w.mono_set example_10_4_cube) (w.mono_set b)
noncomputable abbrev SquareFormSplit := @definition_10_31_split

theorem definition_10_31_surface {Φ : (R 2) → R n}
    (h : ∀ x ∈ I, ContDiffAt ℝ 1 Φ x)
    (a : (Fin 2 → Fin n) → (R n) → ℝ) (c : ∀ L, ContinuousOn (a L) (Φ '' I)) :
    F a I Φ = F a (Q 2) Φ + F a (Q 2) (Φ ∘ T) := by
  have p (x) (hx : x ∈ I) := (h x hx).differentiableAt one_ne_zero
  have d : Differentiable ℝ T := by unfold definition_10_31_reflection; fun_prop
  have M : MapsTo T (Q 2) I := by
    rw [definition_10_31_square]; exact fun x hx => Or.inr (mem_image_of_mem T hx)
  have b (L) : ContinuousOn (definition_10_21 Φ a L) I := by
    unfold definition_10_21
    apply continuousOn_finsetSum
    intro K _
    refine ((c K).comp (show ContinuousOn Φ I from
      fun x hx => (h x hx).continuousAt.continuousWithinAt) (mapsTo_image _ _)).mul ?_
    apply continuousOn_finsetProd
    intro i _ x hx
    exact ((contDiffAt_pi.mp (h x hx) (K i)).continuousAt_fderiv one_ne_zero).clm_apply
      continuousAt_const |>.continuousWithinAt
  rw [theorem_10_25 (fun x _ => d x) (fun x hx => p _ (M hx))
      example_10_4_closed.measurableSet,
    theorem_10_24 p measurableSet_Icc,
    theorem_10_24 (fun x hx => p x (example_10_4_cube hx)) example_10_4_closed.measurableSet a]
  exact definition_10_31_split _ b
noncomputable abbrev SquareParametrizedSplit := @definition_10_31_surface

local notation "a₁" => (Pi.single (0 : Fin 2) (1:ℝ) : R 2)
local notation "a₂" => (Pi.single (1 : Fin 2) (1:ℝ) : R 2)

theorem definition_10_31_triangles :
    S ![0,a₁,a₂] = id ∧ S ![1,a₂,a₁] = T := by
  constructor <;> funext x i <;> fin_cases i <;>
    simp [definition_10_26_simplex,Fin.sum_univ_two,definition_10_31_reflection]
    <;> ring
noncomputable abbrev SquareTriangleVertices := @definition_10_31_triangles

theorem definition_10_31_perimeter (A : (Fin 1 → Fin 2) → (R 2) → ℝ) :
    definition_10_28_integral
      (definition_10_29 ![0,a₁,a₂] ++ definition_10_29 ![1,a₂,a₁]) A =
    definition_10_28_integral [(1,![0,a₁]),(1,![a₁,1]),(1,![1,a₂]),(1,![a₂,0])] A := by
  rw [definition_10_28_add,definition_10_29_cycle,definition_10_29_cycle]
  have h := definition_10_28_cancel (A := A) (p := ![a₁,a₂])
    (Equiv.swap 0 1) (Equiv.Perm.sign_swap zero_ne_one)
  rw [show ![a₁,a₂] ∘ Equiv.swap (0 : Fin 2) 1 = ![a₂,a₁] by
    funext i; fin_cases i <;> rfl] at h
  simp only [definition_10_28_integral,List.map_cons,List.map_nil,List.sum_cons,
    List.sum_nil,add_zero] at h ⊢
  linarith
noncomputable abbrev SquarePerimeterCancellation := @definition_10_31_perimeter

theorem definition_10_31_param_boundary (Φ : (R 2) → R n) :
    definition_10_30_boundary Φ ++ definition_10_30_boundary (Φ ∘ T) =
      definition_10_30_transform Φ (definition_10_29 ![0,a₁,a₂] ++ definition_10_29 ![1,a₂,a₁]) := by
  have h := definition_10_30_compat Φ ![0,a₁,a₂]
  rw [definition_10_31_triangles.1,comp_id] at h
  rw [h,← definition_10_31_triangles.2,definition_10_30_compat]
  exact (List.map_append).symm
noncomputable abbrev SquareBoundaryTransformation := @definition_10_31_param_boundary

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter10
