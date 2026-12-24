import Lebl.TastyBitsOfSeveralComplexVariables.Chapter03.ConvexExtension
import Lebl.TastyBitsOfSeveralComplexVariables.Chapter03.Spheres

/-!
# The radial Cauchy formula for the two-ball (Exercise 3.4.3, p. 128)

Use Corollary 3.4.2 to obtain an extension before evaluating the
Cauchy integral on each radial disc. The integral therefore recovers
a single jointly holomorphic function, even at the common center.
-/

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter03
open Complex Filter Metric Set Chapter01 Chapter02 InnerProductSpace
open scoped Real Topology ContDiff

-- Proposition 2.3.2 carries each complex tangent to a complex tangent.
-- The chain rule for the local representatives then transports the
-- tangential CR equations as well.
private lemma pullbackCR {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [CompleteSpace X] [NormedAddCommGroup Y] [NormedSpace ℂ Y] {M : Set X} {N : Set Y}
    {g : Y → ℂ} (L : X →L[ℂ] Y) (smooth : Hypersurface ∞ M) (maps : MapsTo L M N)
    (cr : SmoothCR N g) : SmoothCR M (g ∘ L) := by
  refine ⟨smooth,fun x hx => ?_⟩
  obtain ⟨G,⟨regular,trace⟩,eq⟩ := cr.2 _ (maps hx)
  let T := L.restrictScalars ℝ
  have near : regularNear ∞ L x := ⟨univ,univ_mem,isOpen_univ,T.contDiff.contDiffOn⟩
  refine ⟨G ∘ L,⟨regular.comp near,?_⟩,?_⟩
  · exact (L.continuous.continuousAt.eventually trace).mono fun _ h m => h (maps m)
  intro r level v tangent
  obtain ⟨s,defining⟩ := cr.1 _ (maps hx)
  have image : L v ∈ ComplexTangent s (L x) := by
    have tangentMap := proposition_2_3_2_inclusion level defining L.differentiableAt maps
    rw [ContinuousLinearMap.fderiv] at tangentMap
    exact tangentMap tangent
  obtain ⟨_,mem,_,hG⟩ := regular
  have dG := (hG.contDiffAt mem).differentiableAt (by simp)
  have result := eq s defining (L v) image
  have chain : fderiv ℝ (G ∘ L) x = (fderiv ℝ G (L x)).comp T :=
    (dG.hasFDerivAt.comp x T.hasFDerivAt).fderiv
  unfold p111_l11
  rw [chain]
  simpa [T,p111_l11] using result

local notation "TwoSpace" => EuclideanSpace ℂ (Fin 2)

-- Work in the coordinates of Corollary 3.4.2. The inverse image of
-- the Euclidean ball under L is the same domain in the product norm.
private lemma ballInCoordinates (L : Space 2 ≃L[ℂ] TwoSpace) :
    p058_l55 true (L ⁻¹' ball 0 1) := by
  letI : InnerProductSpace ℝ TwoSpace := InnerProductSpace.complexToReal
  let V := ball (0 : TwoSpace) 1
  let U := L ⁻¹' V
  let T : Space 2 ≃L[ℝ] TwoSpace :=
    { toFun := L
      invFun := L.symm
      left_inv := L.symm_apply_apply
      right_inv := L.apply_symm_apply
      map_add' := L.map_add
      map_smul' := fun a x => L.map_smul_of_tower a x
      continuous_toFun := L.continuous
      continuous_invFun := L.symm.continuous }
  have strong := example_2_2_8 TwoSpace
  have eq : U = L.symm '' V := (L.symm.toHomeomorph.image_eq_preimage_symm V).symm
  have op : IsOpen U := isOpen_ball.preimage L.continuous
  have connected : IsConnected U := by
    rw [eq]
    exact strong.1.2.image L.symm L.symm.continuous.continuousOn
  have bounded : Bornology.IsBounded U := by
    rw [eq]
    exact ((isCompact_closedBall _ _).image L.symm.continuous).isBounded.subset
      (image_mono ball_subset_closedBall)
  have curvature (x) (hx : x ∈ frontier U) : definition_2_2_7 true U x := by
    have mem : L x ∈ frontier V := by
      change x ∈ L.toHomeomorph ⁻¹' frontier V
      rw [L.toHomeomorph.preimage_frontier]
      exact hx
    exact pull_curvature T.toHomeomorph T T.contDiff (fun _ => T.hasFDerivAt)
      (strong.2.2.2 _ mem)
  refine ⟨⟨op,connected⟩,⟨op,?_⟩,fun _ => bounded,curvature⟩
  intro p hp
  obtain ⟨_,r,orient,_⟩ := curvature p hp
  exact ⟨r,orient⟩

private lemma twoBallExtension {g : TwoSpace → ℂ} (cr : SmoothCR (sphere 0 1) g) :
    ∃ G, DiffContOnCl ℂ G (ball 0 1) ∧ EqOn G g (sphere 0 1) := by
  let L : Space 2 ≃L[ℂ] TwoSpace := (PiLp.continuousLinearEquiv 2 ℂ (fun _ => ℂ)).symm
  let U := L ⁻¹' ball 0 1
  have strong : p058_l55 true U := ballInCoordinates L
  have boundary : frontier U = L ⁻¹' sphere 0 1 := by
    rw [show frontier U = L.toHomeomorph ⁻¹' frontier (ball 0 1) from
      (L.toHomeomorph.preimage_frontier _).symm,frontier_ball _ one_ne_zero]
    rfl
  have smooth : Hypersurface ∞ (frontier U) := by
    intro p hp
    obtain ⟨r,orient⟩ := strong.2.1.2 p hp
    exact ⟨r,orient.1⟩
  have maps : MapsTo L (frontier U) (sphere 0 1) := fun _ h => by rw [boundary] at h; exact h
  have data := pullbackCR L.toContinuousLinearMap smooth maps cr
  obtain ⟨F,continuous,holo,agree⟩ := corollary_3_4_2 (le_refl 2) strong data
  have back : MapsTo L.symm (ball 0 1) U := fun y hy => by
    change L (L.symm y) ∈ ball 0 1
    rwa [L.apply_symm_apply]
  refine ⟨F ∘ L.symm,⟨holo.comp L.symm.differentiable.differentiableOn back,
    continuous.comp L.symm.continuous.continuousOn (back.closure L.symm.continuous)⟩,?_⟩
  intro y hy
  have point : L.symm y ∈ frontier U := by
    rw [boundary,mem_preimage,L.apply_symm_apply]
    exact hy
  simpa using (show F (L.symm y) = g (L (L.symm y)) from agree point)

-- At the origin use the first coordinate disc. Elsewhere normalize
-- x to obtain the unit vector on its complex radius.
def radialDirection (x : TwoSpace) : TwoSpace :=
  if x = 0 then EuclideanSpace.single 0 1 else (‖x‖ : ℂ)⁻¹ • x

private lemma radialCoordinates (x : TwoSpace) :
    ‖radialDirection x‖ = 1 ∧ (‖x‖ : ℂ) • radialDirection x = x := by
  by_cases zero : x = 0
  · simp [zero,radialDirection]
  have nz : (‖x‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr zero
  rw [radialDirection,if_neg zero]
  exact ⟨norm_smul_inv_norm zero,smul_inv_smul₀ nz x⟩

/-- Integrate the boundary data on the unit circle in the complex
line through x. At a boundary point use the prescribed trace itself. -/
def radialCauchyExtension (f : TwoSpace → ℂ) (x : TwoSpace) : ℂ :=
  if ‖x‖ < 1 then
    (2 * π * I : ℂ)⁻¹ * ∮ z in C(0,1), f (z • radialDirection x) / (z - (‖x‖ : ℂ))
  else f x

/-- Exercise 3.4.3, p. 128. The explicit radial formula is jointly
holomorphic and continuous up to the sphere. On any radius the same
formula is valid with the corresponding complex parameter. -/
theorem exercise_3_4_3 {f : TwoSpace → ℂ} (cr : SmoothCR (sphere 0 1) f) :
    DiffContOnCl ℂ (radialCauchyExtension f) (ball 0 1) ∧
    EqOn (radialCauchyExtension f) f (sphere 0 1) ∧
    ∀ v : TwoSpace, ‖v‖ = 1 → ∀ t : ℂ, ‖t‖ < 1 →
      radialCauchyExtension f (t • v) = (2 * π * I : ℂ)⁻¹ * ∮ z in C(0,1), f (z • v) / (z-t) := by
  obtain ⟨F,regular,trace⟩ := twoBallExtension cr
  have values : EqOn (radialCauchyExtension f) f (sphere 0 1) := by
    intro x hx
    rw [mem_sphere,dist_zero_right] at hx
    simp [radialCauchyExtension,hx]
  have agrees : EqOn (radialCauchyExtension f) F (closure (ball 0 1)) := by
    intro x hx
    rw [closure_ball _ one_ne_zero,mem_closedBall,dist_zero_right] at hx
    rcases hx.eq_or_lt with boundary | interior
    · have mem : x ∈ sphere 0 1 := by simpa [mem_sphere] using boundary
      exact (values mem).trans (trace mem).symm
    obtain ⟨unit,point⟩ := radialCoordinates x
    have t : ‖(‖x‖ : ℂ)‖ < 1 := by simpa using interior
    have formula := exercise_3_4_3_recovery regular trace unit t
    rw [radialCauchyExtension,if_pos interior,← formula,point]
  have filled : DiffContOnCl ℂ (radialCauchyExtension f) (ball 0 1) :=
    ⟨regular.differentiableOn.congr (agrees.mono subset_closure),regular.continuousOn.congr agrees⟩
  exact ⟨filled,values,fun _ unit _ inside => exercise_3_4_3_recovery filled values unit inside⟩
abbrev TwoBallCauchyFormula := @exercise_3_4_3

end Lebl.TastyBitsOfSeveralComplexVariables.Chapter03
