import Lebl.TastyBitsOfSeveralComplexVariables.Chapter06.ReducedProduct
import Lebl.TastyBitsOfSeveralComplexVariables.Chapter06.AdaptedCylinder
import Lebl.TastyBitsOfSeveralComplexVariables.Chapter06.UniformEquations

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter06
open Set Filter Chapter01 SheetSelection Polynomial Metric
open scoped Topology
variable {n : ℕ} {X : Set (Space (n+1))} {p : Space (n+1)}

private lemma equationFromProduct {V : Set (Space (n+1))}
    (analytic : Subvariety V X) (pure : p186_l44 X n) (member : p ∈ X) :
    ∃ (f : Space (n+1) → ℂ) (d : ∀ᶠ z in 𝓝 p, DifferentiableAt ℂ f z),
      VanishingIdeal p X = Ideal.span {germ p f d} := by
  obtain ⟨A,s,r,m,P,k,Δ,center,da,db,sp,rp,poly,discr,⟨variety,dim⟩,cut⟩ :=
    AdaptedCylinder.prepare analytic pure member
  let U := ball (0:Space n) s
  let D := ball (0:ℂ) r
  have domain : Chapter00.Domain U := ⟨isOpen_ball,isConnected_ball sp⟩
  obtain ⟨l,Q,dist,simple,zeros⟩ :=
    ReducedProduct.reduced domain ⟨isOpen_ball,isConnected_ball rp⟩ isBounded_ball
      poly variety dim cut discr
  let F := fun z : Space n × ℂ => (Q z.1).eval z.2
  have op : IsOpen (U ×ˢ D) := isOpen_ball.prod isOpen_ball
  have inside := op.eventually_mem (show (0:Space n × ℂ) ∈ U ×ˢ D from
    ⟨mem_ball_self sp,mem_ball_self rp⟩)
  have df : ∀ᶠ z in 𝓝 0, DifferentiableAt ℂ F z :=
    inside.mono fun _ hz => (weier_diff dist D).differentiableAt (op.mem_nhds hz)
  have eq : ∀ᶠ z in 𝓝 0, F z = 0 ↔ A z ∈ X := by
    filter_upwards [inside] with z hz
    let w := (@AdaptedCylinder.split n).symm z
    have same : AdaptedCylinder.split w = z := Equiv.apply_symm_apply _ _
    have tubeMem : w ∈ tube U D := by
      change AdaptedCylinder.split w ∈ U ×ˢ D
      rw [same]
      exact hz
    have atPoint := zeros w tubeMem
    change (Q (base w)).eval (w 0) = 0 ↔ w ∈ tube U D ∧ A (AdaptedCylinder.split w) ∈ X at atPoint
    rw [and_iff_right tubeMem] at atPoint
    change F (AdaptedCylinder.split w) = 0 ↔ _ at atPoint
    rwa [same] at atPoint
  have forward : Tendsto A (𝓝 0) (𝓝 p) := by rw [← center]; exact da.continuous.tendsto _
  have back : Tendsto A.symm (𝓝 p) (𝓝 0) := by
    simpa [← center] using db.continuous.tendsto p
  let f := F ∘ A.symm
  have d : ∀ᶠ z in 𝓝 p, DifferentiableAt ℂ f z :=
    (back.eventually df).mono fun z hz => hz.comp _ (db z)
  refine ⟨f,d,le_antisymm ?_ ?_⟩
  · intro a ha
    obtain ⟨g,dg,rfl⟩ := represent a
    have hol : ∀ᶠ z in 𝓝 0, DifferentiableAt ℂ (g ∘ A) z :=
      (forward.eventually dg).mono fun z h => h.comp _ (da z)
    have vanish : ∀ᶠ z in 𝓝 0, F z = 0 → (g ∘ A) z = 0 :=
      (eq.and (forward.eventually (mem_van.mp ha))).mono fun _ h zero => h.2 (h.1.mp zero)
    obtain ⟨H,dH,e⟩ := ReducedProduct.divide dist
      (p041_l37 domain (of_joint domain.1 discr.1) discr.2.1).2 simple hol vanish
    have dh : ∀ᶠ z in 𝓝 p, DifferentiableAt ℂ (H ∘ A.symm) z :=
      (back.eventually dH).mono fun z h => h.comp _ (db z)
    have factor : g =ᶠ[𝓝 p] fun z => f z * (H ∘ A.symm) z := by
      filter_upwards [back.eventually e] with z hz
      simpa [f,F] using hz
    exact Ideal.mem_span_singleton.mpr ⟨germ p _ dh,Subtype.ext factor.germ_eq⟩
  · apply Ideal.span_le.mpr
    apply singleton_subset_iff.mpr
    apply mem_van.mpr
    filter_upwards [back.eventually eq] with z hz
    simpa [f] using hz.mpr

/-- Exercise 6.6.3. The component product generates the vanishing
ideal, including at singular points. The empty germ has unit ideal. -/
theorem exercise_6_6_3 (h : PureGerm p X n) : (VanishingIdeal p X).IsPrincipal := by
  obtain ⟨V,Y,hp,analytic,same,pure⟩ := h
  rw [← p183_l40 same]
  by_cases member : p ∈ Y
  · obtain ⟨f,d,e⟩ := equationFromProduct analytic pure member
    exact ⟨_,e⟩
  · have outside : p ∉ closure Y := fun a => member (p183_l15 analytic ⟨hp,a⟩)
    have empty : Y =ᶠ[𝓝 p] (∅ : Set (Space (n+1))) := by
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds outside] with z hz
      exact propext ⟨fun hz' => (hz (subset_closure hz')).elim,False.elim⟩
    have top : VanishingIdeal p Y = ⊤ := by
      rw [p183_l40 empty]
      apply top_unique
      intro a _
      obtain ⟨f,d,rfl⟩ := represent a
      exact mem_van.mpr (Eventually.of_forall fun _ h => h.elim)
    rw [top]
    infer_instance
abbrev PureHypersurfacePrincipal := @exercise_6_6_3


/-- Theorem 6.6.1. A single local holomorphic equation cuts out the
given germ and generates its full vanishing ideal. -/
theorem theorem_6_6_1 (h : PureGerm p X n) :
    ∃ (f : Space (n+1) → ℂ) (d : ∀ᶠ z in 𝓝 p, DifferentiableAt ℂ f z),
      X =ᶠ[𝓝 p] {z | f z = 0} ∧ VanishingIdeal p X = Ideal.span {germ p f d} := by
  obtain ⟨g,span⟩ := (exercise_6_6_3 h).principal
  obtain ⟨f,d,rfl⟩ := represent g
  refine ⟨f,d,?_,span⟩
  obtain ⟨V,Y,hp,analytic,same,_⟩ := h
  let A : Presentation p (VanishingIdeal p Y) Unit :=
    ⟨fun _ => f,fun _ => d,by simp [p183_l40 same,span]⟩
  refine same.symm.trans ((exercise_6_5_2 (analytic.2.2 _ hp) A).trans ?_)
  exact Eventually.of_forall fun z => propext
    ⟨fun hz => hz (),fun hz _ => hz⟩
abbrev PureCodimensionOneEquation := @theorem_6_6_1


end Lebl.TastyBitsOfSeveralComplexVariables.Chapter06
