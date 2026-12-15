import Zorich.MathematicalAnalysis1.Chapter08.Inverse
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

namespace Zorich.MathematicalAnalysis1.Chapter08
noncomputable section
open Chapter07 Set Filter Topology Metric Module
open scoped ContDiff
variable {m n k p : ℕ} {E V W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]

-- 523:5-5 Commutativity of the source and target coordinate square wherever the source chart has a left inverse.
theorem figure_8_8 (f : E → V) (φ g : E → E) (ψ : V → V) (x : E) (h : g (φ x)=x) :
    (ψ ∘ f ∘ g) (φ x)=ψ (f x) := by simp [h]

-- 523:10-13 Pointwise rank is the dimension of the range of the total derivative.
def p523_l10 (F : E → V) (x : E) := finrank ℝ (fderiv ℝ F x).range

-- 524:6-46 After choosing a nonzero k-minor, retain the tail input coordinates and use the selected k outputs as leading coordinates.
def p524_l06 (F : E × V → E × W) (x : E × V) := ((F x).1,x.2)

-- 524:47-98 The differential of the source chart is block triangular with determinant the chosen minor.
theorem p524_l47 (A : Matrix (Fin k) (Fin k) ℝ) (B : Matrix (Fin k) (Fin m) ℝ) :
    (Matrix.fromBlocks A B 0 (1 : Matrix (Fin m) (Fin m) ℝ)).det=A.det := by rw [Matrix.det_fromBlocks_zero₂₁,Matrix.det_one,mul_one]

-- 525:4-28 Inverting the source chart forces the first output block to be the identity.
theorem p525_l04 (F : E × V → E × W) (g : E × V → E × V) (x : E × V) (h : p524_l06 F (g x)=x) :
    (F (g x)).1=x.1 := congrArg Prod.fst h

-- 525:29-33 Precomposing with a nonsingular derivative does not change the range, hence preserves rank.
theorem p525_l29 (A : E →L[ℝ] V) (B : E →L[ℝ] E) (h : B.IsInvertible) : (A.comp B).range=A.range := by
  ext v; constructor
  · rintro ⟨x,rfl⟩; exact ⟨B x,rfl⟩
  · rintro ⟨x,rfl⟩; obtain ⟨u,rfl⟩ := h.surjective x; exact ⟨u,rfl⟩

-- 525:34-90 Rank k with top blocks [I 0] forces all tail-input columns to vanish; restrict projection to the range.
theorem p525_l34 (A : E × V →L[ℝ] E × W) (d : finrank ℝ A.range=finrank ℝ E) (h : ∀ x, (A x).1=x.1) (v : V) : A (0,v)=0 := by
  let P := (LinearMap.fst ℝ E W).comp A.range.subtype
  have s : Function.Surjective P := fun x => ⟨⟨A (x,0),⟨_,rfl⟩⟩,h _⟩
  have i := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank d (f := P)).mpr s
  have e : (⟨A (0,v),⟨_,rfl⟩⟩ : A.range) = 0 := i (h (0,v))
  exact congrArg Subtype.val e

-- 525:89-526:15 On a connected open fibre the vanishing columns imply genuine independence of the tail variables.
theorem p525_l89 (F : E × V → E × W) (x : E) (S : Set V) (o : IsOpen S) (c : IsPreconnected S)
    (d : ∀ y ∈ S, DifferentiableAt ℝ F (x,y))
    (k : ∀ y ∈ S, p523_l10 F (x,y)=finrank ℝ E) (h : ∀ y ∈ S, ∀ z, (fderiv ℝ F (x,y) z).1=z.1)
    (u v : V) (hu : u∈S) (hv : v∈S) : F (x,u)=F (x,v) := by
  have e (y) (hy : y∈S) : HasFDerivAt (fun t => F (x,t)) (0 : V →L[ℝ] E × W) y := by
    convert! (d y hy).hasFDerivAt.comp y ((hasFDerivAt_const (𝕜 := ℝ) x y).prodMk (hasFDerivAt_id y)) using 1
    apply ContinuousLinearMap.ext; intro w; simpa using (p525_l34 _ (k y hy) (h y hy) w).symm
  exact o.is_const_of_fderiv_eq_zero c (fun y hy => (e y hy).differentiableAt.differentiableWithinAt) (fun y hy => (e y hy).fderiv) hu hv

-- 526:16-80 Subtract the dependent block; the shear is a diffeomorphism with explicit inverse addition.
theorem p526_l16 (g : E → W) (x : E) (y : W) (h : ContDiffAt ℝ p g x) :
    let ψ := fun z : E × W => (z.1,z.2-g z.1)
    let i := fun z : E × W => (z.1,z.2+g z.1)
    Function.LeftInverse i ψ ∧ Function.RightInverse i ψ ∧ ContDiffAt ℝ p ψ (x,y) ∧ ContDiffAt ℝ p i (x,y) := by
  intro ψ i
  exact ⟨fun z => by simp [ψ,i],fun z => by simp [ψ,i],contDiffAt_fst.prodMk (contDiffAt_snd.sub (h.comp _ contDiffAt_fst)),
    contDiffAt_fst.prodMk (contDiffAt_snd.add (h.comp _ contDiffAt_fst))⟩

-- 526:81-527:17 Already the inclusion into a hyperplane misses points of every ambient neighborhood.
theorem p526_l81_obstruction (x : E) : Set.range (fun u : E => (u,(0:ℝ))) ∉ 𝓝 (x,(0:ℝ)) := by
  intro h; obtain ⟨r,hr,e⟩ := Metric.mem_nhds_iff.mp h
  obtain ⟨u,k⟩ := e (show (x,r/2) ∈ ball (x,(0:ℝ)) r by simp [Prod.dist_eq,Real.dist_eq,abs_of_pos hr,hr] <;> linarith)
  have := congrArg Prod.snd k; dsimp at this;linarith

-- 526:81-527:17 The target shear sends the dependent graph into the canonical slice.
theorem p526_l81_corrected (g : E → W) (x : E) : (x,g x-g x)=(x,(0:W)) := by simp

-- 527:23-43 Full target rank at the base point already maps neighborhoods to neighborhoods.
theorem remark_8_6_1 {f : E → V} {x : E} (c : ContDiffAt ℝ 1 f x) (h : p523_l10 f x=finrank ℝ V) :
    map f (𝓝 x)=𝓝 (f x) := (c.hasStrictFDerivAt one_ne_zero).map_nhds_eq_of_surj (Submodule.eq_top_of_finrank_eq h)

-- 527:44-59 With selected independent outputs and a connected tail block, freeze the tail to exhibit all remaining outputs as functions of the first ones.
theorem remark_8_6_2 (F : E × V → E × W) (A : Set E) (B : Set V) (u : V) (hu : u∈B) (o : IsOpen B) (c : IsPreconnected B)
    (d : ∀ x ∈ A, ∀ y ∈ B, DifferentiableAt ℝ F (x,y)) (k : ∀ x ∈ A, ∀ y ∈ B, p523_l10 F (x,y)=finrank ℝ E)
    (h : ∀ x ∈ A, ∀ y ∈ B, ∀ z, (fderiv ℝ F (x,y) z).1=z.1) :
    ∃ g : E → W, ∀ x ∈ A, ∀ y ∈ B, (F (x,y)).2=g x :=
  ⟨fun x => (F (x,u)).2,fun x a y b => congrArg Prod.snd (p525_l89 F x B o c (d x a) (k x a) (h x a) y u b hu)⟩

-- 528:5-21 A continuous relation germ vanishing on the image must vanish on a neighborhood of the target base point.
def definition_8_6_2 (f : E → V) (x : E) := (∀ᶠ z in 𝓝 x, ContinuousAt f z) ∧ ∀ F : V → ℝ,
  (∀ᶠ u in 𝓝 (f x), ContinuousAt F u) → (∀ᶠ t in 𝓝 x, F (f t)=0) → ∀ᶠ y in 𝓝 (f x), F y=0

-- 528:22-27 Linear forms are special continuous relations.
theorem p528_l22 (f : E → V) (x : E) (h : definition_8_6_2 f x) (L : V →L[ℝ] ℝ) (k : ∀ᶠ t in 𝓝 x, L (f t)=0) :
    ∀ᶠ y in 𝓝 (f x), L y=0 := h.2 L (Eventually.of_forall fun _ => L.continuous.continuousAt) k

-- 528:28-31 For continuous systems, dependence negates local independence.
def p528_l28 (f : E → V) (x : E) := ¬ definition_8_6_2 f x

-- 528:32-53 Full rank yields functional independence, as the image contains a neighborhood.
theorem proposition_8_6_1_a (f : E → V) (x : E) (c : ContDiffAt ℝ 1 f x) (h : p523_l10 f x=finrank ℝ V) : definition_8_6_2 f x := by
  refine ⟨(c.eventually (by simp)).mono fun _ t => t.continuousAt,fun F _ k => ?_⟩
  rw [← remark_8_6_1 c h]; exact k

-- 529:32-40 Subtract the graph function to get each nontrivial relation; translating the discarded output shows nontriviality.
theorem p529_l32 (g : E → W) (x : E) (v : W) : (g x-g x=0) ∧ ((g x+v)-g x=v) := by simp

-- 529:46-55 An elementary diffeomorphism leaves all but a nominated coordinate unchanged.
def definition_8_6_3 (p : ℕ) (A B : Set (Point m)) (g h : Point m → Point m) (j : Fin m) :=
  definition_8_6_1 p A B g h ∧ ∀ x ∈ A, ∀ i, i≠j → g x i = x i

-- 530:7-101 A fixed tail contributes the identity block and leaves the active determinant unchanged.
theorem p530_l07 (A : Matrix (Fin k) (Fin k) ℝ) (B : Matrix (Fin k) (Fin m) ℝ) (h : (Matrix.fromBlocks A B 0 (1 : Matrix (Fin m) (Fin m) ℝ)).det≠0) : A.det≠0 := by rwa [p524_l47] at h

-- 530:102-104 An invertible swap has no nonzero principal minor of order one; a swap itself is three elementary updates.
theorem p530_l102 (x y : ℝ) : (Matrix.det !![(0:ℝ),1;1,0] ≠ 0) ∧
    (let u := x+y; let v := u-y; (u-v,v)=(y,x)) := by simp [Matrix.det_fin_two]

-- 531:4-532:8 Once g carries the chosen k−1 outputs, f∘g⁻¹ changes only the remaining slot and f is the composite on the smaller domain.
theorem p531_l04 (f g i : Point m → Point m) (A B : Set (Point m)) (j : Fin m) (s : LeftInvOn i g A) (t : LeftInvOn g i B)
    (h : ∀ x ∈ B, ∀ k, k ≠ j → f (i x) k=g (i x) k) : EqOn ((f ∘ i) ∘ g) f A ∧ ∀ y ∈ B, ∀ k, k≠j → (f ∘ i) y k=y k :=
  ⟨fun x hx => congrArg f (s hx),fun y hy k hk => (h y hy k hk).trans (congrArg (fun v => v k) (t hy))⟩

abbrev ChartSquare := @figure_8_8
abbrev DifferentialRank := @p523_l10
abbrev RankSourceChart := @p524_l06
abbrev RankSourceDeterminant := @p524_l47
abbrev KeepFirstCoordinates := @p525_l04
abbrev RankUnderChart := @p525_l29
abbrev RankForcesZeroBlock := @p525_l34
abbrev RankFibreConstancy := @p525_l89
abbrev RankTargetChart := @p526_l16
abbrev LowerRankImage := @p526_l81_obstruction
abbrev NormalFormInto := @p526_l81_corrected
abbrev FullRankImage := @remark_8_6_1
abbrev FunctionalFactor := @remark_8_6_2
abbrev FunctionalIndependence := @definition_8_6_2
abbrev LinearRelations := @p528_l22
abbrev FunctionalDependence := @p528_l28
abbrev FullRankIndependent := @proposition_8_6_1_a
abbrev DependenceRelations := @p529_l32
abbrev ElementaryChange := @definition_8_6_3
abbrev FixedTailDeterminant := @p530_l07
abbrev PrincipalPivotCaution := @p530_l102
abbrev LastElementaryFactor := @p531_l04

end
end Zorich.MathematicalAnalysis1.Chapter08
