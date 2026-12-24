import Zorich.MathematicalAnalysis1.Chapter08.Inverse
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Dimension.RankNullity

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

-- A basis of the restricted coordinate forms selects the free variables.
-- The complementary columns give the nonsingular block for the source chart.
theorem separatingCoordinates (S : Submodule ℝ (Point m)) (dim : finrank ℝ S = k) :
    ∃ free : Fin k ↪ Fin m, ∀ z : S, (∀ i, z.val (free i) = 0) → z = 0 := by
  classical
  let coord : Fin m → Module.Dual ℝ S := fun i =>
    (EuclideanSpace.projₗ (𝕜 := ℝ) i).comp S.subtype
  have spans : Submodule.span ℝ (Set.range coord) = ⊤ := by
    apply Submodule.span_eq_top_of_ne_zero
    intro z nonzero
    by_contra none
    apply nonzero
    apply Subtype.ext
    ext i
    change coord i z = 0
    by_contra nz
    exact none ⟨coord i,⟨i,rfl⟩,nz⟩
  obtain ⟨ι,pick,injective,complete,independent⟩ := exists_linearIndependent' ℝ coord
  letI : Fintype ι := Fintype.ofInjective pick injective
  have count : Fintype.card ι = k := by
    rw [← finrank_span_eq_card independent, complete, spans, finrank_top,
      Subspace.dual_finrank_eq, dim]
  let order : Fin k ≃ ι := (Fintype.equivFinOfCardEq count).symm
  refine ⟨⟨pick ∘ order,injective.comp order.injective⟩,?_⟩
  intro z vanishes
  have allZero : Submodule.span ℝ (Set.range (coord ∘ pick)) ≤
      (Module.Dual.eval ℝ S z).ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    obtain ⟨i,rfl⟩ := order.surjective j
    exact vanishes i
  rw [complete] at allZero
  apply Subtype.ext
  ext i
  exact allZero (Submodule.subset_span (show coord i ∈ Set.range coord from ⟨i,rfl⟩))

-- Read the nominated coordinates in the order chosen for the minor.
def readCoordinates (indices : Fin k ↪ Fin n) : Point n →L[ℝ] Point k :=
  (EuclideanSpace.equiv (Fin k) ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i => EuclideanSpace.proj (indices i))

-- The chosen rows separate the image of the differential. Their restrictions
-- therefore map that image bijectively onto the first k coordinates.
private theorem independentRows (A : Point m →L[ℝ] Point n) (rank : finrank ℝ A.range = k) :
    ∃ rows : Fin k ↪ Fin n, Function.Surjective ((readCoordinates rows).comp A) := by
  obtain ⟨rows, separate⟩ := separatingCoordinates A.range rank
  let P := readCoordinates rows
  let restricted := P.toLinearMap.comp A.range.subtype
  have injective : Function.Injective restricted := by
    intro u v same
    have vanishes : restricted (u-v) = 0 := by rw [map_sub, same, sub_self]
    exact sub_eq_zero.mp (separate (u-v) fun i =>
      congrArg (fun z : Point k => z i) vanishes)
  have dims : finrank ℝ A.range = finrank ℝ (Point k) := rank.trans p447_l36.symm
  have onto := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    dims (f := restricted)).mp injective
  refine ⟨rows, fun u => ?_⟩
  obtain ⟨⟨_, ⟨x, rfl⟩⟩, image⟩ := onto u
  exact ⟨x, image⟩

-- Complete a full set of rows by keeping the original variables whose
-- restrictions form a basis on the kernel. The omitted columns are the pivots.
private theorem completeRows (A : Point m →L[ℝ] Point k) (onto : Function.Surjective A) :
    ∃ tail : Fin (m-k) ↪ Fin m, (A.prod (readCoordinates tail)).IsInvertible := by
  have count := A.toLinearMap.finrank_range_add_finrank_ker
  change finrank ℝ A.range + finrank ℝ A.ker = finrank ℝ (Point m) at count
  have full : A.range = ⊤ := LinearMap.range_eq_top.mpr onto
  rw [full, finrank_top, p447_l36, p447_l36] at count
  obtain ⟨tail, separate⟩ := separatingCoordinates A.ker
    (show finrank ℝ A.ker = m-k by omega)
  let Q := readCoordinates tail
  let L := A.prod Q
  have injective : Function.Injective L := by
    intro x y same
    have pair : (A x, Q x) = (A y, Q y) := same
    have inKernel : x-y ∈ A.ker := by
      change A (x-y) = 0
      rw [map_sub, show A x = A y from congrArg Prod.fst pair, sub_self]
    have vanishes : Q (x-y) = 0 := by
      rw [map_sub, show Q x = Q y from congrArg Prod.snd pair, sub_self]
    have zero : (⟨x-y, inKernel⟩ : A.ker) = 0 :=
      separate _ (fun i => congrArg (fun z : Point (m-k) => z i) vanishes)
    exact sub_eq_zero.mp (congrArg Subtype.val zero)
  have dims : finrank ℝ (Point m) = finrank ℝ (Point k × Point (m-k)) := by
    rw [finrank_prod, p447_l36, p447_l36, p447_l36]
    omega
  have bijective : Function.Bijective L := ⟨injective,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      dims (f := L.toLinearMap)).mp injective⟩
  exact ⟨tail, (LinearEquiv.ofBijective L.toLinearMap bijective).toContinuousLinearEquiv, rfl⟩

-- The input and output spaces of Theorem 1 can have different coordinate
-- labels. Identify them by the differential before applying that theorem.
omit [FiniteDimensional ℝ V] in
private theorem inverseInCoordinates {φ : E → V} {x : E} {G : Set E}
    (near : G ∈ 𝓝 x) (smooth : ContDiffAt ℝ p φ x) (positive : (p : ℕ∞ω) ≠ 0)
    (regular : (fderiv ℝ φ x).IsInvertible) :
    ∃ U B inverse, x ∈ U ∧ U ⊆ G ∧ definition_8_6_1 p U B φ inverse := by
  obtain ⟨L, derivative⟩ := regular
  let F := L.symm ∘ φ
  have smoothF : ContDiffAt ℝ p F x := L.symm.contDiff.contDiffAt.comp x smooth
  have invertible : (fderiv ℝ F x).IsInvertible := by
    have chain := L.symm.toContinuousLinearMap.hasFDerivAt.comp x
      (smooth.differentiableAt positive).hasFDerivAt
    refine ⟨ContinuousLinearEquiv.refl ℝ E, ?_⟩
    change _ = fderiv ℝ (L.symm.toContinuousLinearMap ∘ φ) x
    rw [chain.fderiv, ← derivative]
    ext v
    exact (L.symm_apply_apply v).symm
  obtain ⟨U, V', inverse, inside, _, subset, diffeo, _⟩ :=
    theorem_8_6_1 near smoothF positive invertible
  obtain ⟨openU, openV, forward, back, undo, right, smoothOn, smoothBack⟩ := diffeo
  refine ⟨U, L.symm ⁻¹' V', inverse ∘ L.symm, inside, subset, openU,
    openV.preimage L.symm.continuous, forward, fun _ h => back h, undo, ?_, ?_,
    smoothBack.comp L.symm.contDiff.contDiffOn (fun _ h => h)⟩
  · intro v hv
    apply L.symm.injective
    exact right hv
  · simpa [F, Function.comp_def] using L.contDiff.comp_contDiffOn smoothOn

-- Formula (8.121) after relabelling the rows and the free input variables.
def rankParameters (f : Point m → Point n) (rows : Fin k ↪ Fin n)
    (free : Fin (m-k) ↪ Fin m) (z : Point m) : Point k × Point (m-k) :=
  (readCoordinates rows (f z), readCoordinates free z)

private theorem chooseRankParameters {f : Point m → Point n} {x : Point m}
    (smooth : DifferentiableAt ℝ f x) (rank : p523_l10 f x = k) :
    ∃ (rows : Fin k ↪ Fin n) (free : Fin (m-k) ↪ Fin m) (rest : Fin (n-k) ↪ Fin n)
      (target : Point n ≃L[ℝ] (Point k × Point (n-k))),
      (∀ y, target y = (readCoordinates rows y, readCoordinates rest y)) ∧
      (fderiv ℝ (rankParameters f rows free) x).IsInvertible := by
  obtain ⟨rows, onto⟩ := independentRows (fderiv ℝ f x) rank
  obtain ⟨free, invertible⟩ := completeRows _ onto
  have ontoRows : Function.Surjective (readCoordinates rows) := by
    intro u
    obtain ⟨v, image⟩ := onto u
    exact ⟨fderiv ℝ f x v, image⟩
  obtain ⟨rest, target, targetEq⟩ := completeRows _ ontoRows
  refine ⟨rows, free, rest, target, fun y => ?_, ?_⟩
  · exact DFunLike.congr_fun targetEq y
  · have derivative := ((readCoordinates rows).hasFDerivAt.comp x smooth.hasFDerivAt).prodMk
      ((readCoordinates free).hasFDerivAt (x := x))
    exact derivative.fderiv.symm ▸ invertible

-- Under the two coordinate changes the new range is the old one with its
-- coordinates reordered. The inverse chart has surjective differential.
omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] in
private theorem transportedRank {f : Point m → E} {φ : Point m → V} {inverse : V → Point m}
    {U : Set (Point m)} {B : Set V} (target : E ≃L[ℝ] W)
    (positive : (p : ℕ∞ω) ≠ 0) (diffeo : definition_8_6_1 p U B φ inverse)
    (smooth : ContDiffOn ℝ p f U) (rank : ∀ y ∈ U, p523_l10 f y = k) (u : V) (inside : u ∈ B) :
    p523_l10 (target ∘ f ∘ inverse) u = k := by
  obtain ⟨openU, openB, _, back, undo, right, smoothChart, smoothBack⟩ := diffeo
  have near := openU.mem_nhds (back inside)
  have forward := (smoothChart.contDiffAt near).differentiableAt positive
  have backward := (smoothBack.contDiffAt (openB.mem_nhds inside)).differentiableAt positive
  have atImage : HasFDerivAt inverse (fderiv ℝ inverse u) (φ (inverse u)) := by
    rw [right inside]
    exact backward.hasFDerivAt
  have identity : (fderiv ℝ inverse u).comp (fderiv ℝ φ (inverse u)) =
      ContinuousLinearMap.id ℝ (Point m) :=
    (atImage.comp _ forward.hasFDerivAt).unique ((hasFDerivAt_id _).congr_of_eventuallyEq
      (eventually_of_mem near fun _ h => undo h))
  have onto : Function.Surjective (fderiv ℝ inverse u) := fun v =>
    ⟨fderiv ℝ φ (inverse u) v, DFunLike.congr_fun identity v⟩
  let A := fderiv ℝ f (inverse u)
  have sameRange : (A.comp (fderiv ℝ inverse u)).range = A.range := by
    ext v
    constructor
    · rintro ⟨w, rfl⟩
      exact ⟨_, rfl⟩
    · rintro ⟨w, rfl⟩
      obtain ⟨z, rfl⟩ := onto w
      exact ⟨z, rfl⟩
  have derivative := (smooth.contDiffAt near).differentiableAt positive
  have chain := target.toContinuousLinearMap.hasFDerivAt.comp u
    (derivative.hasFDerivAt.comp u backward.hasFDerivAt)
  change finrank ℝ (fderiv ℝ (target.toContinuousLinearMap ∘ f ∘ inverse) u).range = k
  rw [chain.fderiv]
  change finrank ℝ (target.toLinearEquiv.toLinearMap.comp
    (A.comp (fderiv ℝ inverse u)).toLinearMap).range = k
  rw [LinearMap.range_comp, LinearEquiv.finrank_map_eq]
  change finrank ℝ (A.comp (fderiv ℝ inverse u)).range = k
  rw [sameRange]
  exact rank _ (back inside)

-- On a product ball the fibres are connected. The zero-column argument of
-- (8.122) therefore lets us evaluate the dependent functions at one fixed tail.
private theorem localGraph {F : E × V → E × W} {B : Set (E × V)} {q : E × V}
    (positive : (p : ℕ∞ω) ≠ 0) (openB : IsOpen B) (inside : q ∈ B)
    (smooth : ContDiffOn ℝ p F B) (rank : ∀ u ∈ B, p523_l10 F u = finrank ℝ E)
    (first : ∀ u ∈ B, (F u).1 = u.1) :
    ∃ (A : Set E) (C : Set V) (g : E → W), IsOpen A ∧ IsOpen C ∧
      q ∈ A ×ˢ C ∧ A ×ˢ C ⊆ B ∧ ContDiffOn ℝ p g A ∧
      ∀ u ∈ A ×ˢ C, F u = (u.1, g u.1) := by
  obtain ⟨r, positiveRadius, within⟩ := Metric.isOpen_iff.mp openB q inside
  let A := ball q.1 r
  let C := ball q.2 r
  have subset : A ×ˢ C ⊆ B := by
    unfold A C
    rw [ball_prod_same]
    exact within
  have center : q.2 ∈ C := mem_ball_self positiveRadius
  let g := fun t => (F (t, q.2)).2
  refine ⟨A, C, g, isOpen_ball, isOpen_ball, ⟨mem_ball_self positiveRadius, center⟩,
    subset, smooth.snd.comp (contDiffOn_id.prodMk contDiffOn_const)
      (fun _ h => subset ⟨h, center⟩), ?_⟩
  rintro ⟨t, v⟩ ⟨ht, hv⟩
  have onFibre (w) (hw : w ∈ C) : (t,w) ∈ B := subset ⟨ht, hw⟩
  have derivative (w) (hw : w ∈ C) :=
    (smooth.contDiffAt (openB.mem_nhds (onFibre w hw))).differentiableAt positive
  have topBlock (w) (hw : w ∈ C) (z : E × V) : (fderiv ℝ F (t,w) z).1 = z.1 := by
    have top := (derivative w hw).hasFDerivAt.fst
    have equal := top.unique (hasFDerivAt_fst.congr_of_eventuallyEq
      (eventually_of_mem (openB.mem_nhds (onFibre w hw)) first))
    exact DFunLike.congr_fun equal z
  have same := p525_l89 F t C isOpen_ball (convex_ball q.2 r).isPreconnected
    derivative (fun w hw => rank _ (onFibre w hw)) topBlock v q.2 hv center
  have tailEq := congrArg Prod.snd same
  exact Prod.ext (first _ (onFibre v hv)) tailEq

-- Restrict the source to the inverse image of the product ball.
omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] in
private theorem restrictCoordinates {φ : E → V} {inverse : V → E} {U : Set E} {B D : Set V}
    (diffeo : definition_8_6_1 p U B φ inverse) (openD : IsOpen D) (subset : D ⊆ B) :
    definition_8_6_1 p (U ∩ φ ⁻¹' D) D φ inverse := by
  obtain ⟨openU, _, _, back, undo, right, forwardSmooth, backSmooth⟩ := diffeo
  refine ⟨forwardSmooth.continuousOn.isOpen_inter_preimage openU openD, openD,
    fun _ h => h.2, ?_, fun _ h => undo h.1, fun _ h => right (subset h),
    forwardSmooth.mono inter_subset_left, backSmooth.mono subset⟩
  intro u hu
  exact ⟨back (subset hu), show φ (inverse u) ∈ D by rwa [right (subset hu)]⟩

-- Subtract the dependent coordinates as in (8.124). Addition gives the
-- inverse on the whole cylinder over the first block.
def straightenGraph (target : V ≃L[ℝ] (E × W)) (g : E → W) (y : V) : E × W :=
  ((target y).1, (target y).2 - g (target y).1)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] in
private theorem targetCoordinates (target : V ≃L[ℝ] (E × W)) {g : E → W} {A : Set E}
    (openA : IsOpen A) (smooth : ContDiffOn ℝ p g A) :
    ∃ inverse, definition_8_6_1 p (target ⁻¹' (A ×ˢ univ)) (A ×ˢ univ)
      (straightenGraph target g) inverse := by
  let addBack := fun u : E × W => (u.1, u.2 + g u.1)
  have dependent := smooth.comp (contDiffOn_fst (n := (p : ℕ∞ω)) (s := A ×ˢ (univ : Set W)))
    (fun _ h => h.1)
  have forward : ContDiffOn ℝ p (fun u : E × W => (u.1, u.2 - g u.1)) (A ×ˢ univ) :=
    contDiffOn_fst.prodMk (contDiffOn_snd.sub dependent)
  have backward : ContDiffOn ℝ p addBack (A ×ˢ univ) :=
    contDiffOn_fst.prodMk (contDiffOn_snd.add dependent)
  have cylinder : IsOpen (A ×ˢ (univ : Set W)) := openA.prod isOpen_univ
  refine ⟨target.symm ∘ addBack, cylinder.preimage target.continuous, cylinder,
    fun _ h => ⟨h.1, trivial⟩, ?_, ?_, ?_, forward.comp target.contDiff.contDiffOn (fun _ h => h),
    target.symm.contDiff.comp_contDiffOn backward⟩
  · intro u hu
    change target (target.symm (addBack u)) ∈ A ×ˢ univ
    rw [target.apply_symm_apply]
    exact ⟨hu.1, trivial⟩
  · intro y _
    simp [straightenGraph, addBack]
  · intro u _
    simp [straightenGraph, addBack]

-- §8.6.2, Theorem 2 (523:14–524:5). The chart spaces are written in
-- blocks, with k leading coordinates. The target neighborhood contains
-- the image, which occupies only the zero slice when the rank is deficient.
theorem theorem_8_6_2 {G : Set (Point m)} {x : Point m} {f : Point m → Point n}
    (near : G ∈ 𝓝 x) (positive : (p : ℕ∞ω) ≠ 0)
    (smooth : ContDiffOn ℝ p f G) (rank : ∀ z ∈ G, p523_l10 f z = k) :
    ∃ (rows : Fin k ↪ Fin n) (free : Fin (m-k) ↪ Fin m) (rest : Fin (n-k) ↪ Fin n)
      (target : Point n ≃L[ℝ] (Point k × Point (n-k)))
      (A : Set (Point k)) (C : Set (Point (m-k))) (g : Point k → Point (n-k))
      (U : Set (Point m)) (inverse : Point k × Point (m-k) → Point m)
      (restore : Point k × Point (n-k) → Point n),
      let φ := rankParameters f rows free
      let ψ := straightenGraph target g
      let V := target ⁻¹' (A ×ˢ univ)
      (∀ y, target y = (readCoordinates rows y, readCoordinates rest y)) ∧
      x ∈ U ∧ U ⊆ G ∧ f x ∈ V ∧ MapsTo f U V ∧
      definition_8_6_1 p U (A ×ˢ C) φ inverse ∧
      definition_8_6_1 p V (A ×ˢ univ) ψ restore ∧
      ContDiffOn ℝ p g A ∧ ∀ u ∈ A ×ˢ C, ψ (f (inverse u)) = (u.1, 0) := by
  have smoothAtX := smooth.contDiffAt near
  obtain ⟨rows, free, rest, target, reorder, invertible⟩ :=
    chooseRankParameters (smoothAtX.differentiableAt positive) (rank x (mem_of_mem_nhds near))
  let φ := rankParameters f rows free
  have smoothChart : ContDiffAt ℝ p φ x :=
    ((readCoordinates rows).contDiff.contDiffAt.comp x smoothAtX).prodMk
      (readCoordinates free).contDiff.contDiffAt
  obtain ⟨D, B, inverse, inside, subset, diffeo⟩ :=
    inverseInCoordinates near smoothChart positive invertible
  let F := target ∘ f ∘ inverse
  have smoothD := smooth.mono subset
  have transformedRank (u) (hu : u ∈ B) : p523_l10 F u = finrank ℝ (Point k) := by
    rw [p447_l36]
    exact transportedRank target positive diffeo smoothD (fun z hz => rank z (subset hz)) u hu
  have restrict (box : Set (Point k × Point (m-k))) := restrictCoordinates (D := box) diffeo
  obtain ⟨_, openB, forward, back, _, right, _, smoothBack⟩ := diffeo
  have smoothF : ContDiffOn ℝ p F B :=
    target.contDiff.comp_contDiffOn (smoothD.comp smoothBack back)
  have first (u) (hu : u ∈ B) : (F u).1 = u.1 := by
    change (target (f (inverse u))).1 = u.1
    rw [reorder]
    exact congrArg Prod.fst (right hu)
  obtain ⟨A, C, g, openA, openC, center, box, smoothG, graph⟩ :=
    localGraph positive openB (forward inside) smoothF transformedRank first
  let U := D ∩ φ ⁻¹' (A ×ˢ C)
  have sourceChart : definition_8_6_1 p U (A ×ˢ C) φ inverse :=
    restrict _ (openA.prod openC) box
  obtain ⟨restore, targetChart⟩ := targetCoordinates target openA smoothG
  have inU : x ∈ U := ⟨inside, center⟩
  have into : MapsTo f U (target ⁻¹' (A ×ˢ univ)) := by
    intro y hy
    change target (f y) ∈ A ×ˢ univ
    rw [reorder]
    exact ⟨hy.2.1, trivial⟩
  refine ⟨rows, free, rest, target, A, C, g, U, inverse, restore, reorder, inU,
    fun _ h => subset h.1, into inU, into, sourceChart, targetChart, smoothG, ?_⟩
  intro u hu
  change ((F u).1, (F u).2 - g (F u).1) = (u.1, 0)
  rw [graph u hu]
  simp

abbrev ConstantRankNormalForm := @theorem_8_6_2

-- 527:23-43 Full target rank at the base point already maps neighborhoods to neighborhoods.
theorem remark_8_6_1 {f : E → V} {x : E} (c : ContDiffAt ℝ 1 f x) (h : p523_l10 f x=finrank ℝ V) :
    map f (𝓝 x)=𝓝 (f x) := (c.hasStrictFDerivAt one_ne_zero).map_nhds_eq_of_surj (Submodule.eq_top_of_finrank_eq h)

-- 527:44-59 With selected independent outputs and a connected tail block, freeze the tail to exhibit all remaining outputs as functions of the first ones.
theorem remark_8_6_2 (F : E × V → E × W) (A : Set E) (B : Set V) (u : V) (hu : u∈B) (o : IsOpen B) (c : IsPreconnected B)
    (d : ∀ x ∈ A, ∀ y ∈ B, DifferentiableAt ℝ F (x,y)) (k : ∀ x ∈ A, ∀ y ∈ B, p523_l10 F (x,y)=finrank ℝ E)
    (h : ∀ x ∈ A, ∀ y ∈ B, ∀ z, (fderiv ℝ F (x,y) z).1=z.1) :
    ∃ g : E → W, ∀ x ∈ A, ∀ y ∈ B, (F (x,y)).2=g x :=
  ⟨fun x => (F (x,u)).2,fun x a y b => congrArg Prod.snd (p525_l89 F x B o c (d x a) (k x a) (h x a) y u b hu)⟩

-- Exercise 4(e) keeps the first k functions in their original order.
-- Complete their rows with free coordinates as in the rank theorem.
theorem localFactorThroughCoordinates {f : Point m → Point k} {q : Point m → ℝ}
    {x : Point m} {G : Set (Point m)} (near : G ∈ 𝓝 x) (positive : (p : ℕ∞ω) ≠ 0)
    (smooth : ContDiffOn ℝ p (fun y => (f y,q y)) G) (full : p523_l10 f x = k)
    (rank : ∀ y ∈ G, p523_l10 (fun z => (f z,q z)) y = k) :
    ∃ g : Point k → ℝ, ContDiffAt ℝ p g (f x) ∧ ∀ᶠ y in 𝓝 x, q y = g (f y) := by
  have onto : Function.Surjective (fderiv ℝ f x) := LinearMap.range_eq_top.mp
    (Submodule.eq_top_of_finrank_eq (full.trans p447_l36.symm))
  obtain ⟨free,regular⟩ := completeRows _ onto
  let chart := fun z => (f z,readCoordinates free z)
  have smoothAt : ContDiffAt ℝ p f x := (smooth.contDiffAt near).fst
  have smoothChart : ContDiffAt ℝ p chart x :=
    smoothAt.prodMk (readCoordinates free).contDiff.contDiffAt
  have derivative := (smoothAt.differentiableAt positive).hasFDerivAt.prodMk
    ((readCoordinates free).hasFDerivAt (x := x))
  have invertible : (fderiv ℝ chart x).IsInvertible := derivative.fderiv.symm ▸ regular
  obtain ⟨U,B,inverse,inside,subset,diffeo⟩ :=
    inverseInCoordinates near smoothChart positive invertible
  -- In these coordinates the augmented map has the identity first
  -- block. Its rank forces the last component to be constant along
  -- the remaining coordinates on a product of open balls.
  let F := (fun z => (f z,q z)) ∘ inverse
  have transformedRank (u) (hu : u ∈ B) : p523_l10 F u = finrank ℝ (Point k) := by
    rw [p447_l36]
    exact transportedRank (ContinuousLinearEquiv.refl ℝ (Point k × ℝ)) positive diffeo
      (smooth.mono subset) (fun y hy => rank y (subset hy)) u hu
  obtain ⟨openU,openB,forward,back,undo,right,_,smoothBack⟩ := diffeo
  have smoothF : ContDiffOn ℝ p F B := (smooth.mono subset).comp smoothBack back
  have first (u) (hu : u ∈ B) : (F u).1 = u.1 := congrArg Prod.fst (right hu)
  obtain ⟨A,C,g,openA,openC,center,_,smoothG,graph⟩ :=
    localGraph positive openB (forward inside) smoothF transformedRank first
  refine ⟨g,smoothG.contDiffAt (openA.mem_nhds center.1),?_⟩
  have inBox := smoothChart.continuousAt.eventually ((openA.prod openC).eventually_mem center)
  filter_upwards [openU.eventually_mem inside,inBox] with y inU inProduct
  have dependent : q (inverse (chart y)) = g (f y) := congrArg Prod.snd (graph _ inProduct)
  rwa [undo inU] at dependent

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

-- §8.6.3 Proposition 1(b), 528:54–65. Each discarded component is a Cᵖ
-- function of k original components. The combined coordinate map witnesses
-- that the two lists include each original output exactly once.
theorem proposition_8_6_1_b {G : Set (Point m)} {x : Point m} {f : Point m → Point n}
    (near : G ∈ 𝓝 x) (positive : (p : ℕ∞ω) ≠ 0)
    (smooth : ContDiffOn ℝ p f G) (rank : ∀ z ∈ G, p523_l10 f z = k) (deficient : k < n) :
    p528_l28 f x ∧
    ∃ (rows : Fin k ↪ Fin n) (rest : Fin (n-k) ↪ Fin n) (g : Point k → Point (n-k))
      (U : Set (Point m)) (A : Set (Point k)),
      Function.Bijective ((readCoordinates rows).prod (readCoordinates rest)) ∧
      IsOpen U ∧ x ∈ U ∧ U ⊆ G ∧ IsOpen A ∧ readCoordinates rows (f x) ∈ A ∧
      ContDiffOn ℝ p g A ∧ ∀ z ∈ U, readCoordinates rows (f z) ∈ A ∧
        readCoordinates rest (f z) = g (readCoordinates rows (f z)) := by
  obtain ⟨rows, free, rest, target, A, C, g, U, inverse, restore, reorder, inside, subset,
    atImage, into, sourceChart, targetChart, smoothG, normal⟩ :=
    theorem_8_6_2 near positive smooth rank
  let φ := rankParameters f rows free
  let ψ := straightenGraph target g
  obtain ⟨openU, _, forward, _, undo, _⟩ := sourceChart
  obtain ⟨openV, openCylinder, _, _, _, _, smoothTarget, _⟩ := targetChart
  have openA : IsOpen A := by
    simpa only [fst_image_prod _ univ_nonempty] using isOpenMap_fst _ openCylinder
  have graph (z) (hz : z ∈ U) : (target (f z)).2 = g (target (f z)).1 := by
    have zero := normal (φ z) (forward hz)
    rw [show inverse (φ z) = z from undo hz] at zero
    exact sub_eq_zero.mp (congrArg Prod.snd zero)
  have first (z) (hz : z ∈ U) : readCoordinates rows (f z) ∈ A := (forward hz).1
  have pair : (readCoordinates rows).prod (readCoordinates rest) =
      target.toContinuousLinearMap := by
    apply ContinuousLinearMap.ext
    intro y
    exact (reorder y).symm
  refine ⟨?_, rows, rest, g, U, A, by rw [pair]; exact target.bijective,
    openU, inside, subset, openA, first x inside, smoothG, fun z hz => ⟨first z hz, ?_⟩⟩
  · -- Vary one discarded coordinate while keeping the selected ones fixed.
    intro independent
    let index : Fin (n-k) := ⟨0, by omega⟩
    let L : Point (n-k) →L[ℝ] ℝ := EuclideanSpace.proj index
    let relation := fun y => L (ψ y).2
    have continuousNear : ∀ᶠ y in 𝓝 (f x), ContinuousAt relation y := by
      filter_upwards [openV.mem_nhds atImage] with y hy
      exact L.continuous.continuousAt.comp
        (smoothTarget.continuousOn.continuousAt (openV.mem_nhds hy)).snd
    have vanishes : ∀ᶠ z in 𝓝 x, relation (f z) = 0 := by
      filter_upwards [openU.mem_nhds inside] with z hz
      change L ((target (f z)).2 - g (target (f z)).1) = 0
      rw [graph z hz, sub_self, map_zero]
    let e := (EuclideanSpace.equiv (Fin (n-k)) ℝ).symm (fun _ => 1)
    have unit : L e = 1 := rfl
    let y := target (f x)
    let curve := fun t : ℝ => target.symm (y.1, y.2 + t • e)
    have start : curve 0 = f x := by simp [curve, y]
    have tends : Tendsto curve (𝓝 0) (𝓝 (f x)) := by
      rw [← start]
      exact (show Continuous curve by unfold curve; fun_prop).continuousAt
    have impossible : ∀ᶠ t : ℝ in 𝓝 0, t = 0 := by
      filter_upwards [tends.eventually (independent.2 relation continuousNear vanishes)] with t zero
      have base : y.2 = g y.1 := graph x inside
      change L ((target (curve t)).2 - g (target (curve t)).1) = 0 at zero
      simpa [curve, base, unit] using zero
    obtain ⟨r, hr, small⟩ := Metric.mem_nhds_iff.mp impossible
    have zero : r / 2 = 0 := small (show r / 2 ∈ ball (0 : ℝ) r by
      rw [mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by positivity : 0 < r / 2)]
      linarith)
    linarith
  · have values := graph z hz
    rw [reorder] at values
    exact values

abbrev FunctionalDependenceByRank := @proposition_8_6_1_b

-- 529:46-55 An elementary diffeomorphism leaves all but a nominated coordinate unchanged.
def definition_8_6_3 (p : ℕ∞ω) (A B : Set (Point m)) (g h : Point m → Point m) (j : Fin m) :=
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

-- A finite composition, including the empty composition. Each step is
-- defined on the entire image left by the preceding steps.
inductive ElementaryProduct (order : ℕ∞ω) : Set (Point m) → (Point m → Point m) → Prop where
  | identity (U) : ElementaryProduct order U id
  | single {U V f inverse j} (elementary : definition_8_6_3 order U V f inverse j) :
      ElementaryProduct order U f
  | restrict {U V f} (product : ElementaryProduct order U f) (subset : V ⊆ U) :
      ElementaryProduct order V f
  | compose {U V f g} (first : ElementaryProduct order U f) (second : ElementaryProduct order V g)
      (into : MapsTo f U V) : ElementaryProduct order U (g ∘ f)

private def factorsAt (order : ℕ∞ω) (x : Point m) (f : Point m → Point m) :=
  ∃ U ∈ 𝓝 x, ∃ product, ElementaryProduct order U product ∧ EqOn product f U

section Elementary
variable {order : ℕ∞ω} {x : Point m} {f g : Point m → Point m}

private theorem factorsAt.congr (product : factorsAt order x f) (same : f =ᶠ[𝓝 x] g) :
    factorsAt order x g := by
  obtain ⟨U, near, h, chain, agrees⟩ := product
  exact ⟨U ∩ {z | f z = g z}, inter_mem near same, h, chain.restrict inter_subset_left,
    fun _ hz => (agrees hz.1).trans hz.2⟩

private theorem factorsAt.comp (first : factorsAt order x f) (second : factorsAt order (f x) g)
    (continuous : ContinuousAt f x) : factorsAt order x (g ∘ f) := by
  obtain ⟨U, nearU, h, start, agrees⟩ := first
  obtain ⟨V, nearV, k, finish, coincides⟩ := second
  have into : MapsTo h (U ∩ f ⁻¹' V) V := fun z hz => (agrees hz.1).symm ▸ (show f z ∈ V from hz.2)
  refine ⟨U ∩ f ⁻¹' V, inter_mem nearU (continuous.preimage_mem_nhds nearV), k ∘ h,
    (start.restrict inter_subset_left).compose finish into, ?_⟩
  intro z hz
  exact (coincides (into hz)).trans (congrArg g (agrees hz.1))

-- The local inverse construction of Theorem 1, with smoothness on a
-- neighborhood retained explicitly so the same proof includes order ∞.
private theorem inverseForFactorization {G : Set (Point m)} (nearG : G ∈ 𝓝 x) (positive : order ≠ 0)
    (smooth : ∀ᶠ z in 𝓝 x, ContDiffAt ℝ order f z)
    (regular : (fderiv ℝ f x).IsInvertible) :
    ∃ U V inverse, x ∈ U ∧ U ⊆ G ∧ definition_8_6_1 order U V f inverse ∧
      HasFDerivAt inverse (fderiv ℝ f x).inverse (f x) := by
  have smoothAtX := smooth.self_of_nhds
  have units := nearbyUnits (smoothAtX.continuousAt_fderiv positive) regular
  obtain ⟨L, derivative⟩ := regular
  have atX : HasFDerivAt f (L : Point m →L[ℝ] Point m) x := by
    rw [derivative]
    exact (smoothAtX.differentiableAt positive).hasFDerivAt
  let chart := smoothAtX.toOpenPartialHomeomorph f atX positive
  have near := chart.open_source.mem_nhds (smoothAtX.mem_toOpenPartialHomeomorph_source atX positive)
  obtain ⟨U, subset, openU, inside⟩ :=
    _root_.mem_nhds_iff.mp (inter_mem (inter_mem near nearG) (inter_mem smooth units))
  have inChart : U ⊆ chart.source := fun _ hz => (subset hz).1.1
  have undo (z) (hz : z ∈ U) : chart.symm (f z) = z := chart.left_inv (inChart hz)
  have inverseAt (z) (hz : z ∈ U) :
      ContDiffAt ℝ order chart.symm (f z) ∧
        HasFDerivAt chart.symm (fderiv ℝ f z).inverse (f z) := by
    have smoothZ : ContDiffAt ℝ order f z := (subset hz).2.1
    obtain ⟨D, value⟩ := (show (fderiv ℝ f z).IsInvertible from (subset hz).2.2)
    have der : HasFDerivAt chart (D : Point m →L[ℝ] Point m) (chart.symm (f z)) := by
      rw [undo z hz, value]
      exact (smoothZ.differentiableAt positive).hasFDerivAt
    have inTarget : f z ∈ chart.target := chart.map_source (inChart hz)
    rw [← value, ContinuousLinearMap.inverse_equiv]
    exact ⟨chart.contDiffAt_symm inTarget der (by rw [undo z hz]; exact smoothZ),
      chart.hasFDerivAt_symm inTarget der⟩
  refine ⟨U, f '' U, chart.symm, inside, fun _ hz => (subset hz).1.2, ?_, (inverseAt x inside).2⟩
  refine ⟨openU, chart.isOpen_image_of_subset_source openU inChart, mapsTo_image _ _,
    ?_, undo, ?_, ?_, ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    rwa [undo z hz]
  · rintro _ ⟨z, hz, rfl⟩
    rw [undo z hz]
  · exact fun z hz => (show ContDiffAt ℝ order f z from (subset hz).2.1).contDiffWithinAt
  · rintro _ ⟨z, hz, rfl⟩
    exact (inverseAt z hz).1.contDiffWithinAt

-- A nonzero minor need not be principal. If v has zero jth coordinate,
-- add one of its nonzero coordinates there. This linear change is elementary.
private theorem pivotChange (j : Fin m) (v : Point m) (nonzero : v ≠ 0) :
    ∃ L : Point m ≃L[ℝ] Point m, L v j ≠ 0 ∧ ∀ z i, i ≠ j → L z i = z i := by
  by_cases pivot : v j = 0
  · obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
      by_contra! none
      apply nonzero
      ext i
      exact none i
    have distinct : i ≠ j := fun same => hi (same.symm ▸ pivot)
    let e := EuclideanSpace.single j (1 : ℝ)
    let shear : Point m →L[ℝ] Point m :=
      ContinuousLinearMap.id ℝ _ + (EuclideanSpace.proj i).smulRight e
    have value (z) : shear z = z + z i • e := rfl
    have fixed (z) (k) (other : k ≠ j) : shear z k = z k := by
      simp [value, e, other]
    have injective : Function.Injective shear := by
      intro z w same
      have equal : z i = w i := (fixed z i distinct).symm.trans
        ((congrArg (fun u : Point m => u i) same).trans (fixed w i distinct))
      rw [value, value, equal] at same
      exact add_right_cancel same
    have bijective : Function.Bijective shear := ⟨injective,
      (LinearMap.injective_iff_surjective (f := shear.toLinearMap)).mp injective⟩
    refine ⟨(LinearEquiv.ofBijective shear.toLinearMap bijective).toContinuousLinearEquiv, ?_, fixed⟩
    change shear v j ≠ 0
    simpa [value, pivot, e] using hi
  · exact ⟨ContinuousLinearEquiv.refl ℝ _, pivot, fun _ _ _ => rfl⟩

-- Formula (8.129) replaces the jth output by its input coordinate.
private def keepCoordinate (j : Fin m) (f : Point m → Point m) (z : Point m) :=
  f z + (z j - f z j) • EuclideanSpace.single j (1 : ℝ)

private theorem keepCoordinate_fixed (j : Fin m) (f : Point m → Point m) (z : Point m) :
    keepCoordinate j f z j = z j ∧ ∀ i, i ≠ j → keepCoordinate j f z i = f z i := by
  constructor
  · simp [keepCoordinate]
  · intro i other
    simp [keepCoordinate, other]

private theorem keepCoordinate_smooth (j : Fin m) (smooth : ContDiffAt ℝ order f x) :
    ContDiffAt ℝ order (keepCoordinate j f) x := by
  have coordinate : ContDiff ℝ order (fun z : Point m => z j) :=
    (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff
  exact smooth.add ((coordinate.contDiffAt.sub (coordinate.contDiffAt.comp x smooth)).smul
    contDiffAt_const)

-- The unaltered rows of D annihilate a vector only when it is a multiple
-- of v = D⁻¹eⱼ. Keeping coordinate j kills this last possibility if vⱼ ≠ 0.
private theorem keepCoordinate_regular {D : Point m ≃L[ℝ] Point m} (j : Fin m)
    (derivative : HasFDerivAt f (D : Point m →L[ℝ] Point m) x)
    (pivot : D.symm (EuclideanSpace.single j 1) j ≠ 0) :
    (fderiv ℝ (keepCoordinate j f) x).IsInvertible := by
  let e := EuclideanSpace.single j (1 : ℝ)
  let P : Point m →L[ℝ] ℝ := EuclideanSpace.proj j
  let A := D.toContinuousLinearMap + (P - P.comp D.toContinuousLinearMap).smulRight e
  have der : HasFDerivAt (keepCoordinate j f) A x :=
    derivative.add ((P.hasFDerivAt.sub (P.hasFDerivAt.comp x derivative)).smul_const e)
  have trivialKernel (z : Point m) (zero : A z = 0) : z = 0 := by
    have first : z j = 0 := (keepCoordinate_fixed j D z).1.symm.trans
      (congrArg (fun u : Point m => u j) zero)
    change D z + (z j - D z j) • e = 0 at zero
    rw [first, zero_sub, neg_smul, ← sub_eq_add_neg, sub_eq_zero] at zero
    have multiple : z = D z j • D.symm e := by
      apply D.injective
      rw [map_smul, D.apply_symm_apply]
      exact zero
    have component := congrArg (fun u : Point m => u j) multiple
    change z j = D z j * D.symm e j at component
    have coefficient := (mul_eq_zero.mp (component.symm.trans first)).resolve_right pivot
    exact multiple.trans (by rw [coefficient, zero_smul])
  have injective : Function.Injective A := by
    intro z w same
    exact sub_eq_zero.mp (trivialKernel (z-w) (by rw [map_sub, same, sub_self]))
  have bijective : Function.Bijective A :=
    ⟨injective, (LinearMap.injective_iff_surjective (f := A.toLinearMap)).mp injective⟩
  rw [der.fderiv]
  exact ⟨(LinearEquiv.ofBijective A.toLinearMap bijective).toContinuousLinearEquiv, rfl⟩

-- In the new coordinates h = f ∘ g⁻¹ changes only the remaining slot j.
private theorem attachLastCoordinate (positive : order ≠ 0) (j : Fin m)
    (smooth : ∀ᶠ z in 𝓝 x, ContDiffAt ℝ order f z)
    (regular : (fderiv ℝ f x).IsInvertible)
    (pivot : (fderiv ℝ (keepCoordinate j f) x).IsInvertible)
    (previous : factorsAt order x (keepCoordinate j f)) : factorsAt order x f := by
  let g := keepCoordinate j f
  have smoothG : ∀ᶠ z in 𝓝 x, ContDiffAt ℝ order g z :=
    smooth.mono fun _ hz => keepCoordinate_smooth j hz
  obtain ⟨U, V, inverse, inside, _, diffeo, derivative⟩ :=
    inverseForFactorization (G := univ) univ_mem positive smoothG pivot
  obtain ⟨openU, openV, forward, _, undo, right, _, smoothBack⟩ := diffeo
  have nearV := openV.mem_nhds (forward inside)
  let h := f ∘ inverse
  have continuousBack := smoothBack.continuousOn.continuousAt nearV
  have tends : Tendsto inverse (𝓝 (g x)) (𝓝 x) := by
    change Tendsto inverse (𝓝 (g x)) (𝓝 (inverse (g x))) at continuousBack
    rwa [undo inside] at continuousBack
  have smoothH : ∀ᶠ u in 𝓝 (g x), ContDiffAt ℝ order h u := by
    filter_upwards [nearV, tends.eventually smooth] with u hu smoothAtU
    exact smoothAtU.comp u (smoothBack.contDiffAt (openV.mem_nhds hu))
  have atImage : HasFDerivAt f (fderiv ℝ f x) (inverse (g x)) := by
    rw [undo inside]
    exact (smooth.self_of_nhds.differentiableAt positive).hasFDerivAt
  have invertible : (fderiv ℝ h (g x)).IsInvertible := by
    unfold h
    rw [(atImage.comp _ derivative).fderiv]
    exact regular.comp pivot.inverse
  obtain ⟨A, B, back, base, within, last, _⟩ :=
    inverseForFactorization nearV positive smoothH invertible
  have same (u) (_ : u ∈ V) (i) (other : i ≠ j) :
      f (inverse u) i = g (inverse u) i := ((keepCoordinate_fixed j f _).2 i other).symm
  obtain ⟨product, fixed⟩ := p531_l04 f g inverse U V j undo right same
  have elementary : definition_8_6_3 order A B h back j :=
    ⟨last, fun u hu => fixed u (within hu)⟩
  have oneStep : factorsAt order (g x) h :=
    ⟨A, last.1.mem_nhds base, h, .single elementary, fun _ _ => rfl⟩
  exact (previous.comp oneStep smoothG.self_of_nhds.continuousAt).congr
    (eventually_of_mem (openU.mem_nhds inside) fun _ hz => product hz)

-- Induct on the active coordinates of (8.128). The shear is made in the
-- input space, so the fixed coordinates of the original map stay fixed.
private theorem factorActive (positive : order ≠ 0) (active : Finset (Fin m))
    (smooth : ∀ᶠ z in 𝓝 x, ContDiffAt ℝ order f z)
    (regular : (fderiv ℝ f x).IsInvertible)
    (fixed : ∀ᶠ z in 𝓝 x, ∀ i ∉ active, f z i = z i) : factorsAt order x f := by
  induction active using Finset.induction_on generalizing x f with
  | empty =>
    refine ⟨{z | ∀ i ∉ (∅ : Finset (Fin m)), f z i = z i}, fixed, id, .identity _, ?_⟩
    intro z hz
    ext i
    exact (hz i (by simp)).symm
  | @insert j active fresh inductionHypothesis =>
    obtain ⟨D, derivative⟩ := regular
    let e := EuclideanSpace.single j (1 : ℝ)
    have nonzero : D.symm e ≠ 0 := by
      intro zero
      have vanishes : e = 0 := by simpa using congrArg D zero
      have value := congrArg (fun z : Point m => z j) vanishes
      simp [e] at value
    obtain ⟨L, pivot, unchanged⟩ := pivotChange j (D.symm e) nonzero
    let F := f ∘ L.symm
    let b := L x
    let T := L.symm.trans D
    have undo : L.symm b = x := L.symm_apply_apply x
    have tends : Tendsto L.symm (𝓝 b) (𝓝 x) := by
      have limit : Tendsto L.symm (𝓝 b) (𝓝 (L.symm b)) := L.symm.continuous.continuousAt
      rwa [undo] at limit
    have smoothF : ∀ᶠ z in 𝓝 b, ContDiffAt ℝ order F z :=
      (tends.eventually smooth).mono fun z hz => hz.comp z L.symm.contDiff.contDiffAt
    have atImage : HasFDerivAt f (D : Point m →L[ℝ] Point m) (L.symm b) := by
      rw [undo, derivative]
      exact (smooth.self_of_nhds.differentiableAt positive).hasFDerivAt
    have derivativeF : HasFDerivAt F (T : Point m →L[ℝ] Point m) b :=
      atImage.comp b L.symm.toContinuousLinearMap.hasFDerivAt
    have regularF : (fderiv ℝ F b).IsInvertible := ⟨T, derivativeF.fderiv.symm⟩
    have kept := keepCoordinate_regular j derivativeF pivot
    have smaller : factorsAt order b (keepCoordinate j F) := by
      apply inductionHypothesis (smoothF.mono fun _ hz => keepCoordinate_smooth j hz) kept
      filter_upwards [tends.eventually fixed] with z hz
      intro i outside
      by_cases same : i = j
      · subst i
        exact (keepCoordinate_fixed j F z).1
      · have previous := hz i (by simp [same, outside])
        have unchangedBack : L.symm z i = z i := by
          have result := unchanged (L.symm z) i same
          rw [L.apply_symm_apply] at result
          exact result.symm
        exact ((keepCoordinate_fixed j F z).2 i same).trans (previous.trans unchangedBack)
    have factored := attachLastCoordinate positive j smoothF regularF kept smaller
    have elementary : definition_8_6_3 order univ univ L L.symm j :=
      ⟨⟨isOpen_univ, isOpen_univ, fun _ _ => trivial, fun _ _ => trivial,
        fun _ _ => L.symm_apply_apply _, fun _ _ => L.apply_symm_apply _,
        L.contDiff.contDiffOn, L.symm.contDiff.contDiffOn⟩, fun z _ => unchanged z⟩
    have start : factorsAt order x L :=
      ⟨univ, univ_mem, L, .single elementary, fun _ _ => rfl⟩
    exact (start.comp factored L.continuous.continuousAt).congr
      (Eventually.of_forall fun z => congrArg f (L.symm_apply_apply z))

-- §8.6.4 Proposition 2, 530:4–532:8. The factors all have the original
-- order of smoothness. The final neighborhood lies in the given domain.
theorem proposition_8_6_2 {G H : Set (Point m)} {inverse : Point m → Point m}
    (positive : order ≠ 0) (diffeo : definition_8_6_1 order G H f inverse) (inside : x ∈ G) :
    ∃ U, IsOpen U ∧ x ∈ U ∧ U ⊆ G ∧
      ∃ product, ElementaryProduct order U product ∧ EqOn product f U := by
  obtain ⟨openG, openH, into, _, undo, _, smooth, smoothBack⟩ := diffeo
  have near := openG.mem_nhds inside
  have derivative := (smooth.contDiffAt near).differentiableAt positive
  have inverseDerivative :=
    (smoothBack.contDiffAt (openH.mem_nhds (into inside))).differentiableAt positive
  have identity := (inverseDerivative.hasFDerivAt.comp x derivative.hasFDerivAt).unique
    ((hasFDerivAt_id _).congr_of_eventuallyEq (eventually_of_mem near fun _ h => undo h))
  let A := fderiv ℝ f x
  have injective : Function.Injective A := by
    intro v w same
    calc
      v = fderiv ℝ inverse (f x) (A v) := (DFunLike.congr_fun identity v).symm
      _ = fderiv ℝ inverse (f x) (A w) := by rw [same]
      _ = w := DFunLike.congr_fun identity w
  have bijective : Function.Bijective A :=
    ⟨injective, (LinearMap.injective_iff_surjective (f := A.toLinearMap)).mp injective⟩
  have regular : A.IsInvertible :=
    ⟨(LinearEquiv.ofBijective A.toLinearMap bijective).toContinuousLinearEquiv, rfl⟩
  have smoothNear : ∀ᶠ z in 𝓝 x, ContDiffAt ℝ order f z :=
    eventually_of_mem near fun _ hz => smooth.contDiffAt (openG.mem_nhds hz)
  obtain ⟨V, nearV, product, factors, agrees⟩ :=
    factorActive positive Finset.univ smoothNear regular (by simp)
  obtain ⟨U, subset, openU, base⟩ := _root_.mem_nhds_iff.mp (inter_mem near nearV)
  have smaller : U ⊆ V := fun _ hz => (subset hz).2
  exact ⟨U, openU, base, fun _ hz => (subset hz).1, product,
    factors.restrict smaller, agrees.mono smaller⟩

abbrev LocalElementaryFactorization := @proposition_8_6_2

end Elementary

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
