import Zorich.MathematicalAnalysis1.Chapter08.Restricted
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Geometry.Euclidean.Angle.Unoriented.TriangleInequality
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Topology.EMetricSpace.BoundedVariation
import Mathlib.Topology.Algebra.Module.Cardinality

namespace Zorich.MathematicalAnalysis1.Chapter08
noncomputable section
open Chapter07 Set Filter Topology Metric Module Real
open scoped RealInnerProductSpace ContDiff
variable {m n k : ℕ} {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ E] [FiniteDimensional ℝ V]

-- 559:12-16 The polynomial path from Fig. 8.9 cannot lie locally in a regular plane curve: its two velocities force every defining differential to vanish.
theorem exercise_8_7_1_a (F : ℝ × ℝ → ℝ) (h : DifferentiableAt ℝ F (0,0))
    (s : ∀ᶠ q in 𝓝 ((0,0) : ℝ × ℝ), q ∈ Set.range (fun t : ℝ => (t^2-1,t*(t^2-1))) → F q=0) :
    fderiv ℝ F (0,0)=0 := by
  let γ := fun t : ℝ => (t^2-1,t*(t^2-1))
  let L := fderiv ℝ F (0,0)
  have vel (t : ℝ) (a : γ t=(0,0)) : L (2*t,3*t^2-1)=0 := by
    have d : HasFDerivAt F L (γ t) := by rw [a]; exact h.hasFDerivAt
    have k : HasDerivAt γ (2*t,3*t^2-1) t := (figure_8_9.2 t).1
    have b : Tendsto γ (𝓝 t) (𝓝 (0,0)) := by rw [← a]; exact k.continuousAt
    have e : F ∘ γ =ᶠ[𝓝 t] fun _ => 0 := (b.eventually s).mono fun u hu => hu ⟨u,rfl⟩
    exact (d.comp_hasDerivAt t k).unique ((hasDerivAt_const _ _).congr_of_eventuallyEq e)
  have l := vel (-1) (by norm_num [γ]); have r := vel 1 (by norm_num [γ]); norm_num at l r
  change L=0; apply ContinuousLinearMap.ext; rintro ⟨x,y⟩
  have q : (x,y) = ((y-x)/4) • ((-2,2):ℝ × ℝ) + ((y+x)/4) • ((2,2):ℝ × ℝ) := by ext <;> simp <;> ring
  rw [q,map_add,map_smul,map_smul,l,r];simp

-- 559:12-19 For open parameter blocks the graph straightens by a C¹ shear, and its second projection is precisely the support. The first coordinate retains every parameter, including self-intersections.
theorem exercise_8_7_1_b (I : Set E) (f : E → V) (o : IsOpen I) (c : ContDiffOn ℝ 1 f I) :
    let G := {z : E × V | z.1∈I ∧ z.2=f z.1}
    Prod.snd '' G=f '' I ∧ InjOn Prod.fst G ∧
      definition_8_6_1 1 (I ×ˢ univ) (I ×ˢ univ) (fun z => (z.1,z.2-f z.1)) (fun z => (z.1,z.2+f z.1)) ∧
      (fun z : E × V => (z.1,z.2-f z.1)) '' G=I ×ˢ {0} := by
  intro G; refine ⟨?_,?_,?_,?_⟩
  · ext y; constructor
    · rintro ⟨⟨x,z⟩,⟨hx,hz⟩,rfl⟩; exact ⟨x,hx,hz.symm⟩
    · rintro ⟨x,hx,rfl⟩; exact ⟨(x,f x),⟨hx,rfl⟩,rfl⟩
  · rintro x ⟨_,a⟩ y ⟨_,b⟩ t;exact Prod.ext t (a.trans ((congrArg f t).trans b.symm))
  · have k := c.comp (contDiffOn_fst (n := 1) (s := I ×ˢ (univ : Set V))) (fun _ t => t.1)
    refine ⟨o.prod isOpen_univ,o.prod isOpen_univ,fun _ t => t,fun _ t => t,?_,?_,
      contDiffOn_fst.prodMk (contDiffOn_snd.sub k),contDiffOn_fst.prodMk (contDiffOn_snd.add k)⟩ <;> intro z _ <;> simp
  · ext ⟨x,y⟩; simp [G,Prod.ext_iff];aesop

-- 559:20-29 If chart inverses on the surface are given by smooth ambient coordinate projections in adapted coordinates, both transition germs are smooth.
theorem exercise_8_7_1_c (f g : E → V) (p q : V → E) (x y : E) (a : ContDiffAt ℝ 1 f x) (b : ContDiffAt ℝ 1 g y)
    (h : f x=g y) (i : ContDiffAt ℝ 1 p (f x)) (j : ContDiffAt ℝ 1 q (g y)) :
    ContDiffAt ℝ 1 (p ∘ g) y ∧ ContDiffAt ℝ 1 (q ∘ f) x := by rw [h] at i; rw [← h] at j;exact ⟨i.comp _ b,j.comp _ a⟩

-- 559:20–29. In the chart of Definition 1 the last coordinates vanish.
-- Reading the first k coordinates and putting the zeros back recovers the point.
private theorem surfaceProjection {S : Set (Point n)} {z : Point n} {p : ℕ}
    (surface : definition_8_7_1 p k S) (onSurface : z ∈ S) :
    ∃ (project : Point n → Point k) (restore : Point k → Point n),
      ContDiffAt ℝ p project z ∧ ContDiffAt ℝ p restore (project z) ∧
      ∀ᶠ w in 𝓝 z, w ∈ S → restore (project w) = w := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le surface.1
  obtain ⟨U, chart, inverse, inside, diffeo, image⟩ := surface.2 z onSurface
  have flat := (figure_8_10 diffeo).mp image
  obtain ⟨openU, openCube, intoCube, _, undo, _, smoothChart, smoothInverse⟩ := diffeo
  let split : Point (k+m) ≃L[ℝ] (Point k × Point m) := EuclideanSpace.finAddEquivProd
  let project := fun w => (split (chart w)).1
  let insertZero := fun u : Point k => split.symm (u, 0)
  have recover (w) (localPoint : w ∈ U) (inSurface : w ∈ S) :
      insertZero (project w) = chart w := by
    have tailZero : (split (chart w)).2 = 0 :=
      (splitTail (chart w)).mpr ((flat w localPoint).mp inSurface)
    apply split.injective
    unfold insertZero
    rw [split.apply_symm_apply]
    exact Prod.ext rfl tailZero.symm
  have insertSmooth : ContDiff ℝ p insertZero :=
    split.symm.contDiff.comp (contDiff_id.prodMk contDiff_const)
  have inCube : insertZero (project z) ∈ cube (k+m) := by
    rw [recover z inside onSurface]
    exact intoCube inside
  refine ⟨project, inverse ∘ insertZero, ?_, ?_, ?_⟩
  · exact (split.contDiff.contDiffAt.comp z
      (smoothChart.contDiffAt (openU.mem_nhds inside))).fst
  · exact (smoothInverse.contDiffAt (openCube.mem_nhds inCube)).comp _ insertSmooth.contDiffAt
  · filter_upwards [openU.mem_nhds inside] with w hw
    intro inSurface
    exact (congrArg inverse (recover w hw inSurface)).trans (undo hw)

-- Factoring f through the projected parameters forces their differential to
-- be injective. It is a square map, so the inverse function theorem applies.
private theorem regularProjection {p : ℕ} (positive : (p : ℕ∞ω) ≠ 0)
    {f : Point k → Point n} {x : Point k} {coordinates : Point k → Point k}
    {restore : Point k → Point n} (smooth : ContDiffAt ℝ p f x)
    (fullRank : p523_l10 f x = k) (smoothCoordinates : ContDiffAt ℝ p coordinates x)
    (smoothRestore : ContDiffAt ℝ p restore (coordinates x))
    (factor : f =ᶠ[𝓝 x] restore ∘ coordinates) :
    (fderiv ℝ coordinates x).IsInvertible := by
  have injective : Function.Injective (fderiv ℝ f x) := by
    let A := fderiv ℝ f x
    have count := A.toLinearMap.finrank_range_add_finrank_ker
    change finrank ℝ A.range + finrank ℝ A.ker = finrank ℝ (Point k) at count
    change finrank ℝ A.range = k at fullRank
    rw [fullRank, p447_l36] at count
    have noKernel : finrank ℝ A.ker = 0 := by omega
    exact (LinearMap.ker_eq_bot (f := A.toLinearMap)).mp (Submodule.finrank_eq_zero.mp noKernel)
  have chain := (smoothRestore.differentiableAt positive).hasFDerivAt.comp x
    (smoothCoordinates.differentiableAt positive).hasFDerivAt
  have derivative := (smooth.differentiableAt positive).hasFDerivAt.unique
    (chain.congr_of_eventuallyEq factor)
  let D := fderiv ℝ coordinates x
  have oneToOne : Function.Injective D := by
    intro u v same
    apply injective
    rw [derivative]
    exact congrArg (fderiv ℝ restore (coordinates x)) same
  have bijective : Function.Bijective D :=
    ⟨oneToOne, (LinearMap.injective_iff_surjective (f := D.toLinearMap)).mp oneToOne⟩
  exact ⟨(LinearEquiv.ofBijective D.toLinearMap bijective).toContinuousLinearEquiv, rfl⟩

private theorem smoothChangeOfParameters {p : ℕ} (positive : (p : ℕ∞ω) ≠ 0)
    {S : Set (Point n)} {I J : Set (Point k)} {f g : Point k → Point n}
    (surface : definition_8_7_1 p k S)
    (openI : IsOpen I) (param : BijOn f I S) (smooth : ContDiffOn ℝ p f I)
    (regular : ∀ x ∈ I, p523_l10 f x = k)
    (openJ : IsOpen J) (into : MapsTo g J S) (otherSmooth : ContDiffOn ℝ p g J) :
    ContDiffOn ℝ p (Function.invFunOn f I ∘ g) J := by
  intro y inJ
  obtain ⟨x, inI, samePoint⟩ := param.surjOn (into inJ)
  obtain ⟨project, restore, smoothProject, smoothRestore, recover⟩ :=
    surfaceProjection surface (param.mapsTo inI)
  let coordinates := project ∘ f
  have smoothAtX := smooth.contDiffAt (openI.mem_nhds inI)
  have smoothCoordinates : ContDiffAt ℝ p coordinates x := smoothProject.comp x smoothAtX
  have nearX : ∀ᶠ u in 𝓝 x, u ∈ I ∧ restore (coordinates u) = f u := by
    filter_upwards [openI.mem_nhds inI, smoothAtX.continuousAt.eventually recover] with u hu back
    exact ⟨hu, back (param.mapsTo hu)⟩
  have invertible := regularProjection positive smoothAtX (regular x inI) smoothCoordinates
    smoothRestore (nearX.mono fun _ h => h.2.symm)
  obtain ⟨A, B, localInverse, _, inB, restrict, diffeo, _⟩ :=
    theorem_8_6_1 (G := {u | u ∈ I ∧ restore (coordinates u) = f u}) nearX
      smoothCoordinates positive invertible
  obtain ⟨_, openB, _, localMaps, _, rightInverse, _, smoothInverse⟩ := diffeo
  have nearTarget : B ∈ 𝓝 (project (g y)) := by
    rw [← samePoint]
    exact openB.mem_nhds inB
  rw [samePoint] at smoothProject recover
  have smoothAtY := otherSmooth.contDiffAt (openJ.mem_nhds inJ)
  have projected := smoothProject.comp y smoothAtY
  have localSmooth := (smoothInverse.contDiffAt nearTarget).comp y projected
  apply ContDiffAt.contDiffWithinAt
  apply localSmooth.congr_of_eventuallyEq
  -- Both parametrizations land in the slice. Equal projected coordinates
  -- give the same surface point, whose parameter is unique in I.
  have nearY := smoothAtY.continuousAt.eventually recover
  filter_upwards [openJ.mem_nhds inJ, projected.continuousAt.preimage_mem_nhds nearTarget, nearY] with t ht target back
  let u := localInverse (project (g t))
  have source : u ∈ I ∧ restore (coordinates u) = f u := restrict (localMaps target)
  have coincide : coordinates u = project (g t) := rightInverse target
  have sameImage : f u = g t :=
    source.2.symm.trans ((congrArg restore coincide).trans (back (into ht)))
  exact (congrArg (Function.invFunOn f I) sameImage.symm).trans
    (param.injOn.leftInvOn_invFunOn source.1)

-- §8.7 Exercise 1(c), 559:20–29. Supplied proof for every positive finite
-- order of smoothness. Each inverse is the set inverse on the indicated domain.
theorem exercise_8_7_1_c_charts {p : ℕ} (positive : (p : ℕ∞ω) ≠ 0)
    {S : Set (Point n)} {I J : Set (Point k)} {f g : Point k → Point n}
    (surface : definition_8_7_1 p k S)
    (openI : IsOpen I) (first : BijOn f I S) (smoothF : ContDiffOn ℝ p f I)
    (regularF : ∀ x ∈ I, p523_l10 f x = k)
    (openJ : IsOpen J) (second : BijOn g J S) (smoothG : ContDiffOn ℝ p g J)
    (regularG : ∀ y ∈ J, p523_l10 g y = k) :
    ContDiffOn ℝ p (Function.invFunOn f I ∘ g) J ∧
    ContDiffOn ℝ p (Function.invFunOn g J ∘ f) I :=
  ⟨smoothChangeOfParameters positive surface openI first smoothF regularF openJ second.mapsTo smoothG,
   smoothChangeOfParameters positive surface openJ second smoothG regularG openI first.mapsTo smoothF⟩
abbrev SmoothChangesOfSurfaceParameters := @exercise_8_7_1_c_charts

-- 559:31-33 The branch 0<ψ<π and −π<φ<π is regular. Inclination is uniquely recovered from z; the azimuth is the ordinary slit-plane argument.
theorem exercise_8_7_2_a (u v : ℝ) (h : u∈Ioo 0 π) (j : v∈Ioo (-π) π) :
    let z := figure_8_6 1 u v
    sin u≠0 ∧ arccos z.2.2=u ∧ polarCoord (z.1,z.2.1)=(sin u,v) := by
  have a := sin_pos_of_pos_of_lt_pi h.1 h.2
  refine ⟨a.ne',by simp [figure_8_6,arccos_cos h.1.le h.2.le],?_⟩
  simpa [figure_8_6,polarCoord_symm_apply] using polarCoord.right_inv (show (sin u,v) ∈ polarCoord.target from ⟨a,j⟩)

-- 559:31-40 For each angle before the final azimuth use (0,π); the cosine and the sine-scaled tail determine the angle and tail at each recursive step.
theorem exercise_8_7_2_b (u : ℝ) (h : u∈Ioo 0 π) (z : Point n) :
    arccos (cos u)=u ∧ (sin u)⁻¹ • (sin u • z)=z ∧ (sin 0 • z=0) ∧ (sin π • z=0) := by
  exact ⟨arccos_cos h.1.le h.2.le,inv_smul_smul₀ (sin_pos_of_pos_of_lt_pi h.1 h.2).ne' _,by simp,by simp⟩

-- Only the last angle goes round a full circle.
def sphereAngleBox (n : ℕ) : Set (Fin n → ℝ) :=
  univ.pi fun index => Ioo (if index.val + 1 = n then -π else 0) π

private theorem angleBox_step (angles : Fin (n+2) → ℝ) :
    angles ∈ sphereAngleBox (n+2) ↔
      angles 0 ∈ Ioo 0 π ∧ (fun index : Fin (n+1) => angles index.succ) ∈ sphereAngleBox (n+1) := by
  simp [sphereAngleBox, Set.mem_pi, Fin.forall_fin_succ]

private theorem polarPlane (radius : ℝ) (angles : Fin 1 → ℝ) :
    p522_l04 radius angles = Fin.cons (radius * cos (angles 0))
      (fun _ : Fin 1 => radius * sin (angles 0)) := by
  rw [polarCoordinates_split]
  congr 1
  funext index
  simp [p522_l04]

private theorem polarUnique {radius otherRadius : ℝ} {angles otherAngles : Fin (n+1) → ℝ}
    (positive : 0 < radius) (otherPositive : 0 < otherRadius)
    (inside : angles ∈ sphereAngleBox (n+1)) (otherInside : otherAngles ∈ sphereAngleBox (n+1))
    (samePoint : p522_l04 radius angles = p522_l04 otherRadius otherAngles) :
    radius = otherRadius ∧ angles = otherAngles := by
  induction n generalizing radius otherRadius with
  | zero =>
    rw [polarPlane, polarPlane, Fin.cons_inj] at samePoint
    have samePair : (radius, angles 0) = (otherRadius, otherAngles 0) := by
      apply polarCoord.symm.injOn
      · exact ⟨positive, by simpa using inside 0 (mem_univ _)⟩
      · exact ⟨otherPositive, by simpa using otherInside 0 (mem_univ _)⟩
      exact Prod.ext samePoint.1 (congrFun samePoint.2 0)
    refine ⟨congrArg Prod.fst samePair, ?_⟩
    funext index
    rw [show index = 0 by omega]
    exact congrArg Prod.snd samePair
  | succ n recoverTail =>
    obtain ⟨first, remaining⟩ := (angleBox_step angles).mp inside
    obtain ⟨otherFirst, otherRemaining⟩ := (angleBox_step otherAngles).mp otherInside
    rw [polarCoordinates_split radius angles, polarCoordinates_split otherRadius otherAngles,
      Fin.cons_inj] at samePoint
    obtain ⟨sameTailRadius, sameTail⟩ := recoverTail
      (mul_pos positive (sin_pos_of_mem_Ioo first))
      (mul_pos otherPositive (sin_pos_of_mem_Ioo otherFirst)) remaining otherRemaining samePoint.2
    have samePair : (radius, angles 0) = (otherRadius, otherAngles 0) := by
      apply polarCoord.symm.injOn
      · exact ⟨positive, lt_trans (neg_lt_zero.mpr pi_pos) first.1, first.2⟩
      · exact ⟨otherPositive, lt_trans (neg_lt_zero.mpr pi_pos) otherFirst.1, otherFirst.2⟩
      exact Prod.ext samePoint.1 sameTailRadius
    refine ⟨congrArg Prod.fst samePair, ?_⟩
    funext index
    cases index using Fin.cases with
    | zero => exact congrArg Prod.snd samePair
    | succ index => exact congrFun sameTail index

-- A nonzero last Cartesian coordinate avoids all poles and the azimuth cut.
private theorem polarRepresentative (point : Fin (n+2) → ℝ)
    (offCut : point (Fin.last (n+1)) ≠ 0) :
    ∃ radius : ℝ, 0 < radius ∧ ∃ angles ∈ sphereAngleBox (n+1), p522_l04 radius angles = point := by
  induction n with
  | zero =>
    let pair := (point 0, point (Fin.last 1))
    have inSource : pair ∈ polarCoord.source := Or.inr offCut
    obtain ⟨positive, azimuth⟩ := polarCoord.map_source inSource
    have recovered := polarCoord.left_inv inSource
    refine ⟨(polarCoord pair).1, positive, fun _ => (polarCoord pair).2, ?_, ?_⟩
    · intro index _
      rw [show index = 0 by omega]
      simpa using (show (polarCoord pair).2 ∈ Ioo (-π) π from azimuth)
    · rw [polarPlane]
      funext index
      cases index using Fin.cases with
      | zero => exact congrArg Prod.fst recovered
      | succ index =>
        rw [show index = 0 by omega, Fin.cons_succ]
        exact congrArg Prod.snd recovered
  | succ n representTail =>
    obtain ⟨tailRadius, tailPositive, tailAngles, tailInside, tailPoint⟩ :=
      representTail (fun index => point index.succ) offCut
    let pair := (point 0, tailRadius)
    have inSource : pair ∈ polarCoord.source := Or.inr tailPositive.ne'
    obtain ⟨positive, inclination⟩ := polarCoord.map_source inSource
    have recovered := polarCoord.left_inv inSource
    have radial : (polarCoord pair).1 * sin (polarCoord pair).2 = tailRadius :=
      congrArg Prod.snd recovered
    have firstPositive : 0 < (polarCoord pair).2 := by
      by_contra! nonpositive
      exact tailPositive.not_ge (radial ▸ mul_nonpos_of_nonneg_of_nonpos
        (le_of_lt positive) (sin_nonpos_of_nonpos_of_neg_pi_le nonpositive inclination.1.le))
    refine ⟨(polarCoord pair).1, positive, Fin.cons (polarCoord pair).2 tailAngles, ?_, ?_⟩
    · rw [angleBox_step]
      simpa only [Fin.cons_zero, Fin.cons_succ] using
        And.intro (show (polarCoord pair).2 ∈ Ioo 0 π from ⟨firstPositive, inclination.2⟩) tailInside
    · rw [polarCoordinates_split]
      simp only [Fin.cons_zero, Fin.cons_succ, radial, tailPoint]
      have horizontal : (polarCoord pair).1 * cos (polarCoord pair).2 = point 0 :=
        congrArg Prod.fst recovered
      rw [horizontal]
      exact Fin.cons_self_tail point

private theorem polarRadiusSquared (radius : ℝ) (angles : Fin n → ℝ) :
    ∑ index, (p522_l04 radius angles index)^2 = radius^2 := by
  induction n generalizing radius with
  | zero => simp [p522_l04]
  | succ n tailLength =>
    rw [polarCoordinates_split, Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, tailLength]
    linear_combination radius^2 * sin_sq_add_cos_sq (angles 0)

private theorem maximalAngleBox {larger : Set (Fin (n+1) → ℝ)} (openLarger : IsOpen larger)
    (extendsBox : sphereAngleBox (n+1) ⊆ larger)
    (unique : InjOn (p522_l04 (m := n+1) 1) larger) : larger = sphereAngleBox (n+1) := by
  let closedBox : Set (Fin (n+1) → ℝ) :=
    univ.pi fun index => Icc (if index.val + 1 = n+1 then -π else 0) π
  have closed : IsClosed closedBox := isClosed_set_pi fun _ _ => isClosed_Icc
  have boxInterior : interior closedBox = sphereAngleBox (n+1) := by
    simp only [closedBox, interior_pi_set finite_univ, interior_Icc, sphereAngleBox]
  have contained : larger ⊆ closedBox := by
    intro angles inLarger
    by_contra outside
    obtain ⟨intervals, neighborhoods, rectangle⟩ :=
      isOpen_pi_iff'.mp (openLarger.inter closed.isOpen_compl) angles ⟨inLarger, outside⟩
    have denseAngles := (countable_range (fun k : ℤ => (k : ℝ) * π)).dense_compl ℝ
    choose generic avoidsZeros inIntervals using fun index =>
      denseAngles.exists_mem_open (neighborhoods index).1 ⟨angles index, (neighborhoods index).2⟩
    have inRectangle := rectangle (show generic ∈ univ.pi intervals from fun i _ => inIntervals i)
    have offCut : p522_l04 1 generic (Fin.last (n+1)) ≠ 0 := by
      simp only [p522_l04, Fin.val_last, lt_self_iff_false, dite_false, mul_one, one_mul]
      exact Finset.prod_ne_zero_iff.mpr fun i _ zeroSine =>
        avoidsZeros i (Real.sin_eq_zero_iff.mp zeroSine)
    obtain ⟨radius, positive, canonical, inside, samePoint⟩ :=
      polarRepresentative (p522_l04 1 generic) offCut
    have length := polarRadiusSquared radius canonical
    rw [samePoint, polarRadiusSquared] at length
    have unitRadius : radius = 1 := by nlinarith
    subst radius
    have coincident := unique (extendsBox inside) inRectangle.1 samePoint
    have inInterior : canonical ∈ interior closedBox := by rwa [boxInterior]
    exact inRectangle.2 (coincident ▸ interior_subset inInterior)
  refine Subset.antisymm ?_ extendsBox
  rw [← boxInterior]
  exact interior_maximal contained openLarger

private def polarBox (n : ℕ) : Set (Fin (n+1) → ℝ) :=
  {parameters | 0 < parameters 0 ∧ (fun i : Fin n => parameters i.succ) ∈ sphereAngleBox n}

-- The Jacobian gives local inverses. Uniqueness in the box makes them agree on overlaps.
private theorem smoothPolarInverse (n : ℕ) :
    ∃ inverse, definition_8_6_1 ∞ (polarBox (n+1))
      (polarCoordinates (n+1) '' polarBox (n+1)) (polarCoordinates (n+1)) inverse := by
  let forward := polarCoordinates (n+1)
  let domain := polarBox (n+1)
  let inverse := Function.invFunOn forward domain
  have openBox : IsOpen (sphereAngleBox (n+1)) :=
    isOpen_set_pi finite_univ fun _ _ => isOpen_Ioo
  have openDomain : IsOpen domain :=
    (isOpen_lt continuous_const (continuous_apply 0)).inter
      (openBox.preimage (continuous_pi fun i => continuous_apply i.succ))
  have unique : InjOn forward domain := by
    intro parameters inside other otherInside samePoint
    obtain ⟨sameRadius, sameAngles⟩ :=
      polarUnique (n := n) (angles := fun i => parameters i.succ)
        (otherAngles := fun i => other i.succ) inside.1 otherInside.1 inside.2 otherInside.2 samePoint
    funext index
    cases index using Fin.cases with
    | zero => exact sameRadius
    | succ i => exact congrFun sameAngles i
  have recover : LeftInvOn inverse forward domain := unique.leftInvOn_invFunOn
  have neighborhood (point) (inImage : point ∈ forward '' domain) (order : ℕ) :
      ∃ patch ∈ 𝓝 point, patch ⊆ forward '' domain ∧ ContDiffAt ℝ order inverse point := by
    obtain ⟨parameters, inside, rfl⟩ := inImage
    have regular : (fderiv ℝ forward parameters).det ≠ 0 := by
      rw [(p522_l11 (n+1) parameters).1]
      refine mul_ne_zero (pow_ne_zero _ (ne_of_gt inside.1)) (Finset.prod_ne_zero_iff.mpr ?_)
      intro index _
      by_cases last : index.val + 1 = n+1
      · simp [last]
      have bounds : parameters index.succ ∈ Ioo 0 π := by
        simpa only [if_neg last] using inside.2 index (mem_univ _)
      exact pow_ne_zero _ (sin_pos_of_mem_Ioo bounds).ne'
    have invertible : (fderiv ℝ forward parameters).IsInvertible :=
      ⟨(fderiv ℝ forward parameters).toContinuousLinearEquivOfDetNeZero regular, by simp⟩
    obtain ⟨source, patch, localInverse, _, inPatch, withinDomain, chart, _⟩ :=
      theorem_8_6_1 (p := order+1) (openDomain.mem_nhds inside)
        (polarCoordinates_smooth (n+1) (order+1 : ℕ)).contDiffAt (by simp) invertible
    obtain ⟨_, openPatch, _, localMaps, _, localRight, _, localSmooth⟩ := chart
    have patchNear := openPatch.mem_nhds inPatch
    refine ⟨patch, patchNear, fun y hy => ⟨localInverse y, withinDomain (localMaps hy),
      localRight hy⟩, ?_⟩
    apply ((localSmooth.contDiffAt patchNear).of_le (by simp)).congr_of_eventuallyEq
    filter_upwards [patchNear] with y hy
    exact (congrArg inverse (localRight hy).symm).trans (recover (withinDomain (localMaps hy)))
  refine ⟨inverse, openDomain, isOpen_iff_mem_nhds.mpr ?_, mapsTo_image _ _,
    fun _ inImage => Function.invFunOn_mem inImage, recover, fun _ inImage =>
      Function.invFunOn_eq inImage, (polarCoordinates_smooth _ ∞).contDiffOn, ?_⟩
  · intro point inImage
    obtain ⟨patch, near, subset, _⟩ := neighborhood point inImage 0
    exact mem_of_superset near subset
  · apply contDiffOn_infty.mpr
    intro order point inImage
    obtain ⟨_, _, _, smooth⟩ := neighborhood point inImage order
    exact smooth.contDiffWithinAt

-- 559:31-40 Supplied proof for (8.117) at unit radius. The image is relatively
-- open in the sphere, with an inverse that extends smoothly to an ambient open set.
theorem exercise_8_7_2_b_maximal (n : ℕ) :
    let sphereMap := p522_l04 (m := n+1) 1
    let box := sphereAngleBox (n+1)
    IsOpen box ∧ ContDiff ℝ ∞ sphereMap ∧
    (∃ patch inverse, IsOpen patch ∧
      sphereMap '' box = patch ∩ {point | ∑ i, (point i)^2 = (1 : ℝ)} ∧
      ContDiffOn ℝ ∞ inverse patch ∧ LeftInvOn inverse sphereMap box) ∧
    (∀ larger, IsOpen larger → box ⊆ larger → InjOn sphereMap larger → larger = box) := by
  intro sphereMap box
  obtain ⟨inverse, _, openImage, _, _, recover, _, _, smooth⟩ := smoothPolarInverse n
  refine ⟨isOpen_set_pi finite_univ fun _ _ => isOpen_Ioo, ?_,
    ⟨_, fun point i => inverse point i.succ, openImage, ?_, ?_, ?_⟩,
    fun _ => maximalAngleBox⟩
  · apply contDiff_pi.mpr
    intro coordinate
    unfold sphereMap p522_l04
    split <;> fun_prop
  · ext point
    constructor
    · rintro ⟨angles, inside, rfl⟩
      refine ⟨⟨Fin.cons 1 angles, ?_, ?_⟩, ?_⟩
      · simpa only [polarBox, mem_setOf_eq, Fin.cons_zero, Fin.cons_succ, zero_lt_one,
          true_and] using inside
      · simp only [sphereMap, polarCoordinates, Fin.cons_zero, Fin.cons_succ]
      · simpa only [sphereMap, mem_setOf_eq, one_pow] using polarRadiusSquared 1 angles
    · rintro ⟨⟨parameters, inside, rfl⟩, unitLength⟩
      change ∑ i, (p522_l04 (parameters 0) (fun j : Fin (n+1) => parameters j.succ) i)^2 = 1
        at unitLength
      rw [polarRadiusSquared] at unitLength
      have positive : 0 < parameters 0 := inside.1
      have unitRadius : parameters 0 = 1 := by nlinarith
      exact ⟨fun j => parameters j.succ, inside.2, by unfold sphereMap polarCoordinates; rw [unitRadius]⟩
  · intro point inImage
    apply ContDiffAt.contDiffWithinAt
    apply contDiffAt_pi.mpr
    intro index
    exact (contDiffAt_apply ℝ ℝ index.succ _).comp point
      (smooth.contDiffAt (openImage.mem_nhds inImage))
  · intro angles inside
    have packed : Fin.cons (α := fun _ : Fin (n+2) => ℝ) 1 angles ∈ polarBox (n+1) := by
      simpa only [polarBox, mem_setOf_eq, Fin.cons_zero, Fin.cons_succ, zero_lt_one,
        true_and] using inside
    have unpacked := recover packed
    funext index
    simpa only [sphereMap, polarCoordinates, Fin.cons_zero, Fin.cons_succ] using
      congrFun unpacked index.succ

-- In three dimensions (8.116) writes the same coordinates in the order x,y,z.
theorem sphereAngleBox_three (angles : Fin 2 → ℝ) :
    (angles ∈ sphereAngleBox 2 ↔ angles 0 ∈ Ioo 0 π ∧ angles 1 ∈ Ioo (-π) π) ∧
    figure_8_6 1 (angles 0) (angles 1) =
      (p522_l04 1 angles 1, p522_l04 1 angles 2, p522_l04 1 angles 0) := by
  constructor
  · simp [sphereAngleBox, Fin.forall_fin_succ]
  · rw [polarCoordinates_split, polarPlane]
    rfl

-- 559:41-42 A positive-dimensional compact sphere has no single chart with open nonempty Euclidean image.

-- 559:41-42 A positive-dimensional compact sphere has no single chart with open nonempty Euclidean image.
theorem exercise_8_7_2_c [NeZero k] (g : sphere (0:Point (k+1)) 1 → Point k) (c : Continuous g) : ¬ IsOpen (Set.range g) := by
  intro h; haveI : CompactSpace (sphere (0:Point (k+1)) 1) := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  obtain ⟨x,hx⟩ := (NormedSpace.sphere_nonempty (E := Point (k+1))).mpr (show (0:ℝ)≤1 from zero_le_one)
  have b := isCompact_range c
  have e := IsClopen.eq_univ ⟨b.isClosed,h⟩ (show (Set.range g).Nonempty from ⟨_,⟨⟨x,hx⟩,rfl⟩⟩)
  rw [e] at b;exact (not_compactSpace_iff.mpr (inferInstance : NoncompactSpace (Point k))) (isCompact_univ_iff.mp b)

-- 559:43-43 Two stereographic charts with distinct poles suffice for Earth and one is impossible.
theorem exercise_8_7_2_d (u v : sphere (0:Point 3) 1) (h : u≠v) :
    letI : Fact (finrank ℝ (Point 3)=2+1) := ⟨by simp [Point]⟩
    (stereographic' 2 u).source ∪ (stereographic' 2 v).source = univ := by
  ext x; simp only [stereographic'_source,mem_union,mem_compl_iff,mem_singleton_iff,mem_univ,iff_true]; exact or_iff_not_imp_left.mpr (fun e => fun eq => h ((not_not.mp e).symm.trans eq))

section SphereLength
open InnerProductGeometry
open scoped ENNReal

private theorem unitChord {x y : Point 3} (unitX : ‖x‖ = 1) (unitY : ‖y‖ = 1) :
    dist x y = 2 * sin (angle x y / 2) := by
  have cosine := cos_angle x y
  rw [unitX, unitY, one_mul, div_one] at cosine
  have halfAngle := cos_two_mul_eq_one_sub (angle x y / 2)
  rw [show 2 * (angle x y / 2) = angle x y by ring, cosine] at halfAngle
  have sineNonnegative := sin_nonneg_of_nonneg_of_le_pi
    (div_nonneg (angle_nonneg x y) (by norm_num : (0 : ℝ) ≤ 2)) (by linarith [angle_le_pi x y, pi_pos])
  have squares : dist x y ^ 2 = (2 * sin (angle x y / 2)) ^ 2 := by
    rw [dist_eq_norm, norm_sub_sq_real, unitX, unitY]
    linarith
  exact (sq_eq_sq₀ dist_nonneg (mul_nonneg (by norm_num) sineNonnegative)).mp squares

-- Cut the curve when its angular distance from its start reaches the
-- preceding level. No monotonicity or differentiability of the path is needed.
private theorem subdivisionLowerBound (curve : ℝ → Point 3) (start finish step : ℝ)
    (ordered : start ≤ finish) (continuousCurve : ContinuousOn curve (Icc start finish))
    (onSphere : ∀ t ∈ Icc start finish, ‖curve t‖ = 1) (stepNonnegative : 0 ≤ step)
    (count : ℕ) (endAngle : angle (curve start) (curve finish) = count * step) :
    ENNReal.ofReal (count * (2 * sin (step / 2))) ≤ eVariationOn curve (Icc start finish) := by
  induction count generalizing finish with
  | zero => simp
  | succ count inductionHypothesis =>
    have startUnit := onSphere start (left_mem_Icc.mpr ordered)
    have finishUnit := onSphere finish (right_mem_Icc.mpr ordered)
    have continuousAngle : ContinuousOn (fun t => angle (curve start) (curve t)) (Icc start finish) := by
      apply (continuous_arccos.comp_continuousOn
        (continuousOn_const.inner continuousCurve : ContinuousOn
          (fun t => ⟪curve start, curve t⟫) (Icc start finish))).congr
      intro t membership
      simp [angle, startUnit, onSphere t membership]
    have startAngle : angle (curve start) (curve start) = 0 := by
      apply angle_self
      intro vanishes
      simp [vanishes] at startUnit
    rw [Nat.cast_succ, add_mul, one_mul] at endAngle
    obtain ⟨cut, cutInside, cutAngle⟩ := intermediate_value_Icc ordered continuousAngle
      (show count * step ∈ Icc (angle (curve start) (curve start)) (angle (curve start) (curve finish))
        from ⟨by rw [startAngle]; positivity, by rw [endAngle]; exact le_add_of_nonneg_right stepNonnegative⟩)
    have prefixInside : Icc start cut ⊆ Icc start finish := Icc_subset_Icc le_rfl cutInside.2
    have prefixBound := inductionHypothesis cut cutInside.1 (continuousCurve.mono prefixInside)
      (fun t membership => onSphere t (prefixInside membership)) cutAngle
    have lastStep : step ≤ angle (curve cut) (curve finish) := by
      have triangle := angle_le_angle_add_angle (curve start) (curve cut) (curve finish)
      change angle (curve start) (curve cut) = count * step at cutAngle
      linarith
    have chordBound : 2 * sin (step / 2) ≤ dist (curve cut) (curve finish) := by
      rw [unitChord (onSphere cut cutInside) finishUnit]
      exact mul_le_mul_of_nonneg_left (sin_le_sin_of_le_of_le_pi_div_two
        (by linarith [pi_pos]) (by linarith [angle_le_pi (curve cut) (curve finish)])
        (by linarith)) (by norm_num)
    have suffixBound := eVariationOn.edist_le curve (left_mem_Icc.mpr cutInside.2)
      (right_mem_Icc.mpr cutInside.2)
    rw [edist_dist] at suffixBound
    have splitLength : eVariationOn curve (Icc start cut) + eVariationOn curve (Icc cut finish) =
        eVariationOn curve (Icc start finish) := by
      simpa using eVariationOn.Icc_add_Icc curve cutInside.1 cutInside.2 (mem_univ cut)
    rw [Nat.cast_succ, add_mul, one_mul, ← splitLength]
    exact ENNReal.ofReal_add_le.trans
      (add_le_add prefixBound ((ENNReal.ofReal_mono chordBound).trans suffixBound))

private theorem angleLengthBound (curve : ℝ → Point 3) (start finish : ℝ)
    (ordered : start ≤ finish) (continuousCurve : ContinuousOn curve (Icc start finish))
    (onSphere : ∀ t ∈ Icc start finish, ‖curve t‖ = 1) :
    ENNReal.ofReal (angle (curve start) (curve finish)) ≤ eVariationOn curve (Icc start finish) := by
  let total := angle (curve start) (curve finish)
  have nonnegative : 0 ≤ total := angle_nonneg _ _
  have shrinking := (tendsto_const_div_atTop_nhds_zero_nat total).div_const (2 : ℝ)
  rw [zero_div] at shrinking
  have limit : Tendsto (fun n : ℕ => total * sinc (total / n / 2)) atTop (𝓝 total) := by
    simpa only [Function.comp_apply, sinc_zero, mul_one] using
      ((continuous_sinc.tendsto 0).comp shrinking).const_mul total
  apply le_of_tendsto (ENNReal.tendsto_ofReal limit)
  filter_upwards [eventually_gt_atTop 0] with n positive
  have pieces : (n : ℝ) ≠ 0 := by positivity
  have fullAngle : total = n * (total / n) := by field_simp
  have chordSum : total * sinc (total / n / 2) = n * (2 * sin (total / n / 2)) := by
    by_cases coincident : total = 0
    · simp [coincident]
    rw [sinc_of_ne_zero (by positivity : total / n / 2 ≠ 0)]
    field_simp
  rw [chordSum]
  exact subdivisionLowerBound curve start finish (total / n) ordered continuousCurve onSphere
    (by positivity) n fullAngle

-- First move the north pole to x. A second reflection fixes x and sends
-- the meridian endpoint to y, even when no unique great circle is determined.
private theorem joiningMeridian (x y : Point 3) (unitX : ‖x‖ = 1) (unitY : ‖y‖ = 1) :
    ∃ arc : ℝ → Point 3, arc 0 = x ∧ arc (angle x y) = y ∧
      (∀ t, ‖arc t‖ = 1) ∧ ∀ s t, ⟪arc s, arc t⟫ = cos (s - t) := by
  let meridian := fun t : ℝ => WithLp.toLp 2 (![sin t, 0, cos t] : Fin 3 → ℝ)
  have innerMeridian (s t : ℝ) : ⟪meridian s, meridian t⟫ = cos (s - t) := by
    simp [meridian, EuclideanSpace.inner_toLp_toLp, dotProduct, Fin.sum_univ_succ, cos_sub]; ring
  have meridianUnit (t : ℝ) : ‖meridian t‖ = 1 := by
    have square := innerMeridian t t
    rw [real_inner_self_eq_norm_sq, sub_self, cos_zero] at square
    nlinarith [norm_nonneg (meridian t)]
  obtain ⟨rotate, pole⟩ : ∃ rotate : Point 3 ≃ₗᵢ[ℝ] Point 3, rotate (meridian 0) = x :=
    ⟨_, Submodule.reflection_sub ((meridianUnit 0).trans unitX.symm)⟩
  let endpoint := rotate (meridian (angle x y))
  let align := (ℝ ∙ (endpoint - y))ᗮ.reflection
  have fixesStart : align x = x := by
    apply Submodule.reflection_mem_subspace_eq_self
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left, inner_sub_right, sub_eq_zero]
    calc
      ⟪x, endpoint⟫ = ⟪rotate (meridian 0), endpoint⟫ := by rw [pole]
      _ = ⟪x, y⟫ := by
        simp [endpoint, rotate.inner_map_map, innerMeridian, cos_angle, unitX, unitY]
  have alignsEnd : align endpoint = y :=
    Submodule.reflection_sub (by simp [endpoint, meridianUnit, unitY])
  refine ⟨fun t => align (rotate (meridian t)), (congrArg align pole).trans fixesStart, alignsEnd, ?_, ?_⟩
  · intro t; simp [meridianUnit]
  · intro s t; rw [align.inner_map_map, rotate.inner_map_map, innerMeridian]

-- 559:44-46 Supplied proof: polygonal length is at least the central angle,
-- and the unit-speed great-circle arc attains that lower bound.
theorem p559_l45 (x y : Point 3) (unitX : ‖x‖ = 1) (unitY : ‖y‖ = 1) :
    let distance := arccos ⟪x, y⟫
    (∀ (curve : ℝ → Point 3) (a b : ℝ), a ≤ b → ContinuousOn curve (Icc a b) →
      (∀ t ∈ Icc a b, ‖curve t‖ = 1) → curve a = x → curve b = y →
      ENNReal.ofReal distance ≤ eVariationOn curve (Icc a b)) ∧
    ∃ arc : ℝ → Point 3, arc 0 = x ∧ arc distance = y ∧ (∀ t, ‖arc t‖ = 1) ∧
      (∀ s t, ⟪arc s, arc t⟫ = cos (s - t)) ∧ ContinuousOn arc (Icc 0 distance) ∧
      eVariationOn arc (Icc 0 distance) = ENNReal.ofReal distance := by
  have distanceFormula : arccos ⟪x, y⟫ = angle x y := by simp [angle, unitX, unitY]
  dsimp only
  rw [distanceFormula]
  constructor
  · intro curve a b ordered continuousCurve onSphere begins ends
    simpa only [begins, ends] using angleLengthBound curve a b ordered continuousCurve onSphere
  obtain ⟨arc, begins, ends, arcUnit, innerArc⟩ := joiningMeridian x y unitX unitY
  have shortArc : LipschitzOnWith 1 arc (Icc 0 (angle x y)) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro s insideS t insideT
    have separation : |s - t| ≤ π := abs_le.mpr
      ⟨by linarith [insideS.1, insideT.2, angle_le_pi x y],
        by linarith [insideT.1, insideS.2, angle_le_pi x y]⟩
    have arcAngle : angle (arc s) (arc t) = |s - t| := by
      rw [angle, arcUnit, arcUnit, one_mul, div_one, innerArc, ← cos_abs, arccos_cos (abs_nonneg _) separation]
    rw [unitChord (arcUnit s) (arcUnit t), arcAngle, Real.dist_eq, NNReal.coe_one, one_mul]
    linarith [Real.sin_le (show 0 ≤ |s - t| / 2 by positivity)]
  refine ⟨arc, begins, ends, arcUnit, innerArc, shortArc.continuousOn, le_antisymm ?_ ?_⟩
  · have timeBound := (monotone_id.monotoneOn (s := (univ : Set ℝ))).eVariationOn_le
      (mem_univ 0) (mem_univ (angle x y))
    have arcBound : eVariationOn arc (Icc 0 (angle x y)) ≤ eVariationOn id (Icc 0 (angle x y)) := by
      simpa using shortArc.comp_eVariationOn_le (mapsTo_id _)
    exact arcBound.trans (by simpa using timeBound)
  · simpa only [begins, ends] using angleLengthBound arc 0 (angle x y) (angle_nonneg x y)
      shortArc.continuousOn (fun t _ => arcUnit t)

end SphereLength

-- 559:44-49 No constant-scale plane map: a symmetric meridian pair ±u and perpendicular point v at angular distance t have equal cross distances arccos(cos² t); the same configuration at 2t is incompatible.
theorem exercise_8_7_2_e (t a b : ℝ) (h : 0<t) (k : t<π) (p : cos a=(cos t)^2) (q : cos b=(cos (2*t))^2)
    (l : 0≤a) (r : 0≤b) : ¬(a^2=2*t^2 ∧ b^2=2*(2*t)^2) := by
  rintro ⟨e,f⟩
  have g : b=2*a := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (show b^2=(2*a)^2 by nlinarith) with u|u
    · exact u
    · linarith
  rw [g,cos_two_mul,p,cos_two_mul] at q
  nlinarith [sq_pos_of_ne_zero (show cos t^2-1≠0 by nlinarith [sin_sq_add_cos_sq t,sq_pos_of_pos (sin_pos_of_pos_of_lt_pi h k)])]

-- 559:44-49 The image of a diameter has its center at the midpoint. Equal cross lengths in the plane then force a²=2t², independently of the scale.
theorem exercise_8_7_2_e_plane (u v w : Point 2) (a t c : ℝ) (p : 0<c) (h : ‖u‖=c*t) (k : ‖v‖=c*t) (j : ‖w‖=c*t)
    (s : ‖u-w‖=c*(2*t)) (l : ‖v-u‖=c*a) (r : ‖v-w‖=c*a) : a^2=2*t^2 := by
  have e := parallelogram_law_with_norm ℝ u w;rw [h,j,s] at e
  have z : u+w=0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (by nlinarith : ‖u+w‖^2=0))
  have m := parallelogram_law_with_norm ℝ v u
  rw [show w = -u by exact eq_neg_of_add_eq_zero_right z,sub_neg_eq_add] at r
  rw [k,h,r,l] at m;apply mul_left_cancel₀ (sq_pos_of_pos p).ne';nlinarith

-- 559:44-49 Rotate the pole to an arbitrary center. On its patch, compare orthogonal great circles at two small radii.
theorem p559_l44 (x : Point 3) (hx : ‖x‖=1) (U : Set (Point 3)) (o : U ∈ 𝓝 x)
    (f : Point 3 → Point 2) (c : ℝ) (hc : 0<c) :
    ¬ ∀ y ∈ U, ‖y‖=1 → ∀ z ∈ U, ‖z‖=1 → dist (f y) (f z)=c*arccos ⟪y,z⟫ := by
  intro h
  let u := fun t : ℝ => WithLp.toLp 2 (![sin t,0,cos t] : Fin 3 → ℝ)
  let v := fun t : ℝ => WithLp.toLp 2 (![0,sin t,cos t] : Fin 3 → ℝ)
  have cu : Continuous u := (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
    (continuous_pi fun i => by fin_cases i <;> simp <;> fun_prop)
  have cv : Continuous v := (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
    (continuous_pi fun i => by fin_cases i <;> simp <;> fun_prop)
  have uu (a b : ℝ) : ⟪u a,u b⟫=cos (a-b) := by
    simp [u,EuclideanSpace.inner_toLp_toLp,dotProduct,Fin.sum_univ_succ,cos_sub]; ring
  have vu (a b : ℝ) : ⟪v a,u b⟫=cos a*cos b := by
    simp [u,v,EuclideanSpace.inner_toLp_toLp,dotProduct,Fin.sum_univ_succ,mul_comm]
  have un (t : ℝ) : ‖u t‖=1 := by
    have k := uu t t;rw [real_inner_self_eq_norm_sq,sub_self,cos_zero] at k;nlinarith [norm_nonneg (u t)]
  have vn (t : ℝ) : ‖v t‖=1 := by
    have k : ‖v t‖^2=1 := by simp [v,EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_succ,sin_sq_add_cos_sq]
    nlinarith [norm_nonneg (v t)]
  obtain ⟨R,e⟩ : ∃ R : Point 3 ≃ₗᵢ[ℝ] Point 3, R (u 0)=x :=
    ⟨_,Submodule.reflection_sub ((un 0).trans hx.symm)⟩
  let F := fun y => f (R y)-f x
  have rule (y z : Point 3) (a : R y∈U) (b : R z∈U) (j : ‖y‖=1) (k : ‖z‖=1) :
      ‖F y-F z‖=c*arccos ⟪y,z⟫ := by
    simpa [F,sub_sub_sub_cancel_right,dist_eq_norm,R.inner_map_map] using
      h _ a (by simpa using j) _ b (by simpa using k)
  have near : ∀ᶠ t in 𝓝 (0:ℝ), R (u t)∈U ∧ R (u (-t))∈U ∧ R (v t)∈U := by
    have l : ∀ᶠ t in 𝓝 (0:ℝ), R (u t)∈U := ((R.continuous.comp cu).tendsto 0).eventually (by simpa [e] using o : ∀ᶠ y in 𝓝 (R (u 0)), y∈U)
    have m : v 0=u 0 := by simp [v,u]
    have j : ∀ᶠ t in 𝓝 (0:ℝ), R (v t)∈U := ((R.continuous.comp cv).tendsto 0).eventually (by simpa [m,e] using o : ∀ᶠ y in 𝓝 (R (v 0)), y∈U)
    exact l.and (((show Tendsto (fun r : ℝ => -r) (𝓝 0) (𝓝 0) by simpa using (show Tendsto (fun t : ℝ => t) (𝓝 0) (𝓝 0) from tendsto_id).neg).eventually l).and j)
  let A := fun t => arccos ((cos t)^2)
  have plane : ∀ᶠ t in 𝓝[>] (0:ℝ), (A t)^2=2*t^2 := by
    filter_upwards [near.filter_mono nhdsWithin_le_nhds,Ioo_mem_nhdsGT (show 0<π/2 by positivity)] with t l ht
    have a := l.1;have b := l.2.1;have d := l.2.2
    have z : R (u 0) ∈ U := e.symm ▸ mem_of_mem_nhds o
    have m : F (u 0)=0 := by simp [F,e]
    have j : arccos (cos t)=t := arccos_cos ht.1.le (by linarith [ht.2,pi_pos])
    apply exercise_8_7_2_e_plane (F (u t)) (F (v t)) (F (u (-t))) _ _ _ hc
    · simpa [m,uu,j] using rule _ _ a z (un _) (un _)
    · simpa [m,vu,j] using rule _ _ d z (vn _) (un _)
    · simpa [m,uu,j] using rule _ _ b z (un _) (un _)
    · rw [rule _ _ a b (un _) (un _),uu,show t- -t=2*t by ring,arccos_cos (by linarith [ht.1]) (by linarith [ht.2])]
    · rw [rule _ _ d a (vn _) (un _),vu,← sq]
    · rw [rule _ _ d b (vn _) (un _),vu,cos_neg,← sq]
  have dbl : Tendsto (fun t : ℝ => 2*t) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa using (show Continuous (fun t : ℝ => 2*t) by fun_prop).continuousWithinAt (x:=0) (s:=Ioi 0) |>.tendsto
    · filter_upwards [self_mem_nhdsWithin] with t ht; exact mul_pos (by norm_num : (0:ℝ)<2) (show 0<t from ht)
  obtain ⟨t,a,b,k⟩ := (plane.and ((dbl.eventually plane).and (Ioo_mem_nhdsGT pi_pos))).exists
  have ca (r : ℝ) : cos (A r)=cos r^2 := cos_arccos (by nlinarith [sq_nonneg (cos r)]) (by nlinarith [sin_sq_add_cos_sq r,sq_nonneg (sin r)])
  exact exercise_8_7_2_e _ _ _ k.1 k.2 (ca _) (ca _) (arccos_nonneg _) (arccos_nonneg _) ⟨a,b⟩

-- 560:4-10 Projection from a pole to the opposite tangent plane, translated to the orthogonal subspace.
abbrev figure_8_13 := @stereographic_apply

-- 560:5-7 The angle between two regular parametrized curves is the angle between their velocities.
def p560_l05 (γ η : ℝ → Point n) (t s : ℝ) := InnerProductGeometry.angle (deriv γ t) (deriv η s)

-- 560:8-10 In coordinates (x,y,z), the stereographic velocity formula scales inner products of tangent vectors by 4/(1−z)², hence preserves angles.
theorem exercise_8_7_2_f (x y z a b c u v w : ℝ) (h : x^2+y^2+z^2=1) (l : x*a+y*b+z*c=0) (r : x*u+y*v+z*w=0) (d : 1-z≠0) :
    let D := fun q m n => 2*(m*(1-z)+q*n)/(1-z)^2
    D x a c * D x u w + D y b c * D y v w = 4/(1-z)^2*(a*u+b*v+c*w) := by
  dsimp;field_simp;linear_combination 4*c*w*h+4*w*(1-z)*l+4*c*(1-z)*r

-- 560:8-10 Quotient rule along a curve for each projected coordinate.
theorem exercise_8_7_2_f_derivative (x z : ℝ → ℝ) (t a c : ℝ) (h : HasDerivAt x a t) (k : HasDerivAt z c t) (d : 1-z t≠0) :
    HasDerivAt (fun t => 2*x t/(1-z t)) (2*(a*(1-z t)+x t*c)/(1-z t)^2) t := by
  convert! (h.const_mul 2).div (k.const_sub 1) d using 1;ring

-- 560:8-10 The common positive factor for squared lengths and scalar products cancels in the angle formula.
theorem p560_l08 (u v : Point 3) (a b : Point 2) (k : ℝ) (p : 0<k)
    (h : ⟪a,b⟫=k*⟪u,v⟫) (l : ⟪a,a⟫=k*⟪u,u⟫) (r : ⟪b,b⟫=k*⟪v,v⟫) :
    InnerProductGeometry.angle a b = InnerProductGeometry.angle u v := by
  simp only [real_inner_self_eq_norm_sq] at l r
  have e : ‖a‖=√k*‖u‖ := by simpa [sqrt_mul p.le] using congrArg Real.sqrt l
  have d : ‖b‖=√k*‖v‖ := by simpa [sqrt_mul p.le] using congrArg Real.sqrt r
  unfold InnerProductGeometry.angle
  rw [h,e,d,mul_mul_mul_comm,← sq,Real.sq_sqrt p.le,mul_div_mul_left _ _ p.ne']

-- 560:12-14 The translated range of Dg is unchanged under an invertible change of parameter coordinates.
theorem exercise_8_7_3_a (A : E →L[ℝ] V) (B : E ≃L[ℝ] E) : (A.comp B.toContinuousLinearMap).range=A.range := by
  ext v;constructor
  · rintro ⟨x,rfl⟩; exact ⟨B x,rfl⟩
  · rintro ⟨x,rfl⟩;exact ⟨B.symm x,by simp⟩

def velocities (S : Set E) (x : E) := {v : E | ∃ γ : ℝ → E, γ 0=x ∧ HasDerivAt γ v 0 ∧ ∀ᶠ t in 𝓝 0, γ t∈S}

-- 560:15-22 Push curves in both directions and differentiate each inverse identity on its open domain.
theorem exercise_8_7_3_b {D S : Set E} {D' T : Set V} {f : E → V} {g : V → E} {x : E}
    (h : definition_8_6_1 1 D D' f g) (hx : x∈D) (s : S ⊆ D) (e : f '' S=T) :
    BijOn (fderiv ℝ f x) (velocities S x) (velocities T (f x)) := by
  obtain ⟨a,b,u,w,l,r,c,d⟩ := h
  have p := ((c x hx).contDiffAt (a.mem_nhds hx)).differentiableAt one_ne_zero
  have q := ((d _ (u hx)).contDiffAt (b.mem_nhds (u hx))).differentiableAt one_ne_zero
  have left : (fderiv ℝ g (f x)).comp (fderiv ℝ f x)=ContinuousLinearMap.id ℝ E :=
    (q.hasFDerivAt.comp x p.hasFDerivAt).unique ((hasFDerivAt_id x).congr_of_eventuallyEq
      (eventually_of_mem (a.mem_nhds hx) (fun _ z => l z)))
  have pf : HasFDerivAt f (fderiv ℝ f x) (g (f x)) := by rw [l hx];exact p.hasFDerivAt
  have right : (fderiv ℝ f x).comp (fderiv ℝ g (f x))=ContinuousLinearMap.id ℝ V :=
    (pf.comp _ q.hasFDerivAt).unique ((hasFDerivAt_id (f x)).congr_of_eventuallyEq
      (eventually_of_mem (b.mem_nhds (u hx)) (fun _ z => r z)))
  subst T
  refine ⟨?_,?_,?_⟩
  · rintro v ⟨γ,z,t,k⟩
    have m : HasFDerivAt f (fderiv ℝ f x) (γ 0) := by rw [z]; exact p.hasFDerivAt
    exact ⟨f ∘ γ,congrArg f z,m.comp_hasDerivAt 0 t,k.mono fun _ y => mem_image_of_mem f y⟩
  · intro v _ v' _ eq
    simpa [← ContinuousLinearMap.comp_apply,left] using congrArg (fderiv ℝ g (f x)) eq
  · rintro v ⟨γ,z,t,k⟩
    have m : HasFDerivAt g (fderiv ℝ g (f x)) (γ 0) := by rw [z];exact q.hasFDerivAt
    refine ⟨fderiv ℝ g (f x) v,⟨g ∘ γ,(congrArg g z).trans (l hx),m.comp_hasDerivAt 0 t,?_⟩,
      DFunLike.congr_fun right v⟩
    filter_upwards [k] with y hy
    obtain ⟨j,hj,wj⟩ := hy
    change g (γ y)∈S; rwa [← wj,l (s hj)]

-- 559:12-19 The graph of the constant zero map on [0,1] has only zero two-sided velocity at its endpoint.
-- A one-dimensional slice has a nonzero velocity there, which an ambient chart cannot create.
theorem exercise_8_7_1_boundary_obstruction :
    ContDiffOn ℝ 1 (fun _ : ℝ => (0:Point 2)) (Icc 0 1) ∧
    ¬ definition_8_7_1 1 1 {x : Point 3 | x 0 ∈ Icc (0:ℝ) 1 ∧ slice 1 x} := by
  refine ⟨contDiffOn_const,?_⟩
  let S := {x : Point 3 | x 0 ∈ Icc (0:ℝ) 1 ∧ slice 1 x}
  have z : (0:Point 3)∈S := by simp [S,slice]
  intro h
  obtain ⟨U,φ,g,u,d,e⟩ := h.2 0 z
  have a := ((figure_8_10 d).mp e 0 u).mp z
  let v := p447_l32 (0 : Fin 3)
  have b : v ∈ velocities {y ∈ cube 3 | slice 1 y} (φ 0) := by
    have c := chord_deriv (φ 0) v 0
    have t : Tendsto (chord (φ 0) v) (𝓝 0) (𝓝 (φ 0)) := by simpa [chord] using c.continuousAt.tendsto
    refine ⟨_,by simp [chord],c,?_⟩
    filter_upwards [t.eventually (d.2.1.mem_nhds (d.2.2.1 u))] with y hy
    refine ⟨hy,fun i hi => ?_⟩
    have k : i≠0 := by intro l;subst i;norm_num at hi
    simp [chord,v,p447_l32,a i hi,k]
  obtain ⟨w,⟨γ,j,l,r⟩,q⟩ := (exercise_8_7_3_b d u (S:=S ∩ U) inter_subset_right e).2.2 b
  have f : w=0 := by
    ext i
    have m : IsLocalMin (fun t => γ t i) 0 := by
      filter_upwards [r] with t ht
      change γ 0 i ≤ γ t i
      rw [j];change 0≤γ t i
      by_cases hi : i=0
      · subst i;exact ht.1.1.1
      · exact le_of_eq (ht.1.2 i (by omega)).symm
    exact m.hasDerivAt_eq_zero ((PiLp.hasFDerivAt_apply (𝕜:=ℝ) 2 (γ 0) i).comp_hasDerivAt 0 l)
  have vn : v≠0 := (EuclideanSpace.basisFun (Fin 3) ℝ).orthonormal.ne_zero _
  exact vn (q.symm.trans (by rw [f,map_zero]))

-- 560:23-26 If f maps S into T, a curve germ witnessing v tangent to S produces the germ witnessing Df(v) tangent to T.
theorem exercise_8_7_3_c (f : E → V) (S : Set E) (T : Set V) (x v : E) (h : DifferentiableAt ℝ f x) (k : MapsTo f S T)
    (γ : ℝ → E) (z : γ 0=x) (d : HasDerivAt γ v 0) (e : ∀ᶠ t in 𝓝 0, γ t∈S) :
    (f ∘ γ) 0=f x ∧ HasDerivAt (f ∘ γ) (fderiv ℝ f x v) 0 ∧ ∀ᶠ t in 𝓝 0, (f ∘ γ) t∈T := by
  subst x; exact ⟨rfl,h.hasFDerivAt.comp_hasDerivAt 0 d,e.mono (fun _ s => k s)⟩

-- 560:27-29 In orthogonal tangent and normal coordinates the projection of a regular chart is locally injective: after identifying parameters with the tangent plane its derivative is identity.
theorem exercise_8_7_3_d (g : E → E × V) (c : ContDiffAt ℝ 1 g 0) (d : ∀ v, fderiv ℝ g 0 v=(v,0)) :
    ∃ U ∈ 𝓝 (0:E), InjOn (Prod.fst ∘ g) U := by
  have u : (fderiv ℝ (Prod.fst ∘ g) 0).IsInvertible := by
    refine ⟨ContinuousLinearEquiv.refl ℝ E,?_⟩
    rw [((hasFDerivAt_fst).comp 0 (c.differentiableAt one_ne_zero).hasFDerivAt).fderiv];ext v;simp [d]
  obtain ⟨A,B,i,h,_,_,⟨o,_,_,_,l,_⟩,_⟩ := theorem_8_6_1 univ_mem c.fst one_ne_zero u
  exact ⟨A,o.mem_nhds h,l.injOn⟩

-- 560:30-42 In tangent graph coordinates every ray has a smooth lifted graph curve with prescribed initial velocity. Independent rays meet only over zero.
theorem exercise_8_7_3_e (g : E → V) (h : HasFDerivAt g (0 : E →L[ℝ] V) 0) (v w : E) (l : LinearIndependent ℝ ![v,w]) :
    HasDerivAt (fun t : ℝ => (t • v,g (t • v))) (v,0) 0 ∧
    ∀ t u : ℝ, (t • v,g (t • v))=(u • w,g (u • w)) → t=0 ∧ u=0 := by
  have d : HasDerivAt (fun t : ℝ => t • v) v 0 := by simpa using (hasDerivAt_id' (0:ℝ)).smul_const v
  refine ⟨d.prodMk (by simpa [Function.comp_def] using (show HasFDerivAt g 0 ((0:ℝ) • v) by simpa using h).comp_hasDerivAt 0 d),?_⟩
  intro t u e; have a : t • v+(-u) • w=0 := by simp [← sub_eq_add_neg,sub_eq_zero,show t • v=u • w from congrArg Prod.fst e]
  have r := Fintype.linearIndependent_iff.mp l ![t,-u] (by simpa [Fin.sum_univ_two] using a)
  exact ⟨r 0,by simpa using r 1⟩

-- 560:40-42 Opposite unit directions at opposite times represent the same noncentral point.
theorem exercise_8_7_3_e_obstruction (v : E) (h : ‖v‖=1) : ((1:ℝ),v)≠(-1,-v) ∧ (1:ℝ) • v=(-1:ℝ) • (-v) ∧ v≠0 := by
  refine ⟨by norm_num,by simp,?_⟩;intro e;simp [e] at h

abbrev ClosedGraphEndpoint := @exercise_8_7_1_boundary_obstruction
abbrev CrossingSupport := @exercise_8_7_1_a
abbrev ProjectGraph := @exercise_8_7_1_b
abbrev SmoothTransition := @exercise_8_7_1_c
abbrev SphereSeam := @exercise_8_7_2_a
abbrev PolarSeamRecursion := @exercise_8_7_2_b
abbrev MaximalSphereChart := @exercise_8_7_2_b_maximal
abbrev NoGlobalSphereChart := @exercise_8_7_2_c
abbrev TwoSphereCharts := @exercise_8_7_2_d
abbrev GreatCircleDistance := @p559_l45
abbrev SphericalDistanceObstruction := @exercise_8_7_2_e
abbrev PlanarDistanceIdentity := @exercise_8_7_2_e_plane
abbrev NoLocalSphereSimilarity := @p559_l44
abbrev StereoChart := @figure_8_13
abbrev IntersectionAngle := @p560_l05
abbrev StereoConformal := @exercise_8_7_2_f
abbrev ConformalVelocityAngles := @p560_l08
abbrev StereoVelocity := @exercise_8_7_2_f_derivative
abbrev IntrinsicTangent := @exercise_8_7_3_a
abbrev TangentIsomorphism := @exercise_8_7_3_b
abbrev TangentMap := @exercise_8_7_3_c
abbrev LocalTangentProjection := @exercise_8_7_3_d
abbrev TangentRays := @exercise_8_7_3_e
abbrev SignedDirectionCollision := @exercise_8_7_3_e_obstruction

end
end Zorich.MathematicalAnalysis1.Chapter08
