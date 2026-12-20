import Trench.IntroductionToRealAnalysis.Chapter07.Sectors
import Trench.IntroductionToRealAnalysis.Chapter06.RootBranches

noncomputable section
namespace Trench.IntroductionToRealAnalysis.Chapter07
open Lebl.BasicAnalysis2.Chapter10 Set Real WithLp Matrix Filter
open Lebl.BasicAnalysis2.Chapter08 (complexSquare)
open scoped Matrix Topology

abbrev p521_l77 := plain complexSquare

lemma squaredRadius (x : Plane) : radiusSq (p521_l77 x) = radiusSq x ^ 2 := by
  change ((x 0)^2-(x 1)^2)^2 + (2*x 0*x 1)^2 = ((x 0)^2+(x 1)^2)^2
  ring

theorem p521_l86 {a b : ℝ} (p : 0 < a) (h : a < b) :
    ¬ InjOn p521_l77 (interior (annulus a b)) := by
  obtain ⟨t,l,u⟩ := exists_between h
  have z := p.trans l
  have k : {x : Plane | radiusSq x ∈ Ioo (a^2) (b^2)} ⊆ interior (annulus a b) :=
    interior_maximal (fun _ hx => ⟨hx.1.le,hx.2.le⟩)
      (isOpen_Ioo.preimage (show Continuous radiusSq by unfold radiusSq; fun_prop))
  have w : t^2 ∈ Ioo (a^2) (b^2) :=
    ⟨by nlinarith,by nlinarith⟩
  intro i
  have e := @i ![t,0] (k (by simpa [radiusSq] using w))
    ![-t,0] (k (by simpa [radiusSq] using w)) (by
      ext j; fin_cases j <;> simp [p521_l77,plain,complexSquare,Lebl.BasicAnalysis2.Chapter08.plane])
  have : t = -t := congrFun e 0
  linarith

theorem p522_l06 (a b : ℝ) :
    InjOn p521_l77 (quarter a b) ∧
    p521_l77 '' quarter a b = halfSpacePart (annulus (a^2) (b^2)) 1 := by
  have n (x : Plane) : 0 ≤ radiusSq x := add_nonneg (sq_nonneg _) (sq_nonneg _)
  constructor
  · intro x hx y hy e
    have r := (sq_eq_sq₀ (n x) (n y)).mp (by rw [← squaredRadius,e,squaredRadius])
    have q : (x 0)^2-(x 1)^2 = (y 0)^2-(y 1)^2 := congrFun e 0
    unfold radiusSq at r
    ext i; fin_cases i
    · exact (sq_eq_sq₀ hx.2.1 hy.2.1).mp (by linarith)
    exact (sq_eq_sq₀ hx.2.2 hy.2.2).mp (by linarith)
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    refine ⟨⟨?_,?_⟩,show 0 ≤ 2*x 0*x 1 from
      mul_nonneg (mul_nonneg (by norm_num) hx.2.1) hx.2.2⟩
    · rw [squaredRadius]
      exact (sq_le_sq₀ (sq_nonneg a) (n x)).mpr hx.1.1
    rw [squaredRadius]
    exact (sq_le_sq₀ (n x) (sq_nonneg b)).mpr hx.1.2
  rintro ⟨⟨l,h⟩,q⟩
  let r := √(radiusSq y)
  have p : 0 ≤ r := sqrt_nonneg _
  have t : r^2 = radiusSq y := sq_sqrt (n y)
  have d : |y 0| ≤ r := le_of_sq_le_sq (by rw [sq_abs,t]; exact le_add_of_nonneg_right (sq_nonneg (y 1))) p
  obtain ⟨d₁,d₂⟩ := abs_le.mp d
  let u := √((r+y 0)/2)
  let v := √((r-y 0)/2)
  have U : u^2 = (r+y 0)/2 := sq_sqrt (by linarith)
  have V : v^2 = (r-y 0)/2 := sq_sqrt (by linarith)
  have R : radiusSq ![u,v] = r := by change u^2+v^2 = r; linarith
  refine ⟨![u,v],⟨⟨?_,?_⟩,sqrt_nonneg _,sqrt_nonneg _⟩,?_⟩
  · rw [R]; exact (sq_le_sq₀ (sq_nonneg a) p).mp (l.trans_eq t.symm)
  · rw [R]; exact (sq_le_sq₀ p (sq_nonneg b)).mp (t.trans_le h)
  ext i; fin_cases i
  · change u^2-v^2 = y 0; linarith
  change 2*u*v = y 1
  apply (sq_eq_sq₀ (by unfold u v; positivity) q).mp
  rw [mul_pow,mul_pow,U,V]
  unfold radiusSq at t
  linarith

theorem p522_l34 (x : Plane) : Jac p521_l77 x = 4*radiusSq x := by
  have d := Chapter06.squareSmooth.differentiable one_ne_zero (toLp 2 x)
  have h := d.hasFDerivAt
  rw [← Chapter06.p392_l03 d] at h
  rw [plainJac (x := x) h,Chapter06.J,Chapter06.p394_l40,Chapter06.squareD,det_fin_two]
  change 2*x 0*(2*x 0) - -2*x 1*(2*x 1) = 4*((x 0)^2+(x 1)^2)
  ring

theorem p522_l36 {G : Chapter05.E 2 → Chapter05.E 2} {x : Chapter05.E 2}
    (d : DifferentiableAt ℝ G (complexSquare x))
    (l : ∀ᶠ y in 𝓝 x, G (complexSquare y) = y) :
    Chapter06.J G (complexSquare x) = 1 / (4*‖x‖^2) := by
  have e := Chapter06.exercise_6_3_18_corrected
    (Chapter06.squareSmooth.differentiable one_ne_zero x) d l
  rw [Chapter06.example_6_3_6_corrected.2.2.1 x] at e
  have n : 4*‖x‖^2 ≠ 0 := by
    intro z
    rw [z,zero_mul] at e
    exact zero_ne_one e
  exact (eq_div_iff n).mpr ((mul_comm _ _).trans e)

private lemma regularAsChart {F : Chapter05.E 2 → Chapter05.E 2}
    {U : Set (Chapter05.E 2)} {s : Set Plane} (r : Chapter06.Regular F U)
    (k : ∀ x ∈ s, toLp 2 x ∈ U) : chart (plain F) s := by
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)
  refine ⟨e.symm ⁻¹' U,r.1.preimage e.symm.continuous,fun x hx => k x hx,?_,?_,?_⟩
  · exact e.toContinuousLinearMap.contDiff.comp_contDiffOn
      (r.2.2.1.comp_continuousLinearMap e.symm.toContinuousLinearMap)
  · intro x hx y hy h
    exact e.symm.injective (r.2.1 hx hy (e.injective h))
  intro x hx
  change toLp 2 x ∈ U at hx
  have d := (r.2.2.1.contDiffAt (r.1.mem_nhds hx)).differentiableAt one_ne_zero
  have t := d.hasFDerivAt
  rw [← Chapter06.p392_l03 d] at t
  rw [plainJac (x := x) t]
  exact r.2.2.2 _ hx

theorem p522_l27 {a b : ℝ} (p : 0 < a) :
    let S := halfSpacePart (annulus (a^2) (b^2)) 1
    chart p521_l77 (quarter a b) ∧ ∃ G, chart G S ∧ LeftInvOn G p521_l77 (quarter a b) ∧
      G '' S = quarter a b ∧ ∀ x ∈ quarter a b, Jac G (p521_l77 x) = 1/(4*radiusSq x) := by
  intro S
  let v : Chapter05.E 2 := toLp 2 ![1,1]
  let U := Chapter06.half v
  have k (x) (hx : x ∈ quarter a b) : toLp 2 x ∈ U := by
    change 0 < 1*x 0 + 1*x 1
    have z := (sq_pos_of_pos p).trans_le hx.1.1
    unfold radiusSq at z
    by_contra! m
    have i : x 0 = 0 := by linarith [hx.2.1,hx.2.2]
    have j : x 1 = 0 := by linarith [hx.2.1,hx.2.2]
    simp [i,j] at z
  have r := Chapter06.example_6_3_6_corrected.2.2.2.1 U (Chapter06.half_open v)
    ((Chapter06.example_6_3_4 U).2.2 v) (by simp [U,Chapter06.half])
  let g := Function.invFunOn complexSquare U
  have l : LeftInvOn g complexSquare U := r.2.1.leftInvOn_invFunOn
  have q := (Chapter06.theorem_6_3_3 r l).1
  have w : LeftInvOn (plain g) p521_l77 (quarter a b) :=
    fun x hx => congrArg ofLp (l (k x hx))
  refine ⟨regularAsChart r k,plain g,regularAsChart q ?_,w,?_,?_⟩
  · change ∀ y ∈ halfSpacePart (annulus (a^2) (b^2)) 1, toLp 2 y ∈ complexSquare '' U
    rw [← (p522_l06 a b).2]
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨_,k x hx,rfl⟩
  · unfold S
    rw [← (p522_l06 a b).2]
    exact subset_antisymm (by rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩; rwa [w hx])
      (fun x hx => ⟨_,mem_image_of_mem _ hx,w hx⟩)
  intro x hx
  have m : complexSquare (toLp 2 x) ∈ complexSquare '' U := mem_image_of_mem _ (k x hx)
  have d := (q.2.2.1.contDiffAt (q.1.mem_nhds m)).differentiableAt one_ne_zero
  have t := d.hasFDerivAt
  rw [← Chapter06.p392_l03 d] at t
  have j := p522_l36 d ((r.1.eventually_mem (k x hx)).mono fun _ h => l h)
  rw [Lebl.BasicAnalysis2.Chapter08.normSquarePlane] at j
  exact (plainJac (x := p521_l77 x) t).trans j

theorem p522_l29 {a b : ℝ} (p : 0 < a) (h : a ≤ b) :
    let S := halfSpacePart (annulus (a^2) (b^2)) 1
    IsCompact S ∧ Jordan S ∧ ∃ G, LeftInvOn G p521_l77 (quarter a b) ∧
      (∀ x ∈ quarter a b, Jac G (p521_l77 x) = 1/(4*radiusSq x)) ∧
      OnRegion S (fun y => quarticDensity (G y)*|Jac G y|) ∧
      RegionInt (quarter a b) quarticDensity =
        RegionInt S (fun y => quarticDensity (G y)*|Jac G y|) := by
  intro S
  obtain ⟨c,j⟩ := quarterData p.le h
  obtain ⟨r,G,q,l,e,d⟩ := p522_l27 (b := b) p
  have m := theorem_7_3_5 c j r
  rw [(p522_l06 a b).2] at m
  obtain ⟨_,w,v⟩ := theorem_7_3_8 m.1 m.2 q
    (f := quarticDensity) (by unfold quarticDensity radiusSq; fun_prop)
  rw [e] at v
  exact ⟨m.1,m.2,G,l,d,w,v⟩

theorem p523_l21 {a b : ℝ} (p : 0 < a) (h : a ≤ b) :
    OnRegion (quarter a b) quarticDensity ∧
    RegionInt (quarter a b) quarticDensity = π*(exp (b^4)-exp (a^4))/8 ∧
    RegionInt (annulus a b) quarticDensity = 4*RegionInt (quarter a b) quarticDensity := by
  obtain ⟨r,e⟩ := example_7_3_7_corrected p h
  have j := (compactRing p.le h).2
  have x := halve 0 ![true,false] rfl j r
    (by simp [annulus,radiusSq,reflectAxis,flipSign])
    (by simp [quarticIdentity,radiusSq,reflectAxis,flipSign])
  have y := halve 1 ![false,true] rfl x.1 x.2.1
    (by simp [halfSpacePart,annulus,radiusSq,reflectAxis,flipSign])
    (by simp [quarticIdentity,radiusSq,reflectAxis,flipSign])
  have k : quarter a b = halfSpacePart (halfSpacePart (annulus a b) 0) 1 := by
    ext t; simp [quarter,halfSpacePart,and_assoc]
  rw [k]
  refine ⟨y.2.1,?_,?_⟩ <;> rw [y.2.2,x.2.2,e] <;> ring

theorem p522_l40 {a b : ℝ} (p : 0 < a) (h : a ≤ b) :
    let S := halfSpacePart (annulus (a^2) (b^2)) 1
    let f := fun y => exp (radiusSq y)
    OnRegion S f ∧ RegionInt (quarter a b) quarticDensity = RegionInt S f / 4 := by
  intro S f
  obtain ⟨c,j,G,l,d,_,e⟩ := p522_l29 p h
  have r : OnRegion S f := compactRegion c j (by unfold f radiusSq; fun_prop)
  have v : S.indicator (fun y => quarticDensity (G y)*|Jac G y|) =
      S.indicator (fun y => (1/4)*f y) := by
    ext y
    by_cases m : y ∈ S
    · rw [indicator_of_mem m,indicator_of_mem m]
      unfold S at m
      rw [← (p522_l06 a b).2] at m
      obtain ⟨x,hx,rfl⟩ := m
      have t := (sq_pos_of_pos p).trans_le hx.1.1
      unfold f
      rw [l hx,d x hx,abs_of_pos (by positivity),quarticIdentity,squaredRadius]
      field_simp <;> ring
    simp [m]
  refine ⟨r,e.trans ?_⟩
  change RegionInt S _ = _
  have a₀ := (theorem_7_1_24 r (1/4)).2
  unfold RegionInt p125_l03 at a₀ ⊢
  rw [v,a₀]; ring

theorem p522_l56 (a b : ℝ) :
    p515_l23 '' planeBox (a^2) (b^2) 0 π = halfSpacePart (annulus (a^2) (b^2)) 1 := by
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    have u : a^2 ≤ y 0 := hy.1 0
    have z := (sq_nonneg a).trans u
    refine ⟨?_,mul_nonneg z (sin_nonneg_of_nonneg_of_le_pi (hy.1 1) (hy.2 1))⟩
    change radiusSq (p515_l23 y) ∈ Icc ((a^2)^2) ((b^2)^2)
    rw [polarSq]
    exact ⟨(sq_le_sq₀ (sq_nonneg a) z).mpr u,(sq_le_sq₀ z (sq_nonneg b)).mpr (hy.2 0)⟩
  rintro ⟨⟨l,u⟩,q⟩
  let r := √(radiusSq x)
  have z : 0 ≤ r := sqrt_nonneg _
  have w : r^2 = radiusSq x := sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))
  obtain ⟨t,ht,d,e⟩ := angleFor (x := x 0) (y := x 1) z w.symm
  have A : ∃ s ∈ Icc 0 π, r*cos s = x 0 ∧ r*sin s = x 1 := by
    rcases le_or_gt t π with k|k
    · exact ⟨t,⟨ht.1,k⟩,d,e⟩
    have j : 2*π-t ∈ Icc 0 π := ⟨sub_nonneg.mpr ht.2,by linarith⟩
    refine ⟨_,j,by rw [cos_two_pi_sub,d],?_⟩
    have m := mul_nonneg z (sin_nonneg_of_nonneg_of_le_pi j.1 j.2)
    rw [sin_two_pi_sub,mul_neg,e] at m ⊢
    linarith [show 0 ≤ x 1 from q]
  obtain ⟨s,hs,i,j⟩ := A
  refine ⟨![r,s],⟨fun k => ?_,fun k => ?_⟩,?_⟩
  · fin_cases k
    · exact (sq_le_sq₀ (sq_nonneg a) z).mp (l.trans_eq w.symm)
    exact hs.1
  · fin_cases k
    · exact (sq_le_sq₀ z (sq_nonneg b)).mp (w.trans_le u)
    exact hs.2
  ext k; fin_cases k; exact i; exact j

theorem p523_l03 {a b : ℝ} (p : 0 < a) (h : a ≤ b) :
    let B := planeBox (a^2) (b^2) 0 π
    let F := fun y : Plane => exp ((y 0)^2)*y 0
    OnRegion B F ∧ RegionInt (quarter a b) quarticDensity = RegionInt B F / 4 := by
  intro B F
  have k : B ⊆ planeBox (a^2) (b^2) 0 (2*π) := by
    refine Icc_subset_Icc le_rfl ?_
    intro i; fin_cases i
    · exact le_rfl
    exact show π ≤ 2*π by linarith [pi_pos]
  have i := (annulusData (sq_nonneg a) ((sq_le_sq₀ p.le (p.le.trans h)).mpr h)).2.1.mono
    (interior_mono k)
  have j := (p522_l29 p h).2.1
  rw [← p522_l56] at j
  have m := fromBoundary (s := B) isCompact_Icc.isBounded (boxNull _ _)
  obtain ⟨_,w,e⟩ := p515_l31 isCompact_Icc m i (fun x hx => (sq_nonneg a).trans (hx.1 0)) j
    (f := fun y => exp (radiusSq y)) (by unfold radiusSq; fun_prop)
  simp_rw [polarSq] at w e
  rw [show p515_l23 '' B = _ from p522_l56 a b] at e
  exact ⟨w,(p522_l40 p h).2.trans (congrArg (fun u : ℝ => u/4) e)⟩

abbrev SquaringCoordinates := @p521_l77 -- 521:76-85
abbrev OppositePointsInsideRing := @p521_l86 -- 521:86-88
abbrev QuarterRingOntoUpperHalfRing := @p522_l06 -- 522:5-12
abbrev RegularBranchOnTheUpperHalfRing := @p522_l27 -- 522:27
abbrev PullBackAlongTheRootBranch := @p522_l29 -- 522:27-32
abbrev SquaringJacobian := @p522_l34 -- 522:33-34
abbrev LocalSquareRootJacobian := @p522_l36 -- 522:35-38
abbrev ExponentialOnUpperHalfRing := @p522_l40 -- 522:39-45
abbrev PolarBoxForTheUpperHalfRing := @p522_l56 -- 522:46-58
abbrev QuarterRingViaTwoSubstitutions := @p523_l03 -- 523:3-21
abbrev QuarterOfTheQuarticIntegral := @p523_l21 -- 523:18-26
end Trench.IntroductionToRealAnalysis.Chapter07
