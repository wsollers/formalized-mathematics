import Zorich.MathematicalAnalysis1.Chapter06.IntervalFunctions
import Zorich.MathematicalAnalysis1.Chapter06.Averages
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Instances.CantorSet
import Mathlib.Topology.MetricSpace.HausdorffAlexandroff
import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.Topology.TietzeExtension

namespace Zorich.MathematicalAnalysis1.Chapter06
noncomputable section
open Set Real MeasureTheory intervalIntegral
abbrev Space := EuclideanSpace ℝ (Fin 3)
variable {a b c d : ℝ} {r s v w : ℝ → Space}

-- 397:35-37 definition SpatialPath | The interval is part of the data. Continuity into finite Euclidean space is coordinate continuity.
def definition_6_4_1 (I : Set ℝ) (r : ℝ → Space) := OrdConnected I ∧ ContinuousOn r I

-- 397:38-49 definition PathEnds | Initial and terminal points for a closed parameter interval.
def definition_6_4_2 (r : ℝ → Space) (a b : ℝ) := (r a,r b)

-- 397:50-51 definition ClosedPath | Coincidence of the two ends.
def definition_6_4_3 (r : ℝ → Space) (a b : ℝ) :=
  a ≤ b ∧ definition_6_4_1 (Icc a b) r ∧ r a = r b

-- 398:4-5 definition PathSupport | Support in this chapter means image, without multiplicities.
def definition_6_4_4 (r : ℝ → Space) (I : Set ℝ) := r '' I

-- 398:6-11 example SolidPath | Map the ternary Cantor set onto the cube, then extend its three coordinate maps with values still in [0,1].
theorem p398_l06 : ∃ r : ℝ → Space, definition_6_4_1 (Icc 0 1) r ∧
    definition_6_4_4 r (Icc 0 1) = {y | ∀ i, y i ∈ Icc (0:ℝ) 1} := by
  obtain ⟨u,h,s⟩ := exists_nat_bool_continuous_surjective_of_compact (Fin 3 → unitInterval)
  let F (i : Fin 3) : C(cantorSet, ℝ) :=
    ⟨fun x => (u (cantorSetHomeomorphNatToBool x) i : ℝ),
      continuous_subtype_val.comp ((continuous_apply i).comp
        (h.comp cantorSetHomeomorphNatToBool.continuous))⟩
  choose g G E using fun i => (F i).exists_restrict_eq_forall_mem_of_closed
    (t := Icc 0 1) (fun x => (u (cantorSetHomeomorphNatToBool x) i).property)
    (nonempty_Icc.mpr zero_le_one) isClosed_cantorSet
  let r : ℝ → Space := fun x => WithLp.toLp 2 (fun i => g i x)
  have C : Continuous r := (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => (g i).continuous)
  refine ⟨r,⟨ordConnected_Icc,C.continuousOn⟩,Set.Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨x,_,rfl⟩ i; exact G i x
  intro y hy
  obtain ⟨z,hz⟩ := s (fun i => ⟨y i,hy i⟩)
  obtain ⟨x,rfl⟩ := cantorSetHomeomorphNatToBool.surjective z
  refine ⟨x,cantorSet_subset_unitInterval x.property,?_⟩
  ext i
  exact (DFunLike.congr_fun (E i) x).trans (congrArg (fun w : Fin 3 → unitInterval => (w i : ℝ)) hz)
abbrev SolidPath := @p398_l06

-- 398:8-11 claim ThinSupport | A pointwise derivative suffices; no uniform speed or continuous derivative is needed.
open scoped Topology NNReal in
theorem p398_l08 {I : Set ℝ} (D : DifferentiableOn ℝ r I) :
    interior (definition_6_4_4 r I) = ∅ := by
  let U (p : ℕ × ℕ) := {x ∈ I | ∀ y ∈ I, dist y x < 1/(p.2+1 : ℝ) →
    dist (r y) (r x) ≤ (p.1 : ℝ) * dist y x}
  have cover : r '' I ⊆ ⋃ p, r '' U p := by
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨C,hC⟩ := (D x hx).isBigO_sub.bound
    obtain ⟨ε,e,B⟩ := Metric.mem_nhdsWithin_iff.mp hC
    obtain ⟨m,k⟩ := exists_nat_gt C
    obtain ⟨n,l⟩ := exists_nat_one_div_lt e
    refine mem_iUnion.mpr ⟨(m,n),x,⟨hx,?_⟩,rfl⟩
    intro y hy L
    have H : ‖r y-r x‖ ≤ C*‖y-x‖ := B ⟨Metric.mem_ball.mpr (L.trans l),hy⟩
    rw [dist_eq_norm,dist_eq_norm]
    exact H.trans (mul_le_mul_of_nonneg_right k.le (norm_nonneg _))
  have thin : dimH (r '' I) ≤ 1 := by
    refine (dimH_mono cover).trans ?_
    rw [dimH_iUnion]
    apply iSup_le
    intro p
    have B : dimH (U p) ≤ 1 := (dimH_mono (subset_univ _)).trans_eq Real.dimH_univ
    refine le_trans (dimH_image_le_of_locally_lipschitzOn ?_) B
    intro x hx
    let δ := 1/(p.2+1 : ℝ)
    have pos : 0 < δ := by unfold δ; positivity
    refine ⟨(p.1 : ℝ≥0),Metric.ball x (δ/2) ∩ U p,
      Filter.inter_mem (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds x (half_pos pos)))
        self_mem_nhdsWithin,lipschitzOnWith_iff_dist_le_mul.mpr ?_⟩
    intro y hy z hz
    have L : dist y z < δ := by
      have A : dist y x < δ/2 := hy.1
      have B' : dist z x < δ/2 := hz.1
      linarith [dist_triangle_right y z x]
    simpa using hz.2.2 y hy.2.1 L
  by_contra ne
  rw [Real.dimH_of_nonempty_interior (Set.nonempty_iff_ne_empty.mpr ne :
    (interior (r '' I)).Nonempty)] at thin
  norm_num [Space,finrank_euclideanSpace_fin] at thin
abbrev ThinSupport := @p398_l08

-- 398:12-13 definition SimplePath | A parametrized curve is an injective path on its parameter interval.
def definition_6_4_5 (I : Set ℝ) (r : ℝ → Space) := definition_6_4_1 I r ∧ InjOn r I

-- 398:14-15 definition JordanPath | Omit only the terminal point in testing injectivity.
def definition_6_4_6 (r : ℝ → Space) (a b : ℝ) :=
  definition_6_4_3 r a b ∧ definition_6_4_5 (Ico a b) r

-- 398:16-19 claim OnlyReturn | Any repeated visit at distinct ordered times in a simple closed path is the endpoint identification.
theorem p398_l16 (h : definition_6_4_6 r a b) {x y : ℝ} (hx : x ∈ Icc a b)
    (hy : y ∈ Icc a b) (l : x < y) (e : r x = r y) : x = a ∧ y = b := by
  have m : x ∈ Ico a b := ⟨hx.1,l.trans_le hy.2⟩
  have u : y = b := hy.2.eq_or_lt.resolve_right fun t =>
    l.ne (h.2.2 m ⟨hy.1,t⟩ e)
  exact ⟨h.2.2 m ⟨le_rfl,hx.1.trans_lt m.2⟩ (e.trans (u.symm ▸ h.1.2.2.symm)),u⟩

-- 398:20-22 definition PathSmoothness | Componentwise class C^k on the specified interval, endpoints included.
def definition_6_4_7 (k : ℕ) (r : ℝ → Space) (I : Set ℝ) :=
  definition_6_4_1 I r ∧ ∀ j, ContDiffOn ℝ k (fun t => r t j) I

-- 398:23-26 definition PiecewiseSmooth | Separate closed pieces allow different one-sided velocities at a corner.
def definition_6_4_8 (r : ℝ → Space) (a b : ℝ) :=
  ∃ p : Division a b, ∀ i < p.n, definition_6_4_7 1 r (cell p i)

def Velocity (r v : ℝ → Space) (I : Set ℝ) :=
  ContinuousOn v I ∧ ∀ t ∈ I, HasDerivWithinAt r (v t) I t

-- 398:31-42 claim SpeedSqueeze | Oriented extension of the additive length law and local slowest/fastest speed estimates determine length.
theorem p398_l31 (hab : a < b) (h : Velocity r v (Icc a b)) {L : ℝ → ℝ → ℝ}
    (e : definition_6_2_1 L a b) (k : Between L (fun t => ‖v t‖) a b) :
    L a b = ∫ t in a..b, ‖v t‖ := proposition_6_4_1 (corollary_6_1_1 hab h.1.norm) e k

-- 398:43-399:4 definition ArcLength | (6.51) The velocity is that of the specified path, not a choice of coordinates.
def p398_l43 (v : ℝ → Space) (a b : ℝ) := ∫ t in a..b, ‖v t‖

-- 398:43-54 claim SpatialCoordinates | Expand the Euclidean norm, not the product supremum norm.
theorem p398_l43_coordinates : p398_l43 v a b =
    ∫ t in a..b, √((v t 0)^2+(v t 1)^2+(v t 2)^2) := by
  apply integral_congr; intro t _
  simp [EuclideanSpace.norm_eq,Fin.sum_univ_succ,add_assoc]

def planeLength (x y : ℝ → ℝ) (a b : ℝ) := ∫ t in a..b, √((x t)^2+(y t)^2)

-- 399:5-11 claim PlanarReduction | (6.52) Vanishing vertical velocity.
theorem p399_l05 (h : ∀ t ∈ uIcc a b, v t 2 = 0) :
    p398_l43 v a b = planeLength (fun t => v t 0) (fun t => v t 1) a b := by
  rw [p398_l43_coordinates]; apply integral_congr; intro t ht; simp [h t ht]

-- 399:12-24 example CircleLength | One turn, with both coordinate derivatives.
theorem example_6_4_3 (R : ℝ) (h : 0 ≤ R) :
    let u := fun t => -2*π*R*sin (2*π*t)
    let w := fun t => 2*π*R*cos (2*π*t)
    (∀ t, HasDerivAt (fun x => R*cos (2*π*x)) (u t) t ∧
      HasDerivAt (fun x => R*sin (2*π*x)) (w t) t) ∧ planeLength u w 0 1 = 2*π*R := by
  intro u w
  constructor
  · intro t
    have D := (hasDerivAt_id' t).const_mul (2*π)
    constructor
    · convert! D.cos.const_mul R using 1; unfold u; ring
    · convert! D.sin.const_mul R using 1; unfold w; ring
  have S (t) : (u t)^2+(w t)^2 = (2*π*R)^2 := by
    unfold u w
    linear_combination (2*π*R)^2 * sin_sq_add_cos_sq (2*π*t)
  simp [planeLength,S,sqrt_sq (show 0 ≤ 2*π*R by positivity)]

-- 399:38-47 claim GraphSimple | The first coordinate recovers the parameter identically.
theorem p399_l38 (f : ℝ → ℝ) (h : ContinuousOn f (Icc a b)) :
    ContinuousOn (fun t => (t,f t)) (Icc a b) ∧ Function.Injective (fun t => (t,f t)) :=
  ⟨continuousOn_id.prodMk h, fun _ _ e => congrArg Prod.fst e⟩

-- 399:48-58 claim GraphLength | (6.54) Use x as the parameter.
theorem p399_l48 (g : ℝ → ℝ) :
    planeLength (fun _ => 1) g a b = ∫ t in a..b, √(1+(g t)^2) := by simp [planeLength]

-- 401:39-40 claim CartesianInvariance | Constant translations disappear on differentiation; a linear isometry preserves speed.
theorem p401_l39 (U : Space ≃ₗᵢ[ℝ] Space) (p : Space) (h : Velocity r v (Icc a b)) :
    Velocity (fun t => U (r t)+p) (fun t => U (v t)) (Icc a b) ∧
      p398_l43 (fun t => U (v t)) a b = p398_l43 v a b := by
  refine ⟨⟨U.continuous.comp_continuousOn h.1,?_⟩,by simp [p398_l43]⟩
  intro t ht
  exact (U.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt
    t (h.2 t ht)).add_const p

-- 401:41-43 definition Parametrization | Specify the curve as the exact image.
def p401_l41 (S : Set Space) (I : Set ℝ) (r : ℝ → Space) :=
  definition_6_4_5 I r ∧ definition_6_4_4 r I = S

-- 401:44-52 claim ParameterCorrespondence | Recover one and only one matching parameter in either direction.
theorem p401_l44 {S I J} (u : p401_l41 S I r) (k : p401_l41 S J s) :
    ∀ t ∈ I, ∃! x, x ∈ J ∧ s x = r t := by
  intro t ht
  have e : r t ∈ definition_6_4_4 s J := by rw [k.2,← u.2]; exact mem_image_of_mem _ ht
  obtain ⟨x,hx,h⟩ := e
  exact ⟨x,⟨hx,h⟩,fun y hy => k.1.2 hy.1 hx (hy.2.trans h.symm)⟩

-- 402:10-14 definition AdmissibleParameter | An endpoint-preserving smooth change, with a specified strictly positive derivative.
def definition_6_4_9 (r s : ℝ → Space) (a b c d : ℝ) :=
  ∃ T u : ℝ → ℝ, MapsTo T (Icc c d) (Icc a b) ∧ T c = a ∧ T d = b ∧
    ContinuousOn u (Icc c d) ∧ (∀ t ∈ Icc c d, 0 < u t ∧ HasDerivWithinAt T (u t) (Icc c d) t) ∧
    EqOn s (r ∘ T) (Icc c d)

-- 402:16-91 proposition LengthInvariant | Chain rule, positivity of the multiplier, then substitution.
theorem proposition_6_4_2 (h : c < d) (u : Velocity r v (Icc a b)) (k : Velocity s w (Icc c d))
    (p : definition_6_4_9 r s a b c d) : p398_l43 v a b = p398_l43 w c d := by
  obtain ⟨T,g,M,L,R,C,D,E⟩ := p
  have Z : uIcc c d = Icc c d := uIcc_of_le h.le
  have U : Chapter05.definition_5_7_1 (uIcc c d) T g := by rw [Z]; exact fun t ht => (D t ht).2
  rw [p398_l43,(proposition_6_3_3 U (Z.symm ▸ C) (Z.symm ▸ M) L R u.1.norm).2]
  apply integral_congr
  rw [Z]; intro t ht
  have F := ((u.2 _ (M ht)).scomp t (D t ht).2 M).congr E (E ht)
  dsimp only
  rw [((k.2 t ht).derivWithin (uniqueDiffOn_Icc h t ht)).symm.trans (F.derivWithin (uniqueDiffOn_Icc h t ht)),norm_smul,Real.norm_eq_abs,
    abs_of_pos (D t ht).1,mul_comm]

-- 402:92-93 definition BrokenLength | The summands use their own one-sided endpoint velocities.
def p402_l92 (p : Division a b) (v : ℕ → ℝ → Space) :=
  ∑ i ∈ Finset.range p.n, p398_l43 (v i) (p.x i) (p.x (i+1))

-- 402:93-95 claim BrokenInvariance | Apply the smooth result to corresponding parameter pieces.
theorem p402_l93 (p : Division a b) (q : Division c d) (e : p.n = q.n) (v w : ℕ → ℝ → Space)
    (h : ∀ i < p.n, Velocity r (v i) (cell p i) ∧ Velocity s (w i) (cell q i) ∧
      definition_6_4_9 r s (p.x i) (p.x (i+1)) (q.x i) (q.x (i+1))) :
    p402_l92 p v = p402_l92 q w := by
  unfold p402_l92; rw [← e]; apply Finset.sum_congr rfl
  intro i hi
  obtain ⟨u,k,t⟩ := h i (Finset.mem_range.mp hi)
  exact proposition_6_4_2 (q.inc i (e ▸ Finset.mem_range.mp hi)) u k t
abbrev SpatialPath := @definition_6_4_1
abbrev PathEnds := @definition_6_4_2
abbrev ClosedPath := @definition_6_4_3
abbrev PathSupport := @definition_6_4_4
abbrev SimplePath := @definition_6_4_5
abbrev JordanPath := @definition_6_4_6
abbrev OnlyReturn := @p398_l16
abbrev PathSmoothness := @definition_6_4_7
abbrev PiecewiseSmooth := @definition_6_4_8
abbrev SpeedSqueeze := @p398_l31
abbrev ArcLength := @p398_l43
abbrev SpatialCoordinates := @p398_l43_coordinates
abbrev PlanarReduction := @p399_l05
abbrev CircleLength := @example_6_4_3
abbrev GraphSimple := @p399_l38
abbrev GraphLength := @p399_l48
abbrev CartesianInvariance := @p401_l39
abbrev Parametrization := @p401_l41
abbrev ParameterCorrespondence := @p401_l44
abbrev AdmissibleParameter := @definition_6_4_9
abbrev LengthInvariant := @proposition_6_4_2
abbrev BrokenLength := @p402_l92
abbrev BrokenInvariance := @p402_l93
end
end Zorich.MathematicalAnalysis1.Chapter06
