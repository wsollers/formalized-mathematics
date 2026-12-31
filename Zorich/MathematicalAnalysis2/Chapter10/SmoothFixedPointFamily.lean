import Zorich.MathematicalAnalysis2.Chapter10.ImplicitFunctionSmoothness

namespace Zorich.MathematicalAnalysis2.Chapter10
open Set Metric Filter Topology Chapter09

universe u
variable {K : Type*} [RCLike K] {T X : Type u}
  [NormedAddCommGroup T] [NormedSpace K T]
  [NormedAddCommGroup X] [NormedSpace K X] [CompleteSpace X]
  {Ω : Set T} {φ : T × X → X} {n : ℕ}

-- At a single parameter t use just the contraction factor q of Aₜ.
-- The geometric series (10.35) inverts I − Dₓφ(t,x).
theorem regularFixedPointEquation {t : T} {x : X}
    (contracts : definition_9_7_2 (fun y => φ (t,y)))
    (smooth : DifferentiableAt K φ (t,x)) :
    secondPartialOperator (fderiv K (fun z => z.2 - φ z) (t,x)) ∈
      invertibleOperators K X X := by
  obtain ⟨q, positive, small, estimate⟩ := contracts
  have lipschitz : LipschitzWith ⟨q,positive.le⟩ (fun y => φ (t,y)) :=
    LipschitzWith.of_dist_le_mul estimate
  let L := secondPartialOperator (fderiv K φ (t,x))
  have slice : HasFDerivAt (fun y => φ (t,y)) L x :=
    smooth.hasFDerivAt.comp x ((hasFDerivAt_const (𝕜 := K) t x).prodMk (hasFDerivAt_id x))
  have bound : ‖L‖ ≤ q := by
    rw [← slice.fderiv]
    exact norm_fderiv_le_of_lipschitz K lipschitz
  have equation := (ContinuousLinearMap.snd K T X).hasFDerivAt.sub smooth.hasFDerivAt
  rw [show fderiv K (fun z => z.2 - φ z) (t,x) =
    ContinuousLinearMap.snd K T X - fderiv K φ (t,x) from equation.fderiv]
  exact (formula_10_35 L bound small).2.1

-- Build the data of §10.7 on a rectangle around a regular zero.
-- The local implicit function there has the same order of smoothness.
theorem smoothGraphAtRegularZero (domain : IsOpen Ω)
    {F : T × X → X} {p : T × X} (member : p.1 ∈ Ω)
    (smooth : ContDiffOn K (↑(n + 1 : ℕ)) F (Ω ×ˢ univ))
    (zero : F p = 0)
    (regular : secondPartialOperator (fderiv K F p) ∈ invertibleOperators K X X) :
    ∃ r > 0, ∃ f : T → X, ContDiffOn K (↑(n + 1 : ℕ)) f (ball p.1 r) ∧
      ∀ s ∈ ball p.1 r, F (s,f s) = 0 := by
  obtain ⟨a, positive, inside⟩ := Metric.mem_nhds_iff.mp (domain.mem_nhds member)
  let W := implicitRectangle p a 1
  have rectangle : IsOpen W := isOpen_ball.prod isOpen_ball
  have center : W ∈ 𝓝 p := rectangle.mem_nhds
    ⟨mem_ball_self positive, mem_ball_self zero_lt_one⟩
  have localSmooth : ContDiffOn K (↑(n + 1 : ℕ)) F W :=
    smooth.mono (fun _ h => ⟨inside h.1, mem_univ _⟩)
  have order := (continuousOrder_iff_stages rectangle (n+1)).mpr
    (stagesOfSmooth rectangle (n+1) localSmooth)
  rw [Nat.cast_succ, contDiffOn_succ_iff_fderiv_of_isOpen rectangle] at localSmooth
  have data : ImplicitHypotheses p a 1 F (fderiv K F) := by
    refine ⟨positive, zero_lt_one, zero,
      (localSmooth.1 _ (mem_of_mem_nhds center)).differentiableAt center |>.continuousAt,
      ?_, localSmooth.2.2.continuousOn.continuousAt center, regular⟩
    intro z hz
    have derivative := ((localSmooth.1 z hz).differentiableAt (rectangle.mem_nhds hz)).hasFDerivAt
    exact ⟨rectangle.interior_eq.symm ▸ hz, fun h => F (z+h) - F z - fderiv K F z h,
      fun _ _ => (add_sub_cancel _ _).symm,
      (hasFDerivAt_iff_isLittleO_nhds_zero.mp derivative).mono nhdsWithin_le_nhds⟩
  obtain ⟨U, around, V, _, f, maps, subset, graph, through, continuous⟩ := theorem_10_7 data
  obtain ⟨r, radius, smaller, branch⟩ :=
    implicitContinuousOrder data around maps subset graph through continuous (n+1) order
  exact ⟨r, radius, f, smoothOfStages isOpen_ball (n+1)
    ((continuousOrder_iff_stages isOpen_ball (n+1)).mp branch),
    fun s hs => (graph s (smaller hs) _ (maps (smaller hs))).mpr rfl⟩

-- PDF 122:16–21. For every positive order, solve the equation
-- x − φ(t,x) = 0 locally. The uniqueness in §9.7 identifies these
-- branches with the one fixed point already defined at each parameter.
theorem exercise_10_7_4_b (domain : IsOpen Ω)
    (contracts : ∀ t ∈ Ω, definition_9_7_2 (fun x => φ (t,x)))
    (smooth : formula_10_58 (domain.prod isOpen_univ) φ ∈
      p102_l59 K (domain.prod isOpen_univ) (n+1)) :
    ∃ a : T → X, (∀ t ∈ Ω, ∀ x, φ (t,x) = x ↔ x = a t) ∧
      formula_10_58 domain a ∈ p102_l59 K domain (n+1) := by
  have points (t : T) (ht : t ∈ Ω) :
      ∃ x, φ (t,x) = x ∧ ∀ y, φ (t,y) = y → y = x := by
    obtain ⟨_, contraction⟩ := contracts t ht
    obtain ⟨x, fixed, unique, _⟩ := theorem_9_7_corrected contraction
    exact ⟨x, fixed, unique⟩
  choose! a fixed unique using points
  refine ⟨a, fun t ht x => ⟨unique t ht x, fun h => h.symm ▸ fixed t ht⟩, ?_⟩
  have rectangle := domain.prod (isOpen_univ (X := X))
  rw [memHigherDerivativeClass] at smooth ⊢
  have family := smoothOfStages rectangle (n+1)
    ((continuousOrder_iff_stages rectangle (n+1)).mp smooth)
  apply (continuousOrder_iff_stages domain (n+1)).mpr
  apply stagesOfSmooth domain
  apply contDiffOn_of_locally_contDiffOn
  intro t ht
  have near := rectangle.mem_nhds (show (t,a t) ∈ Ω ×ˢ univ from ⟨ht, mem_univ _⟩)
  have tangent : DifferentiableAt K φ (t,a t) := by
    rw [Nat.cast_succ] at family
    exact ((contDiffOn_succ_iff_fderiv_of_isOpen rectangle).mp family).1
      _ (mem_of_mem_nhds near) |>.differentiableAt near
  have regular := regularFixedPointEquation (contracts t ht) tangent
  let F := fun z : T × X => z.2 - φ z
  have equation : ContDiffOn K (↑(n+1 : ℕ)) F (Ω ×ˢ univ) :=
    contDiffOn_snd.sub family
  obtain ⟨r, radius, f, branch, zeros⟩ :=
    smoothGraphAtRegularZero domain (p := (t,a t)) ht equation
      (sub_eq_zero.mpr (fixed t ht).symm) regular
  refine ⟨ball t r, isOpen_ball, mem_ball_self radius, (branch.mono inter_subset_right).congr ?_⟩
  intro s hs
  exact (unique s hs.1 (f s) (sub_eq_zero.mp (zeros s hs.2)).symm).symm

abbrev SmoothDependenceOfContractiveFixedPoints := @exercise_10_7_4_b

-- With the uniform contraction hypothesis of §9.7, the continuity
-- case follows from its stability proposition on the parameter domain.
theorem exercise_10_7_4_b_zero_corrected (domain : IsOpen Ω)
    (uniform : p052_l49 (fun t : Ω => fun x => φ (t.val,x)))
    (continuous : formula_10_58 (domain.prod isOpen_univ) φ ∈
      p102_l59 K (domain.prod isOpen_univ) 0) :
    ∃ a : T → X, (∀ t ∈ Ω, ∀ x, φ (t,x) = x ↔ x = a t) ∧
      formula_10_58 domain a ∈ p102_l59 K domain 0 := by
  rw [memHigherDerivativeClass] at continuous
  have joint := ((continuousOrder_iff_stages (domain.prod isOpen_univ) 0).mp continuous).continuous
  obtain ⟨q, pos, small, estimate⟩ := uniform
  have points (t : T) (ht : t ∈ Ω) :
      ∃ x, φ (t,x) = x ∧ ∀ y, φ (t,y) = y → y = x := by
    have contraction : p051_l26 (fun x => φ (t,x)) q := ⟨pos, small, estimate ⟨t,ht⟩⟩
    obtain ⟨x, fixed, unique, _⟩ := theorem_9_7_corrected contraction
    exact ⟨x, fixed, unique⟩
  choose! a fixed unique using points
  refine ⟨a, fun t ht x => ⟨unique t ht x, fun h => h.symm ▸ fixed t ht⟩, ?_⟩
  rw [memHigherDerivativeClass]
  apply (continuousOrder_iff_stages domain 0).mpr
  rw [continuousStages, continuousOn_iff_continuous_restrict, continuous_iff_continuousAt]
  intro t
  apply proposition_9_7 (family := fun s : Ω => fun x => φ (s.val,x))
    ⟨q, pos, small, estimate⟩ _ (fun s => fixed s.val s.property)
  intro x
  have near : Ω ×ˢ (univ : Set X) ∈ 𝓝 (t.val,x) :=
    (domain.prod isOpen_univ).mem_nhds ⟨t.property, mem_univ _⟩
  exact (joint.continuousAt near).comp (f := fun s : Ω => (s.val,x))
    (continuousAt_subtype_val.prodMk_nhds continuousAt_const)

abbrev ContinuousFixedPointsOfUniformContractions := @exercise_10_7_4_b_zero_corrected

end Zorich.MathematicalAnalysis2.Chapter10
