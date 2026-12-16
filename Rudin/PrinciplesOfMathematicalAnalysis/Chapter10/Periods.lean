import Rudin.PrinciplesOfMathematicalAnalysis.Chapter10.Road

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter10
open Filter Topology Set
noncomputable section

open Function MeasureTheory
local notation "R" n:max => Fin n → ℝ
local notation "Q" => example_10_4_simplex
local notation "S" => definition_10_26_simplex
local notation "F" => definition_10_11_integral
variable {n : ℕ} {E : Set (R n)}
variable {ω : (Fin 1 → Fin n) → (R n) → ℝ}
local notation "L" => helper_covector
local notation "P" => helper_segment_period

local notation "D" => helper_path_density
local notation "H" => helper_road
variable {x y z : R n} {u v : ℝ}

open Real
theorem helper_road_segment (c : ∀ I, ContinuousOn (ω I) E)
    (m : ∀ t ∈ Icc (0:ℝ) 1, AffineMap.lineMap x y t ∈ E) :
    H E ω x y (P ω x y) := by
  let f := smoothTransition
  have a (t) : f t ∈ Icc (0:ℝ) 1 := ⟨smoothTransition.nonneg _,smoothTransition.le_one _⟩
  have b : ContDiff ℝ 1 f := smoothTransition.contDiff
  let g := fun t => x + f t • (y-x)
  have e (t) : g t = AffineMap.lineMap x y (f t) := by
    rw [AffineMap.lineMap_apply_module]; unfold g; module
  refine ⟨1,g,zero_le_one,contDiff_const.add (b.smul contDiff_const),fun t => e t ▸ m _ (a t),
    fun t ht => by rw [e]; unfold f; rw [smoothTransition.zero_of_nonpos ht]; simp,
    fun t ht => by rw [e]; unfold f; rw [smoothTransition.eq_one_iff_one_le.mpr ht]; simp,?_⟩
  let q := fun t : ℝ => L ω (AffineMap.lineMap x y t) (y-x)
  have h : ContinuousOn q (f '' uIcc (0:ℝ) 1) := by
    refine ((helper_covector_cont c).comp (f := fun t : ℝ => AffineMap.lineMap x y t)
      (by rw [show (fun t : ℝ => AffineMap.lineMap x y t) = fun t => (1-t) • x + t • y from
        funext fun _ => AffineMap.lineMap_apply_module _ _ _]; fun_prop) ?_).clm_apply continuousOn_const
    rintro _ ⟨t,_,rfl⟩
    exact m _ (a _)
  trans ∫ t in (0:ℝ)..1, (q ∘ f) t * deriv f t
  · apply intervalIntegral.integral_congr
    intro t _
    have d : HasDerivAt g (deriv f t • (y-x)) t :=
      ((b.differentiable one_ne_zero t).hasDerivAt.smul_const _).const_add _
    unfold helper_path_density
    rw [d.deriv,e,map_smul,smul_eq_mul,mul_comm]
    rfl
  rw [intervalIntegral.integral_comp_mul_deriv' (fun t _ =>
    (b.differentiable one_ne_zero t).hasDerivAt) (b.continuous_deriv le_rfl).continuousOn h,
    helper_segment_integral,show f 0 = 0 from smoothTransition.zero_of_nonpos le_rfl,
    show f 1 = 1 from smoothTransition.eq_one_iff_one_le.mpr le_rfl]
noncomputable abbrev SmoothStoppedSegment := @helper_road_segment

theorem exercise_10_25 (o : IsOpen E) (c : ∀ I, ContinuousOn (ω I) E)
    (h : ∀ (a : ℝ) (γ : ℝ → R n), 0 ≤ a → MapsTo γ (Icc 0 a) E →
      (∀ t ∈ Icc 0 a, ContDiffAt ℝ 1 γ t) → γ 0 = γ a →
        F ω ((fun u : R 1 => u 0) ⁻¹' Icc 0 a) (fun u => γ (u 0)) = 0) :
    definition_10_34 E ω := by
  classical
  have unique {x y u v} (p : H E ω x y u) (q : H E ω x y v) : u = v := by
    obtain ⟨a,g,b,d,m,j,k,r⟩ := helper_road_join c p (helper_road_reverse q)
    have t := h a g b (fun _ _ => m _) (fun _ _ => d.contDiffAt)
      ((j _ le_rfl).trans (k _ le_rfl).symm)
    rw [definition_10_11_line _ b (fun t _ i => (contDiffAt_pi.mp d.contDiffAt i).differentiableAt
      one_ne_zero)] at t
    apply sub_eq_zero.mp
    rw [sub_eq_add_neg,← r]
    refine Eq.trans ?_ t
    apply intervalIntegral.integral_congr
    intro s _
    simp [helper_path_density,helper_covector,
      (hasDerivAt_pi.mp (d.differentiable one_ne_zero s).hasDerivAt _).deriv]
  let C := fun x => {y | ∃ u, H E ω y x u}
  let base := fun x => if h : (C x).Nonempty then h.some else 0
  have localRoad (x) (hx : x ∈ E) : ∀ᶠ y in 𝓝 x, H E ω x y (P ω x y) := by
    obtain ⟨r,hr,w⟩ := Metric.isOpen_iff.mp o x hx
    filter_upwards [Metric.ball_mem_nhds x hr] with y hy
    apply helper_road_segment c
    intro t ht
    rw [AffineMap.lineMap_apply_module]
    exact w (convex_ball x r (Metric.mem_ball_self hr) hy (sub_nonneg.mpr ht.2) ht.1
      (sub_add_cancel _ _))
  have ex (x) (hx : x ∈ E) : ∃ u, H E ω (base x) x u := by
    have a : (C x).Nonempty := ⟨x,_,(localRoad x hx).self_of_nhds⟩
    unfold base
    rw [dif_pos a]
    exact a.some_mem
  let f := fun x => if h : x ∈ E then (ex x h).choose else 0
  have s (x) (hx : x ∈ E) : H E ω (base x) x (f x) := by
    simp only [f,dif_pos hx]; exact (ex x hx).choose_spec
  refine (remarks_10_35_primitive o c).mpr ⟨f,helper_increments o c ?_⟩
  intro x hx
  filter_upwards [localRoad x hx,o.mem_nhds hx] with y p hy
  have same : C x = C y := by
    ext z
    constructor
    · rintro ⟨u,q⟩; exact ⟨_,helper_road_join c q p⟩
    rintro ⟨u,q⟩; exact ⟨_,helper_road_join c q (helper_road_reverse p)⟩
  have a : base x = base y := by unfold base; rw [same]
  have q := s x hx
  rw [a] at q
  linarith [unique (s y hy) (helper_road_join c q p)]
noncomputable abbrev VanishingPeriodsPotential := @exercise_10_25

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter10
