import Kinsey.TopologyOfSurfaces.Chapter02.Functions
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.DiscreteSubset
import Mathlib.Tactic.LinearCombination

namespace Kinsey.TopologyOfSurfaces.Chapter11
open Chapter02 Set Filter
open scoped Topology
noncomputable section

abbrev definition_11_1 {n : ℕ} (A : Set (Point n)) := C(A, Point n)
abbrev VectorFieldOn := @definition_11_1

variable {X E : Type*} [TopologicalSpace X] [Zero E]

def definition_11_2 (v : X → E) (x : X) := v x = 0
abbrev Critical := @definition_11_2

def definition_11_2_isolated (v : X → E) (x : X) :=
  Critical v x ∧ ∀ᶠ y in 𝓝 x, Critical v y → y = x
abbrev IsolatedCritical := @definition_11_2_isolated

def p228_l02 (v : X → E) := IsDiscrete {x | Critical v x}
abbrev IsolatedZeros := @p228_l02

lemma isolated_iff (v : X → E) :
    IsolatedZeros v ↔ ∀ x, Critical v x → IsolatedCritical v x := by
  rw [IsolatedZeros, p228_l02, isDiscrete_iff_nhdsWithin]
  constructor
  · intro h x hx
    refine ⟨hx, eventually_nhdsWithin_iff.mp ?_⟩
    change ∀ᶠ y in 𝓝[{z | Critical v z}] x, y = x
    rw [h x hx]
    simp
  · intro h x hx
    apply le_antisymm
    · exact le_pure_iff.mpr (eventually_nhdsWithin_iff.mpr (h x hx).2)
    · exact pure_le_nhdsWithin hx

/-- The tip and base for every arrow, including those of length zero. -/
def drawing (v : XY → XY) (p : XY) := (p, p + v p)

def Plot (v : XY → XY) (Z : Set XY) :=
  Continuous v ∧ IsolatedZeros v ∧ ∀ p, (drawing v p).2 = (drawing v p).1 ↔ p ∈ Z

private lemma plot {v : XY → XY} {Z : Set XY} (hc : Continuous v) (hz : Z.Finite)
    (h : ∀ p, v p = 0 ↔ p ∈ Z) : Plot v Z := by
  have e : {p | Critical v p} = Z := Set.ext h
  refine ⟨hc, show IsDiscrete {p | Critical v p} by rw [e]; exact hz.isDiscrete, ?_⟩
  intro p
  simpa [drawing] using h p

def radial (p : XY) := p
def terrain (p : XY) : XY := (1 - p.1^2, 2*p.1*p.2)
def v1 (p : XY) : XY := (1,p.2)
def v2 (p : XY) : XY := (p.1,-p.2)
def v3 (p : XY) : XY := (p.2,p.1)
def v4 (p : XY) : XY := (p.2,-p.1)
def v5 (p : XY) : XY := (4*p.1,p.2)
def v6 (p : XY) : XY := (p.1^2 - 1,p.2)
def v7 (p : XY) : XY := (p.2^2-p.1^2,2*p.1*p.2)
def v8 (p : XY) : XY := (p.1,p.1^2-p.2^2)

theorem figure_11_1 : Plot radial {0} :=
  plot continuous_id (finite_singleton _) fun _ => Iff.rfl
abbrev RadialArrows := figure_11_1

private lemma roots (x : ℝ) : x^2 = 1 ↔ x = 1 ∨ x = -1 := by
  simpa using (sq_eq_sq_iff_eq_or_eq_neg (a := x) (b := (1 : ℝ)))

theorem figure_11_2 : Plot terrain {(1,0),(-1,0)} := by
  apply plot (by unfold terrain; fun_prop) (by simp)
  rintro ⟨x,y⟩
  change (1-x^2, 2*x*y) = ((0,0) : XY) ↔ _
  simp only [Prod.mk.injEq, sub_eq_zero, eq_comm (a := (1:ℝ)) (b := x^2), roots,
    mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro ⟨rfl|rfl,h⟩ <;> simp_all
  · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> simp
abbrev TwoTerrainZeros := figure_11_2

theorem exercise_11_1_1 : Plot v1 ∅ := by
  apply plot (by unfold v1; fun_prop) finite_empty
  intro p; simp [v1, Prod.ext_iff]
abbrev RightwardFan := exercise_11_1_1

theorem exercise_11_1_2 : Plot v2 {0} := by
  apply plot (by unfold v2; fun_prop) (finite_singleton _)
  intro p; simp [v2, Prod.ext_iff]
abbrev AxialSaddleArrows := exercise_11_1_2

theorem exercise_11_1_3 : Plot v3 {0} := by
  apply plot (by unfold v3; fun_prop) (finite_singleton _)
  intro p; simp [v3, Prod.ext_iff, and_comm]
abbrev DiagonalSaddleArrows := exercise_11_1_3

theorem exercise_11_1_4 : Plot v4 {0} := by
  apply plot (by unfold v4; fun_prop) (finite_singleton _)
  intro p; simp [v4, Prod.ext_iff, and_comm]
abbrev ClockwiseArrows := exercise_11_1_4

theorem exercise_11_1_5 : Plot v5 {0} := by
  apply plot (by unfold v5; fun_prop) (finite_singleton _)
  intro p; simp [v5, Prod.ext_iff]
abbrev StretchedSourceArrows := exercise_11_1_5

theorem exercise_11_1_6 : Plot v6 {(1,0),(-1,0)} := by
  apply plot (by unfold v6; fun_prop) (by simp)
  rintro ⟨x,y⟩
  simp [v6, Prod.ext_iff, sub_eq_zero, roots, or_and_right]
abbrev TwoAxialZeros := exercise_11_1_6

theorem exercise_11_1_7 : Plot v7 {0} := by
  apply plot (by unfold v7; fun_prop) (finite_singleton _)
  rintro ⟨x,y⟩
  simp only [v7, mem_singleton_iff, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero]
  constructor
  · rintro ⟨h,k⟩
    rcases mul_eq_zero.mp k with h'|h'
    · have hx : x = 0 := by linarith
      exact ⟨hx, by nlinarith [congrArg (fun a => a^2) hx]⟩
    · exact ⟨by nlinarith [congrArg (fun a => a^2) h'], h'⟩
  · rintro ⟨rfl,rfl⟩; simp
abbrev CubicLevelArrows := exercise_11_1_7

theorem exercise_11_1_8 : Plot v8 {0} := by
  apply plot (by unfold v8; fun_prop) (finite_singleton _)
  rintro ⟨x,y⟩
  simp [v8, Prod.ext_iff, and_congr_right_iff]
  rintro rfl
  simp
abbrev QuadraticVerticalArrows := exercise_11_1_8

theorem p228_l13 {n : ℕ} (v : (Fin n → ℝ) → Fin n → ℝ)
    (γ : ℝ → Fin n → ℝ) (t : ℝ) :
    HasDerivAt γ (v (γ t)) t ↔ ∀ i, HasDerivAt (fun s => γ s i) (v (γ t) i) t :=
  hasDerivAt_pi
abbrev VelocityInCoordinates := @p228_l13

def p229_l02 {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (v : F → F) (J : Set ℝ) : Set (ℝ → F) :=
  {γ | ∀ t ∈ J, HasDerivAt γ (v (γ t)) t}
abbrev Portrait := @p229_l02

def branch (y : ℝ) := 3 * (|y| ^ ((3 : ℝ)⁻¹)) ^ 2

private lemma continuous_branch : Continuous branch := by
  unfold branch
  fun_prop (disch := norm_num)

lemma branch_cube (t : ℝ) : branch (t^3) = 3*t^2 := by
  unfold branch
  rw [abs_pow, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
    Real.pow_rpow_inv_natCast (abs_nonneg _) (by decide : (3 : ℕ) ≠ 0), sq_abs]

private lemma cube_velocity (t : ℝ) : HasDerivAt (fun x : ℝ => x^3) (branch (t^3)) t := by
  rw [branch_cube]
  simpa using! hasDerivAt_pow 3 t

theorem p228_l26_counterexample :
    ∃ v : XY → XY, Continuous v ∧ (∀ p, v p ≠ 0) ∧
      ∃ γ ∈ Portrait v univ, ∃ δ ∈ Portrait v univ,
        γ 0 = δ 0 ∧ ∀ t : ℝ, t ≠ 0 → γ t ≠ δ t := by
  refine ⟨fun p => (1,branch p.2), continuous_const.prodMk (continuous_branch.comp continuous_snd),
    fun p => by simp [Prod.ext_iff], fun t => (t,0), ?_, fun t => (t,t^3), ?_,
    by simp, fun t ht => by simp [Ne.symm (pow_ne_zero 3 ht)]⟩
  · intro t _
    simpa [branch, Real.zero_rpow] using (hasDerivAt_id' t).prodMk (hasDerivAt_const t (0:ℝ))
  · intro t _
    exact (hasDerivAt_id' t).prodMk (cube_velocity t)
abbrev BranchingAtRegularPoint := p228_l26_counterexample

theorem p228_l27 : Continuous branch ∧ (∀ x, branch x = 0 ↔ x = 0) ∧
    (fun _ => (0:ℝ)) ∈ Portrait branch univ ∧ (fun t => t^3) ∈ Portrait branch univ := by
  refine ⟨continuous_branch, fun x => ?_, fun t _ => ?_, fun t _ => cube_velocity t⟩
  · simp [branch, Real.rpow_eq_zero_iff_of_nonneg (abs_nonneg _)]
  · simpa [branch] using hasDerivAt_const t (0:ℝ)
abbrev BranchingAtIsolatedZero := p228_l27

theorem p228_l26_local {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {v : F → F} {p : F} (h : ContDiffAt ℝ 1 v p) :
    ∃ γ : ℝ → F, γ 0 = p ∧ ∃ ε > (0 : ℝ), γ ∈ Portrait v (Ioo (0-ε) (0+ε)) :=
  h.exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ 0
abbrev LocalIntegralCurve := @p228_l26_local

end
end Kinsey.TopologyOfSurfaces.Chapter11
