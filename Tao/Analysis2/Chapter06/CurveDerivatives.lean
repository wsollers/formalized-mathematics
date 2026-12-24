import Tao.Analysis2.Chapter06.MultivariableChainRule

/-! PDF 142–143. Relate real parameters to one-dimensional rows,
preserving relative domains and the accumulation requirement. -/

namespace Tao.Analysis2.Chapter06

noncomputable section

open Set Filter Topology Tao.Analysis1.Chapter09 Tao.Analysis1.Chapter10

variable {m n : ℕ} [NeZero m] [NeZero n] {U V : Set ℝ} {x : ℝ}

def oneRow (t : ℝ) : RowVector 1 := !₂[t]
def liftedDomain (U : Set ℝ) := {z : RowVector 1 | z 0 ∈ U}
def curveLift (γ : ℝ → RowVector n) (z : RowVector 1) := γ (z 0)
def curveLinear (w : RowVector n) (u : RowVector 1) := u 0 • w

theorem oneRowNorm (u : RowVector 1) : ‖u‖ = |u 0| := by
  simp [p133_l33,Real.sqrt_sq_eq_abs]

theorem oneRowContinuous : Continuous oneRow := by
  apply rowContinuous
  intro i
  fin_cases i
  simp [oneRow]
  exact continuous_id

theorem oneRowWithin (U : Set ℝ) (x : ℝ) :
    Tendsto oneRow (𝓝[U] x) (𝓝[liftedDomain U] (oneRow x)) :=
  oneRowContinuous.continuousWithinAt.tendsto_nhdsWithin (fun _ h => h)

theorem firstCoordinateWithin (U : Set ℝ) (x : ℝ) :
    Tendsto (fun z : RowVector 1 => z 0) (𝓝[liftedDomain U] (oneRow x)) (𝓝[U] x) :=
  (PiLp.continuous_apply 2 (fun _ : Fin 1 => ℝ) 0).continuousWithinAt.tendsto_nhdsWithin
    (fun _ h => h)

theorem liftedAccumulation (ha : Cluster U x) :
    oneRow x ∈ closure (liftedDomain U \ {oneRow x}) := by
  rw [Cluster,definition_9_1_18_limit,AdherenceBridge,mem_closure_iff_nhdsWithin_neBot] at ha
  apply mem_closure_of_tendsto (oneRowContinuous.continuousWithinAt
    (x := x) (s := U \ {x}) |>.tendsto)
  filter_upwards [self_mem_nhdsWithin] with y hy
  refine ⟨hy.1,fun he => hy.2 ?_⟩
  exact congrArg (fun z : RowVector 1 => z 0) he

theorem curveLinearLaws (w : RowVector n) : LinearTransformation (curveLinear w) := by
  constructor
  · intro u v
    rw [curveLinear,PiLp.add_apply,add_smul]
    rfl
  · intro u c
    rw [curveLinear,PiLp.smul_apply,smul_eq_mul,mul_smul]
    rfl

theorem curveError (γ : ℝ → RowVector n) (w : RowVector n) (x : ℝ) (z : RowVector 1) :
    relativeError (curveLift γ) (curveLinear w) (oneRow x) z =
      ‖z 0 - x‖⁻¹ * ‖γ (z 0) - γ x - (z 0-x) • w‖ := by
  rw [relativeError,sub_add_eq_sub_sub,oneRowNorm,Real.norm_eq_abs,div_eq_inv_mul]
  rfl

theorem liftedDerivative {γ : ℝ → RowVector n} {w : RowVector n} (hx : x ∈ U)
    (ha : Cluster U x) :
    HasTotalDerivative (liftedDomain U) (curveLift γ) (oneRow x) (curveLinear w) ↔
      HasDerivWithinAt γ w U x := by
  rw [hasDerivWithinAt_iff_tendsto]
  constructor
  · intro h
    have ht := (withinError h).comp (oneRowWithin U x)
    simp only [Function.comp_def,curveError] at ht
    exact ht
  · intro h
    refine ⟨hx,liftedAccumulation ha,curveLinearLaws w,?_⟩
    have ht := (h.comp (firstCoordinateWithin U x)).mono_left (nhdsWithin_mono _ (sdiff_subset (t := {oneRow x})))
    exact ht.congr' (.of_forall fun z => (curveError γ w x z).symm)

theorem scalarRowDerivative {g : ℝ → ℝ} {b : ℝ} :
    HasDerivWithinAt (oneRow ∘ g) (oneRow b) U x ↔ HasDerivWithinAt g b U x := by
  rw [hasDerivWithinAt_iff_tendsto,hasDerivWithinAt_iff_tendsto]
  simp only [oneRowNorm,PiLp.sub_apply,PiLp.smul_apply,Real.norm_eq_abs]
  rfl

theorem scalarLiftDerivative {g : ℝ → ℝ} {b : ℝ} (hx : x ∈ U) (ha : Cluster U x) :
    HasSlope U g x b ↔
      HasTotalDerivative (liftedDomain U) (curveLift (oneRow ∘ g)) (oneRow x) (curveLinear (oneRow b)) := by
  rw [liftedDerivative hx ha,scalarRowDerivative,definition_10_1_1_iff]
  exact ⟨fun h => h.2.2,fun h => ⟨hx,ha,h⟩⟩

theorem p142_l16 {f g : ℝ → ℝ} {L K : ℝ} (hm : MapsTo f U V)
    (hf : HasSlope U f x L) (hg : HasSlope V g (f x) K) : HasSlope U (g ∘ f) x (K*L) := by
  have hh := (scalarLiftDerivative hf.1 hf.2.1).mp hf
  have hk := (scalarLiftDerivative hg.1 hg.2.1).mp hg
  have he : curveLinear (oneRow (K*L)) = curveLinear (oneRow K) ∘ curveLinear (oneRow L) := by
    funext u
    ext i
    fin_cases i
    simp [curveLinear,oneRow]
    ring
  rw [scalarLiftDerivative hf.1 hf.2.1,he]
  exact relativeChain (f := curveLift (oneRow ∘ f)) (g := curveLift (oneRow ∘ g))
    (fun z h => hm h) hh hk

abbrev OneVariableChainFromTotal := @p142_l16

end

end Tao.Analysis2.Chapter06
