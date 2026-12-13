import Bruckner.ElementaryRealAnalysis.Chapter12.ScalarImplicit
import Bruckner.ElementaryRealAnalysis.Chapter12.HigherChain
import Mathlib.Tactic.FieldSimp

/-! Exercises 12.6.5–6. The product printed in 12.6.5 uses two
derivatives of `z`; the cyclic product uses one derivative of each unknown.
The last exercise points forward to 13.11.3, not to a second proof of the
same local differentiability statement. -/

noncomputable section
namespace Bruckner.ElementaryRealAnalysis.Chapter12

open Chapter11 Filter Set ScalarImplicit HigherChainProof
open scoped Topology

namespace ScalarImplicit

structure Charts (F : Rn 3 → ℝ) (x y z : ℝ) (X Y Z : Rn 2 → ℝ) : Prop where
  root : F !₂[x,y,z] = 0
  x0 : X !₂[y,z] = x
  y0 : Y !₂[x,z] = y
  z0 : Z !₂[x,y] = z
  cx : ContinuousAt X !₂[y,z]
  cy : ContinuousAt Y !₂[x,z]
  cz : ContinuousAt Z !₂[x,y]
  fx : ∀ᶠ u in 𝓝 (!₂[y,z] : Rn 2), F !₂[X u, u 0, u 1] = 0
  fy : ∀ᶠ u in 𝓝 (!₂[x,z] : Rn 2), F !₂[u 0, Y u, u 1] = 0
  fz : ∀ᶠ u in 𝓝 (!₂[x,y] : Rn 2), F !₂[u 0, u 1, Z u] = 0

theorem chartPartial {F : Rn 3 → ℝ} {D : Set (Rn 3)} {p : Rn 3}
    (hD : IsOpen D) (hF : ContDiffOn ℝ 1 F D) (hp : p ∈ D) (hz : F p = 0)
    (i j : Fin 3) (l : Fin 2) (hn : Partial F j p ≠ 0)
    {T : Rn 2 → ℝ} {u : Rn 2} (hc : ContinuousAt T u) (H : Rn 2 → Rn 3)
    (hg : ∀ᶠ w in 𝓝 u, F (H w) = 0)
    (he : ∀ h : ℝ, p + (h • Axis i + (T (u + h • Axis l) - T u) • Axis j) =
      H (u + h • Axis l)) :
    HasPartialAt T l u (-Partial F i p / Partial F j p) := by
  have hd : ∀ᶠ q in 𝓝 p, DifferentiableAt ℝ F q := by
    filter_upwards [hD.mem_nhds hp] with q hq
    exact (hF.contDiffAt (hD.mem_nhds hq)).differentiableAt_one
  have hpc (s : Fin 3) :=
    (((continuousPartials_iff hD).mpr hF).2 s).continuousAt (hD.mem_nhds hp)
  have hu : Tendsto (fun h : ℝ => u + h • Axis l) (𝓝 0) (𝓝 u) := by
    simpa only [id_eq, Pi.add_apply, Pi.smul_apply, zero_smul, add_zero] using (tendsto_const_nhds (x := u)).add
      ((tendsto_id (x := 𝓝 (0 : ℝ))).smul (tendsto_const_nhds (x := Axis l)))
  have hk : Tendsto (fun h : ℝ => T (u + h • Axis l) - T u) (𝓝 0) (𝓝 0) := by
    simpa only [Function.comp_def, sub_self] using
      (hc.tendsto.comp hu).sub (tendsto_const_nhds (x := T u))
  apply p713_l12.mpr
  refine p779_l34_corrected hd (hpc i) (hpc j) hn hk ?_
  filter_upwards [hu.eventually hg] with h hh
  rw [he, hz, hh]

def planeEq (p : Rn 3) : ℝ := p 0 - 2 * p 1 + p 2
def planeX (u : Rn 2) : ℝ := 2 * u 0 - u 1
def planeY (u : Rn 2) : ℝ := (u 0 + u 1) / 2
def planeZ (u : Rn 2) : ℝ := 2 * u 1 - u 0

theorem planePartial (p : Rn 3) (i : Fin 3) :
    HasPartialAt planeEq i p (if i = 1 then -2 else 1) := by
  have h := partAdd (partSub (coordPart p 0 i)
    (partMul (partConst p i 2) (coordPart p 1 i))) (coordPart p 2 i)
  unfold planeEq
  fin_cases i <;> simpa [show (1 : Fin 3) ≠ 2 by decide,
    show (2 : Fin 3) ≠ 1 by decide, show (2 : Fin 3) ≠ 0 by decide,
    show (0 : Fin 3) ≠ 2 by decide] using h

theorem planeSmooth : ContDiffOn ℝ 1 planeEq univ := by
  refine (continuousPartials_iff isOpen_univ).mp
    ⟨fun p _ i => ⟨_, planePartial p i⟩, fun i => ?_⟩
  exact (continuousOn_const (c := if i = 1 then (-2 : ℝ) else 1)).congr
    fun p _ => p713_l18 (planePartial p i)

theorem planeCharts : Charts planeEq 0 0 0 planeX planeY planeZ := by
  have hc (i : Fin 2) : Continuous (fun u : Rn 2 => u i) :=
    PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) i
  constructor
  · change (0 : ℝ) - 2 * 0 + 0 = 0
    norm_num
  · change (2 : ℝ) * 0 - 0 = 0
    norm_num
  · change ((0 : ℝ) + 0) / 2 = 0
    norm_num
  · change (2 : ℝ) * 0 - 0 = 0
    norm_num
  · exact (((continuous_const (y := (2 : ℝ))).mul (hc 0)).sub (hc 1)).continuousAt
  · exact (((hc 0).add (hc 1)).div_const 2).continuousAt
  · exact (((continuous_const (y := (2 : ℝ))).mul (hc 1)).sub (hc 0)).continuousAt
  · apply Eventually.of_forall
    intro u
    change 2 * u 0 - u 1 - 2 * u 0 + u 1 = 0
    ring
  · apply Eventually.of_forall
    intro u
    change u 0 - 2 * ((u 0 + u 1) / 2) + u 1 = 0
    ring
  · apply Eventually.of_forall
    intro u
    change u 0 - 2 * u 1 + (2 * u 1 - u 0) = 0
    ring

end ScalarImplicit

theorem p778_l06_counterexample :
    ContDiffOn ℝ 1 planeEq univ ∧ planeEq !₂[0,0,0] = 0 ∧
    (∀ p, Partial planeEq 2 p = 1) ∧
    ∀ c : ℝ, 0 < c → planeEq !₂[0,0,-c] < 0 ∧ ¬ Partial planeEq 0 !₂[0,0,-c] < 0 := by
  refine ⟨planeSmooth, planeCharts.root, fun p => ?_, fun c hc => ?_⟩
  · rw [p713_l18 (planePartial p 2), if_neg (by decide : (2 : Fin 3) ≠ 1)]
  · rw [p713_l18 (planePartial _ 0), if_neg (by decide : (0 : Fin 3) ≠ 1)]
    change (0 : ℝ) - 2 * 0 + -c < 0 ∧ ¬(1 : ℝ) < 0
    constructor <;> linarith

abbrev LowerFaceCanHavePositiveFirstPartial := p778_l06_counterexample

theorem p779_l34_counterexample (w : ℝ → Rn 3)
    (_hw : Tendsto w (𝓝[≠] 0) (𝓝 !₂[0,0,0])) :
    ¬Tendsto (fun h => -Partial planeEq 0 (w h) / Partial planeEq 2 (w h)) (𝓝[≠] 0)
      (𝓝 (Partial planeEq 0 !₂[0,0,0] / Partial planeEq 2 !₂[0,0,0])) := by
  have hx (p : Rn 3) : Partial planeEq 0 p = 1 :=
    (p713_l18 (planePartial p 0)).trans (if_neg (by decide : (0 : Fin 3) ≠ 1))
  have hz := p778_l06_counterexample.2.2.1
  simp only [hx, hz, div_one]
  intro h
  have he : (-1 : ℝ) = 1 := tendsto_nhds_unique tendsto_const_nhds h
  norm_num at he

abbrev TheUnsignedLimitFailsEvenForAPlane := p779_l34_counterexample

variable {F : Rn 3 → ℝ} {D : Set (Rn 3)} {x y z : ℝ} {X Y Z : Rn 2 → ℝ}

/-- All four rates needed to compare the printed and the cyclic products.
Continuity of the specified charts suffices; the partials are conclusions. -/
theorem p781_l04 (hD : IsOpen D) (hF : ContDiffOn ℝ 1 F D) (hp : !₂[x,y,z] ∈ D)
    (hn : ∀ i, Partial F i !₂[x,y,z] ≠ 0) (h : Charts F x y z X Y Z) :
    HasPartialAt Z 0 !₂[x,y] (-Partial F 0 !₂[x,y,z] / Partial F 2 !₂[x,y,z]) ∧
    HasPartialAt Z 1 !₂[x,y] (-Partial F 1 !₂[x,y,z] / Partial F 2 !₂[x,y,z]) ∧
    HasPartialAt X 1 !₂[y,z] (-Partial F 2 !₂[x,y,z] / Partial F 0 !₂[x,y,z]) ∧
    HasPartialAt Y 0 !₂[x,z] (-Partial F 0 !₂[x,y,z] / Partial F 1 !₂[x,y,z]) := by
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  refine ⟨chartPartial hD hF hp h.root 0 2 0 (hn 2) h.cz (fun u => !₂[u 0,u 1,Z u]) h.fz ?_,
    chartPartial hD hF hp h.root 1 2 1 (hn 2) h.cz (fun u => !₂[u 0,u 1,Z u]) h.fz ?_,
    chartPartial hD hF hp h.root 2 0 1 (hn 0) h.cx (fun u => !₂[X u,u 0,u 1]) h.fx ?_,
    chartPartial hD hF hp h.root 0 1 0 (hn 1) h.cy (fun u => !₂[u 0,Y u,u 1]) h.fy ?_⟩
  all_goals
    intro t
    rw [← add_assoc]
    ext j
    fin_cases j <;> simp [p713_l08, h12, h12.symm, h02, h02.symm, h.x0, h.y0, h.z0] <;> ring

abbrev FourRatesOnThreeLocalCoordinateGraphs := @p781_l04

theorem exercise_12_6_5_counterexample :
    ContDiffOn ℝ 1 planeEq univ ∧ (∀ p i, Partial planeEq i p ≠ 0) ∧
    Charts planeEq 0 0 0 planeX planeY planeZ ∧
    (∀ x y z : ℝ, (planeEq !₂[x,y,z] = 0 ↔ x = planeX !₂[y,z]) ∧
      (planeEq !₂[x,y,z] = 0 ↔ y = planeY !₂[x,z]) ∧
      (planeEq !₂[x,y,z] = 0 ↔ z = planeZ !₂[x,y])) ∧
    Partial planeZ 0 !₂[0,0] * Partial planeZ 1 !₂[0,0] * Partial planeX 1 !₂[0,0] = 2 ∧
    Partial planeZ 0 !₂[0,0] * Partial planeZ 1 !₂[0,0] * Partial planeX 1 !₂[0,0] ≠ -1 := by
  have hn (p : Rn 3) (i : Fin 3) : Partial planeEq i p ≠ 0 := by
    rw [p713_l18 (planePartial p i)]
    split <;> norm_num
  refine ⟨planeSmooth, hn, planeCharts, ?_, ?_⟩
  · intro x y z
    change (x - 2 * y + z = 0 ↔ x = 2 * y - z) ∧ (x - 2 * y + z = 0 ↔ y = (x + z) / 2) ∧
      (x - 2 * y + z = 0 ↔ z = 2 * y - x)
    exact ⟨⟨fun h => by linarith, fun h => by linarith⟩,
      ⟨fun h => by linarith, fun h => by linarith⟩, ⟨fun h => by linarith, fun h => by linarith⟩⟩
  · obtain ⟨h₁, h₂, h₃, _⟩ := p781_l04 isOpen_univ planeSmooth (mem_univ _)
      (hn !₂[0,0,0]) planeCharts
    rw [p713_l18 h₁, p713_l18 h₂, p713_l18 h₃,
      p713_l18 (planePartial _ 0), p713_l18 (planePartial _ 1), p713_l18 (planePartial _ 2)]
    norm_num [show (2 : Fin 3) ≠ 1 by decide]

abbrev PrintedTripleProductCanEqualTwo := exercise_12_6_5_counterexample

/-- Replace the first factor by `∂y/∂x` to close the cycle. The literal
product equals −1 precisely under the additional equality below. -/
theorem exercise_12_6_5_corrected (hD : IsOpen D) (hF : ContDiffOn ℝ 1 F D)
    (hp : !₂[x,y,z] ∈ D) (hn : ∀ i, Partial F i !₂[x,y,z] ≠ 0)
    (h : Charts F x y z X Y Z) :
    Partial Y 0 !₂[x,z] * Partial Z 1 !₂[x,y] * Partial X 1 !₂[y,z] = -1 ∧
    (Partial Z 0 !₂[x,y] * Partial Z 1 !₂[x,y] * Partial X 1 !₂[y,z] = -1 ↔
      Partial F 1 !₂[x,y,z] = Partial F 2 !₂[x,y,z]) := by
  obtain ⟨hzx, hzy, hxz, hyx⟩ := p781_l04 hD hF hp hn h
  rw [p713_l18 hzx, p713_l18 hzy, p713_l18 hxz, p713_l18 hyx]
  have hx := hn 0
  have hy := hn 1
  have hz := hn 2
  constructor
  · field_simp
    <;> ring
  · have he (a b c : ℝ) (ha : a ≠ 0) (hc : c ≠ 0) :
        -a / c * (-b / c) * (-c / a) = -b / c := by
      field_simp
      <;> ring
    rw [he _ _ _ hx hz, div_eq_iff hz]
    constructor <;> intro hh <;> linarith

abbrev CyclicTripleProductAndExactConditionForPrintedProduct := @exercise_12_6_5_corrected

/-- Forward reference: Exercise 13.11.3, PDF 903–904, Note 355 on PDF 959.
The metric-space version works on a closed strip with a uniformly positive,
bounded vertical derivative. Its fixed point equation is exactly the graph
equation, with no condition on the extension of `f` off the interval. -/
theorem exercise_12_6_6 (G : ℝ × ℝ → ℝ) (f : ℝ → ℝ) (a b β : ℝ) (hβ : 0 < β) :
    EqOn (fun x => f x - (1 / β) * G (x, f x)) f (Icc a b) ↔
      ∀ x ∈ Icc a b, G (x, f x) = 0 := by
  constructor
  · intro h x hx
    have he : (1 / β) * G (x, f x) = 0 := by
      have he' : f x - (1 / β) * G (x, f x) = f x := h hx
      linarith
    exact (mul_eq_zero.mp he).resolve_left (one_div_ne_zero hβ.ne')
  · intro h x hx
    change f x - (1 / β) * G (x, f x) = f x
    rw [h x hx, mul_zero, sub_zero]

abbrev MetricImplicitFunctionFixedPointCrossReference := exercise_12_6_6

end Bruckner.ElementaryRealAnalysis.Chapter12
