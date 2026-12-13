import Bruckner.ElementaryRealAnalysis.Chapter12.SmoothPartials
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith

/-! §12.6.2. Keep the Euclidean coordinates, adjoining the unknown as the last
one. The box argument uses a signed equation so both signs of the last partial
are covered without changing the zero set. -/

noncomputable section
namespace Bruckner.ElementaryRealAnalysis.Chapter12

open Chapter11 Filter Set
open scoped Topology

variable {n : ℕ}

namespace ScalarImplicit

def point (x : Rn n) (z : ℝ) : Rn (n + 1) :=
  (p666_l17 (n + 1)).symm (Fin.snoc (α := fun _ => ℝ) (fun i => x i) z)

@[simp] theorem point_cast (x : Rn n) (z : ℝ) (i : Fin n) :
    point x z i.castSucc = x i :=
  Fin.snoc_castSucc (α := fun _ => ℝ) z (fun j => x j) i

@[simp] theorem point_last (x : Rn n) (z : ℝ) : point x z (Fin.last n) = z :=
  Fin.snoc_last (α := fun _ => ℝ) z (fun j => x j)

theorem continuous_point {X : Type*} [TopologicalSpace X] {u : X → Rn n} {v : X → ℝ}
    (hu : Continuous u) (hv : Continuous v) : Continuous (fun t => point (u t) (v t)) := by
  have h : Continuous (fun t => Fin.snoc (α := fun _ : Fin (n + 1) => ℝ)
      (fun i => u t i) (v t)) := by
    apply continuous_pi
    intro j
    cases j using Fin.lastCases with
    | last => simpa only [Fin.snoc_last] using hv
    | cast i =>
      simpa only [Fin.snoc_castSucc, Function.comp_def] using
        (PiLp.continuous_apply 2 (fun _ : Fin n => ℝ) i).comp hu
  exact (p666_l17 (n + 1)).symm.continuous.comp h

theorem vertical (x : Rn n) (z k : ℝ) :
    point x (z + k) = point x z + k • Axis (Fin.last n) := by
  ext j
  cases j using Fin.lastCases <;> simp [p713_l08, Fin.castSucc_ne_last]

theorem shift (x : Rn n) (z : ℝ) (i : Fin n) (h k : ℝ) :
    point (x + h • Axis i) (z + k) =
      point x z + (h • Axis i.castSucc + k • Axis (Fin.last n)) := by
  rw [vertical, ← add_assoc]
  congr 1
  ext j
  cases j using Fin.lastCases <;>
    simp [p713_l08, Ne.symm (Fin.castSucc_ne_last i)]

def base (a : Rn n) (r : ℝ) : Set (Rn n) :=
  (p666_l17 n) ⁻¹' Metric.ball (p666_l17 n a) r

theorem mem_base {a x : Rn n} {r : ℝ} (hr : 0 < r) :
    x ∈ base a r ↔ ∀ i, |x i - a i| < r := by
  change dist (fun i => x i) (fun i => a i) < r ↔ _
  simp only [dist_pi_lt_iff hr, Real.dist_eq]

theorem open_base (a : Rn n) (r : ℝ) : IsOpen (base a r) :=
  Metric.isOpen_ball.preimage (p666_l17 n).continuous

theorem center_mem_base (a : Rn n) {r : ℝ} (hr : 0 < r) : a ∈ base a r :=
  (mem_base hr).mpr fun _ => by simpa using hr

theorem small_base {a : Rn n} {U : Set (Rn n)} (hU : U ∈ 𝓝 a) :
    ∃ r > 0, base a r ⊆ U := by
  let e := p666_l17 n
  have h : e.symm ⁻¹' U ∈ 𝓝 (e a) :=
    e.symm.continuous.continuousAt.preimage_mem_nhds (by simpa using hU)
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp h
  refine ⟨r, hr, fun x hx => ?_⟩
  have hx' : e.symm (e x) ∈ U := hsub hx
  simpa using hx'

variable {F : Rn (n + 1) → ℝ} {D : Set (Rn (n + 1))} {a : Rn n} {b σ c : ℝ}

def slice (F : Rn (n + 1) → ℝ) (σ : ℝ) (x : Rn n) (z : ℝ) : ℝ :=
  σ * F (point x z)

theorem slice_zero (hσ : σ ≠ 0) (x : Rn n) (z : ℝ) :
    slice F σ x z = 0 ↔ F (point x z) = 0 := by simp [slice, hσ]

theorem vertical_deriv (hD : IsOpen D) (hF : ContDiffOn ℝ 1 F D)
    (h : point a b ∈ D) (σ : ℝ) :
    HasDerivAt (slice F σ a) (σ * Partial F (Fin.last n) (point a b)) b := by
  obtain ⟨d, hd⟩ := ((continuousPartials_iff hD).mpr hF).1 _ h (Fin.last n)
  rw [p713_l18 hd]
  have hv : HasDerivAt (fun z => F (point a z)) d b := by
    rw [hasDerivAt_iff_isLittleO_nhds_zero]
    simpa only [vertical] using hasLineDerivAt_iff_isLittleO_nhds_zero.mp hd
  exact hv.const_mul σ

theorem horizontal_continuous (hD : IsOpen D) (hF : ContDiffOn ℝ 1 F D)
    (h : point a b ∈ D) (σ : ℝ) : ContinuousAt (fun x => slice F σ x b) a := by
  have hc : Continuous (fun x : Rn n => point x b) :=
    continuous_point continuous_id continuous_const
  have ht : ContinuousAt (fun x => F (point x b)) a :=
    (hF.continuousOn.continuousAt (hD.mem_nhds h)).comp (f := fun x => point x b) (hc.continuousAt (x := a))
  exact (continuousAt_const (y := σ)).mul ht

def good (F : Rn (n + 1) → ℝ) (D : Set (Rn (n + 1))) (σ : ℝ)
    (x : Rn n) (z : ℝ) : Prop :=
  point x z ∈ D ∧ 0 < σ * Partial F (Fin.last n) (point x z)

structure Column (F : Rn (n + 1) → ℝ) (D : Set (Rn (n + 1))) (σ : ℝ)
    (x : Rn n) (b c : ℝ) : Prop where
  inside : ∀ z ∈ Icc (b - c) (b + c), good F D σ x z
  cont : ContinuousOn (slice F σ x) (Icc (b - c) (b + c))
  mono : StrictMonoOn (slice F σ x) (Icc (b - c) (b + c))

structure RootBracket (F : Rn (n + 1) → ℝ) (D : Set (Rn (n + 1))) (σ : ℝ)
    (x : Rn n) (b c : ℝ) : Prop extends Column F D σ x b c where
  lower : slice F σ x (b - c) < 0
  upper : 0 < slice F σ x (b + c)

theorem middle (b : ℝ) (hc : 0 < c) : b ∈ Ioo (b - c) (b + c) :=
  ⟨by linarith, by linarith⟩

end ScalarImplicit

open ScalarImplicit

variable {F : Rn (n + 1) → ℝ} {D : Set (Rn (n + 1))} {a : Rn n}
  {b σ c : ℝ} {U : Set (Rn n)} {V : Set ℝ}

abbrev p775_l27 (F : Rn (n + 1) → ℝ) (a : Rn n) (b : ℝ) (φ : Rn n → ℝ) : Prop :=
  φ a = b ∧ ∀ᶠ x in 𝓝 a, F (point x (φ x)) = 0

abbrev LocalScalarSolution := @p775_l27

/-- Work strictly inside the original open box: both horizontal faces must
be in the domain too. The prescribed upper bound on the height is used again
at each point of the graph. -/
theorem p777_l45 (hD : IsOpen D) (hF : ContDiffOn ℝ 1 F D)
    (ha : point a b ∈ D) (hs : 0 < σ * Partial F (Fin.last n) (point a b))
    (hU : U ∈ 𝓝 a) (hV : V ∈ 𝓝 b) {ε : ℝ} (hε : 0 < ε) :
    ∃ r > 0, ∃ c > 0, 2 * c < ε ∧ base a r ⊆ U ∧ Icc (b - c) (b + c) ⊆ V ∧
      ∀ x ∈ base a r, Column F D σ x b c := by
  have hp := ((continuousPartials_iff hD).mpr hF).2 (Fin.last n)
  have hsign : ContinuousAt (fun p => σ * Partial F (Fin.last n) p) (point a b) :=
    continuousAt_const.mul (hp.continuousAt (hD.mem_nhds ha))
  have he : ∀ᶠ p in 𝓝 (point a b), p ∈ D ∧ 0 < σ * Partial F (Fin.last n) p :=
    (eventually_mem_set.mpr (hD.mem_nhds ha)).and (hsign.tendsto.eventually (lt_mem_nhds hs))
  have hpnt : Continuous (fun p : Rn n × ℝ => point p.1 p.2) :=
    continuous_point continuous_fst continuous_snd
  have hg : {p : Rn n × ℝ | good F D σ p.1 p.2} ∈ 𝓝 (a, b) :=
    (hpnt.tendsto (a, b)).eventually he
  obtain ⟨S, hS, T, hT, hST⟩ := mem_nhds_prod_iff.mp hg
  obtain ⟨r, hr, hbase⟩ := small_base (inter_mem hS hU)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (inter_mem hT hV)
  let c := min (δ / 2) (ε / 4)
  have hc : 0 < c := lt_min (by linarith) (by linarith)
  have hcδ : c < δ := (min_le_left _ _).trans_lt (by linarith)
  have hsub : Icc (b - c) (b + c) ⊆ T ∩ V := by
    intro z hz
    apply hball
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hz.1, hz.2]
  refine ⟨r, hr, c, hc, ?_, fun _ h => (hbase h).2, fun _ h => (hsub h).2, ?_⟩
  · have : c ≤ ε / 4 := min_le_right _ _
    linarith
  intro x hx
  have hcol : ∀ z ∈ Icc (b - c) (b + c), good F D σ x z := fun z hz =>
    hST (show (x, z) ∈ S ×ˢ T from ⟨(hbase hx).1, (hsub hz).1⟩)
  have hcont : ContinuousOn (slice F σ x) (Icc (b - c) (b + c)) :=
    fun z hz => (vertical_deriv hD hF (hcol z hz).1 σ).continuousAt.continuousWithinAt
  refine ⟨hcol, hcont, strictMonoOn_of_deriv_pos (convex_Icc _ _) hcont ?_⟩
  intro z hz
  have hh := hcol z (interior_subset hz)
  rw [(vertical_deriv hD hF hh.1 σ).deriv]
  exact hh.2

abbrev SignedVerticalPartialAndMonotonicityInASmallBox := @p777_l45

theorem p778_l04 (hc : 0 < c) (h : Column F D σ a b c) (hz : F (point a b) = 0) :
    slice F σ a (b - c) < 0 ∧ 0 < slice F σ a (b + c) := by
  have hm := middle b hc
  have hab := hm.1.trans hm.2
  have hzero : slice F σ a b = 0 := by simp [slice, hz]
  exact ⟨(h.mono (left_mem_Icc.mpr hab.le) (Ioo_subset_Icc_self hm) hm.1).trans_eq hzero,
    hzero.symm.trans_lt (h.mono (Ioo_subset_Icc_self hm) (right_mem_Icc.mpr hab.le) hm.2)⟩

abbrev RootBetweenOppositeSignedFaces := @p778_l04

/-- The lower face condition is on the equation, not on its first partial. -/
theorem p778_l06_corrected (hD : IsOpen D) (hF : ContDiffOn ℝ 1 F D)
    (ha : point a b ∈ D) (hz : F (point a b) = 0)
    (hs : 0 < σ * Partial F (Fin.last n) (point a b))
    (hU : U ∈ 𝓝 a) (hV : V ∈ 𝓝 b) {ε : ℝ} (hε : 0 < ε) :
    ∃ r > 0, ∃ c > 0, 2 * c < ε ∧ base a r ⊆ U ∧ Icc (b - c) (b + c) ⊆ V ∧
      ∀ x ∈ base a r, RootBracket F D σ x b c := by
  obtain ⟨r, hr, c, hc, hεc, hsub, hv, hcol⟩ := p777_l45 hD hF ha hs hU hV hε
  have h := hcol a (center_mem_base a hr)
  obtain ⟨hl, hu⟩ := p778_l04 hc h hz
  have hab := ((middle b hc).1.trans (middle b hc).2).le
  have h₁ := horizontal_continuous hD hF (h.inside _ (left_mem_Icc.mpr hab)).1 σ
  have h₂ := horizontal_continuous hD hF (h.inside _ (right_mem_Icc.mpr hab)).1 σ
  have hh : {x | slice F σ x (b - c) < 0 ∧ 0 < slice F σ x (b + c)} ∈ 𝓝 a :=
    (h₁.tendsto.eventually (gt_mem_nhds hl)).and (h₂.tendsto.eventually (lt_mem_nhds hu))
  obtain ⟨s, hs', hsmall⟩ :=
    small_base (inter_mem ((open_base a r).mem_nhds (center_mem_base a hr)) hh)
  refine ⟨s, hs', c, hc, hεc, fun _ h => hsub (hsmall h).1, hv, ?_⟩
  intro x hx
  exact ⟨hcol x (hsmall hx).1, (hsmall hx).2.1, (hsmall hx).2.2⟩

abbrev ShrinkTheBaseToKeepTheTwoFaceSigns := @p778_l06_corrected

theorem p778_l15 (hc : 0 < c) (hσ : σ ≠ 0)
    (hb : ∀ x ∈ U, RootBracket F D σ x b c) :
    ∃ φ : Rn n → ℝ, ∀ x ∈ U, φ x ∈ Ioo (b - c) (b + c) ∧ F (point x (φ x)) = 0 ∧
      ∀ z ∈ Icc (b - c) (b + c), F (point x z) = 0 → z = φ x := by
  classical
  have hroot (x : Rn n) (hx : x ∈ U) :
      ∃ z ∈ Ioo (b - c) (b + c), F (point x z) = 0 := by
    have h := hb x hx
    obtain ⟨z, hz, he⟩ := intermediate_value_Ioo (show b - c ≤ b + c by linarith)
      h.cont (show (0 : ℝ) ∈ Ioo _ _ from ⟨h.lower, h.upper⟩)
    exact ⟨z, hz, (slice_zero hσ x z).mp he⟩
  let φ (x : Rn n) := if hx : x ∈ U then (hroot x hx).choose else b
  refine ⟨φ, fun x hx => ?_⟩
  have he : φ x ∈ Ioo (b - c) (b + c) ∧ F (point x (φ x)) = 0 := by
    simpa only [φ, dif_pos hx] using (hroot x hx).choose_spec
  refine ⟨he.1, he.2, fun z hz hzero => ?_⟩
  exact (hb x hx).mono.injOn hz (Ioo_subset_Icc_self he.1)
    (((slice_zero hσ x z).mpr hzero).trans ((slice_zero hσ x (φ x)).mpr he.2).symm)

abbrev UniqueInteriorRootInEveryClosedColumn := @p778_l15

end Bruckner.ElementaryRealAnalysis.Chapter12
