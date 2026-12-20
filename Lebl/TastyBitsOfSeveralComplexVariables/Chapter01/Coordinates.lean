import Lebl.TastyBitsOfSeveralComplexVariables.Chapter00.Estimates
import Lebl.TastyBitsOfSeveralComplexVariables.Chapter00.Principles
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.InnerProductSpace.PiL2

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter01
open Complex Filter Metric Set Function
open scoped Topology ComplexConjugate

abbrev p013_l04 (n : ℕ) := Fin n → ℂ
abbrev Space := p013_l04
variable {n : ℕ} {a z : Space n} {r : Fin n → ℝ} {U : Set (Space n)} {f : Space n → ℂ}

theorem p013_l09 (z : Space n) :
    (fun i => ((z i).re : ℂ) + I * (z i).im) = z ∧
    (fun i => ((z i).re : ℂ) - I * (z i).im) = fun i => conj (z i) :=
  ⟨funext fun i => (Chapter00.p006_l17 _).symm, funext fun i => (Chapter00.p006_l23 _).symm⟩
abbrev ComplexCoordinates := @p013_l09

abbrev Radius (n : ℕ) := {r : Fin n → ℝ // ∀ i, 0 < r i}

def definition_1_1_1 (a : Space n) (r : Radius n) : Set (Space n) :=
  {z | ∀ i, z i ∈ ball (a i) (r.val i)}
abbrev Polydisc := @definition_1_1_1

theorem p013_l21 (a : Space n) {s : ℝ} (hs : 0 < s) :
    definition_1_1_1 a ⟨fun _ => s, fun _ => hs⟩ = ball a s := by
  ext z
  exact (dist_pi_lt_iff hs).symm
abbrev ScalarPolydisc := @p013_l21

abbrev p013_l30 (n : ℕ) := ball (0 : Space n) 1
abbrev UnitPolydisc := p013_l30

theorem p013_l32 : z ∈ UnitPolydisc n ↔ ∀ i, ‖z i‖ < 1 := by
  rw [UnitPolydisc, p013_l30, mem_ball, dist_pi_lt_iff one_pos]
  simp
abbrev UnitPolydiscCoordinates := @p013_l32

def p013_l41 (z w : Space n) : ℂ := ∑ i, z i * conj (w i)
abbrev Hermitian := @p013_l41

def p013_l45 (z : Space n) : ℝ := Real.sqrt (∑ i, ‖z i‖ ^ 2)
abbrev EuclideanLength := @p013_l45

theorem p014_l08 (z : Space n) :
    p013_l41 z z = (↑(p013_l45 z ^ 2) : ℂ) ∧
    p013_l45 z = Real.sqrt (∑ i, ((z i).re ^ 2 + (z i).im ^ 2)) := by
  unfold p013_l41 p013_l45
  constructor
  · rw [Real.sq_sqrt (by positivity), Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun i _ => (Chapter00.p006_l28 _).1
  · simp_rw [fun w : ℂ => show ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 by
      rw [(Chapter00.p006_l28 w).2, Real.sq_sqrt (by positivity)]]
abbrev RealAndComplexLengths := @p014_l08

def p014_l09 (a : Space n) (s : ℝ) : Set (Space n) := {z | p013_l45 (z - a) < s}
abbrev EuclideanBall := @p014_l09

abbrev p014_l16 (n : ℕ) := p014_l09 (0 : Space n) 1
abbrev UnitBall := p014_l16

def p014_l26 (U : Set (Space n)) : Prop :=
  ∀ z ∈ U, ∀ w : Space n, (∀ i, ‖w i‖ = ‖z i‖) → w ∈ U
abbrev ReinhardtInvariant := @p014_l26

theorem p014_l24 (s : ℝ) :
    p014_l26 (p014_l09 (0 : Space n) s) ∧ p014_l26 (UnitPolydisc n) := by
  constructor
  · intro x hx y hy
    simpa [p014_l09, p013_l45, hy] using hx
  · intro x hx y hy
    exact p013_l32.mpr fun i => (hy i).trans_lt (p013_l32.mp hx i)
abbrev CenteredReinhardtExamples := @p014_l24

def p014_l43 (U : Set (Space n)) (f : Space n → ℂ) : Prop :=
  ∀ x ∈ U, ∃ M : ℝ, ∀ᶠ y in 𝓝 x, ‖f y‖ ≤ M
abbrev LocallyBounded := @p014_l43

def slice (f : Space n → ℂ) (x : Space n) (i : Fin n) (w : ℂ) := f (update x i w)

def definition_1_1_2 (U : Set (Space n)) (f : Space n → ℂ) : Prop :=
  p014_l43 U f ∧ ∀ x ∈ U, ∀ i, DifferentiableAt ℂ (slice f x i) (x i)
abbrev Holomorphic := @definition_1_1_2

lemma local_of_continuous (ho : IsOpen U) (h : ContinuousOn f U) : p014_l43 U f := by
  intro x hx
  exact ⟨‖f x‖ + 1, ((h.continuousAt (ho.mem_nhds hx)).norm
    |>.eventually (gt_mem_nhds (lt_add_one _))).mono fun _ hy => le_of_lt hy⟩

theorem p014_l44 (ho : IsOpen U) :
    p014_l43 U f ↔ ∀ K ⊆ U, IsCompact K → BddAbove ((norm ∘ f) '' K) := by
  constructor
  · intro h K hK hk
    let V (m : ℕ) := interior {x | ‖f x‖ ≤ (m : ℝ)}
    have hcov : K ⊆ ⋃ m, V m := by
      intro x hx
      obtain ⟨b, hb⟩ := h x (hK hx)
      obtain ⟨m, hm⟩ := exists_nat_gt b
      exact mem_iUnion.mpr ⟨m, mem_interior_iff_mem_nhds.mpr (hb.mono fun _ hy => hy.trans hm.le)⟩
    obtain ⟨s, hs⟩ := hk.elim_finite_subcover V (fun _ => isOpen_interior) hcov
    refine ⟨↑(s.sup id), ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨m, hm, hv⟩ := mem_iUnion₂.mp (hs hx)
    exact (show ‖f x‖ ≤ (m : ℝ) from @interior_subset _ _ {y | ‖f y‖ ≤ (m:ℝ)} x hv).trans
      (Nat.cast_le.mpr (Finset.le_sup (f := id) hm))
  · intro h x hx
    obtain ⟨K, ⟨hn, hk⟩, hs⟩ := (compact_basis_nhds x).mem_iff.mp (ho.mem_nhds hx)
    obtain ⟨b, hb⟩ := h K hs hk
    exact ⟨b, (eventually_mem_set.mpr hn).mono fun y hy => hb (mem_image_of_mem _ hy)⟩
abbrev CompactBoundCriterion := @p014_l44

theorem p014_l37 :
    definition_1_1_2 U f ↔ p014_l43 U f ∧ ∀ x ∈ U, ∀ i, ∃ d : ℂ,
      Tendsto (fun t : ℂ => (f (update x i (x i + t)) - f x) / t) (𝓝[≠] 0) (𝓝 d) := by
  refine and_congr_right fun _ => forall_congr' fun x => forall_congr' fun _ =>
    forall_congr' fun i => ?_
  constructor
  · intro h
    exact ⟨_, by simpa only [slice, update_eq_self, smul_eq_mul, div_eq_inv_mul] using
      h.hasDerivAt.tendsto_slope_zero⟩
  · rintro ⟨d, hd⟩
    have h : HasDerivAt (slice f x i) d (x i) :=
      hasDerivAt_iff_tendsto_slope_zero.mpr (by
        simpa only [slice, update_eq_self, smul_eq_mul, div_eq_inv_mul] using hd)
    exact h.differentiableAt
abbrev SeparateComplexQuotients := @p014_l37

def p015_l05 (i : Fin n) (f : Space n → ℂ) (z : Space n) :=
  Chapter00.Dz (slice f z i) (z i)
abbrev PartialZ := @p015_l05

def p015_l06 (i : Fin n) (f : Space n → ℂ) (z : Space n) :=
  Chapter00.Dbar (slice f z i) (z i)
abbrev PartialBar := @p015_l06

theorem p015_l36 (hf : definition_1_1_2 U f) (hz : z ∈ U) (i : Fin n) :
    p015_l05 i f z = deriv (slice f z i) (z i) ∧
    Tendsto (fun t : ℂ => (f (update z i (z i + t)) - f z) / t)
      (𝓝[≠] 0) (𝓝 (p015_l05 i f z)) := by
  simpa only [p015_l05, slice, update_eq_self] using Chapter00.p008_l50 (hf.2 z hz i)
abbrev HolomorphicCoordinateDerivative := @p015_l36

lemma slice_at (h : definition_1_1_2 U f) {w : ℂ} {i : Fin n} (hw : update z i w ∈ U) :
    DifferentiableAt ℂ (slice f z i) w := by
  have e := h.2 _ hw i
  unfold slice at e ⊢
  simpa using e

lemma update_diff (x : Space n) (i : Fin n) :
    Differentiable ℂ (fun w => update x i w) := by
  intro w
  refine differentiableAt_pi.mpr fun j => ?_
  by_cases h : j = i
  · subst j; simp
  · simp [update_of_ne h]

lemma of_joint (ho : IsOpen U) (h : DifferentiableOn ℂ f U) : definition_1_1_2 U f := by
  refine ⟨local_of_continuous ho h.continuousOn, fun x hx i => ?_⟩
  exact (h.differentiableAt (show U ∈ 𝓝 (update x i (x i)) by
    simpa using ho.mem_nhds hx)).comp _ (update_diff x i _)

end Lebl.TastyBitsOfSeveralComplexVariables.Chapter01
