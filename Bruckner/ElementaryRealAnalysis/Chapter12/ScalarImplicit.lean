import Bruckner.ElementaryRealAnalysis.Chapter12.ScalarImplicitBox
import Mathlib.Analysis.Normed.Module.Convex

/-! §12.6.2. The elementary proof of Theorem 12.44 works for any number
of independent variables. Only the moving coordinate and the dependent
coordinate occur in the mean-value step. -/

noncomputable section
namespace Bruckner.ElementaryRealAnalysis.Chapter12

open Chapter11 Filter Set ScalarImplicit
open scoped Topology

variable {n : ℕ} {F : Rn (n + 1) → ℝ} {D : Set (Rn (n + 1))}
  {a : Rn n} {b : ℝ} {I : Set (Rn n)} {J : Set ℝ} {φ : Rn n → ℝ}

/-- A smaller box can be chosen inside the original neighborhoods. Its solution
agrees with the old one on its entire base, not just at its center. -/
theorem p778_l19 (hD : IsOpen D) (hF : ContDiffOn ℝ 1 F D)
    (hI : I ∈ 𝓝 a) (hJ : J ∈ 𝓝 (φ a)) (ha : point a (φ a) ∈ D)
    (hz : F (point a (φ a)) = 0) (hn : Partial F (Fin.last n) (point a (φ a)) ≠ 0)
    (hu : ∀ x ∈ I, ∀ z ∈ J, F (point x z) = 0 → z = φ x)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ r > 0, ∃ c > 0, 2 * c < ε ∧ base a r ⊆ I ∧ Icc (φ a - c) (φ a + c) ⊆ J ∧
      ∃ g : Rn n → ℝ, EqOn g φ (base a r) ∧ ∀ x ∈ base a r,
        F (point x (g x)) = 0 ∧ g x ∈ Ioo (φ a - c) (φ a + c) ∧ |g x - g a| < 2 * c := by
  have hs := mul_self_pos.mpr hn
  obtain ⟨r, hr, c, hc, he, hi, hj, hb⟩ := p778_l06_corrected hD hF ha hz hs hI hJ hε
  obtain ⟨g, hg⟩ := p778_l15 hc hn hb
  have heq : EqOn g φ (base a r) := fun x hx =>
    hu x (hi hx) _ (hj (Ioo_subset_Icc_self (hg x hx).1)) (hg x hx).2.1
  refine ⟨r, hr, c, hc, he, hi, hj, g, heq, fun x hx => ?_⟩
  obtain ⟨hmem, hzero, _⟩ := hg x hx
  refine ⟨hzero, hmem, ?_⟩
  rw [heq (center_mem_base a hr), abs_lt]
  constructor <;> linarith [hmem.1, hmem.2]

abbrev ArbitrarilyShortBoxesGiveTheSameSolution := @p778_l19

theorem p779_l04 (hD : IsOpen D) (hF : ContDiffOn ℝ 1 F D)
    (hI : IsOpen I) (hJ : IsOpen J)
    (hg : ∀ x ∈ I, φ x ∈ J ∧ point x (φ x) ∈ D ∧ F (point x (φ x)) = 0 ∧
      Partial F (Fin.last n) (point x (φ x)) ≠ 0)
    (hu : ∀ x ∈ I, ∀ z ∈ J, F (point x z) = 0 → z = φ x) :
    ContinuousOn φ I := by
  intro x hx
  apply ContinuousAt.continuousWithinAt
  rw [Metric.continuousAt_iff']
  intro ε hε
  obtain ⟨hj, hd, hz, hn⟩ := hg x hx
  obtain ⟨r, hr, c, _, he, _, _, g, heq, h⟩ :=
    p778_l19 hD hF (hI.mem_nhds hx) (hJ.mem_nhds hj) hd hz hn hu hε
  filter_upwards [(open_base x r).mem_nhds (center_mem_base x hr)] with y hy
  rw [Real.dist_eq, ← heq hy, ← heq (center_mem_base x hr)]
  exact (h y hy).2.2.trans he

abbrev ContinuityFromTheShrinkingBoxes := @p779_l04

section TwoCoordinates

variable {m : ℕ} {G : Rn m → ℝ} {p : Rn m} {i j : Fin m}

/-- Equation (86) on the actual segment, with the same intermediate
parameter for both coordinates. Neither increment needs to be positive. -/
theorem p779_l19 (p : Rn m) (i j : Fin m) (h k : ℝ)
    (hd : ∀ t ∈ Icc (0 : ℝ) 1,
      DifferentiableAt ℝ G (p + t • (h • Axis i + k • Axis j))) :
    ∃ t ∈ Ioo (0 : ℝ) 1,
      G (p + (h • Axis i + k • Axis j)) - G p =
        Partial G i (p + t • (h • Axis i + k • Axis j)) * h +
        Partial G j (p + t • (h • Axis i + k • Axis j)) * k := by
  let v := h • Axis i + k • Axis j
  let f (t : ℝ) := G (p + t • v)
  let d (t : ℝ) := fderiv ℝ G (p + t • v) v
  have hf (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : HasDerivAt f (d t) t := by
    rw [hasDerivAt_iff_isLittleO_nhds_zero]
    simpa only [f, d, v, add_smul, ← add_assoc] using
      hasLineDerivAt_iff_isLittleO_nhds_zero.mp ((hd t ht).hasFDerivAt.hasLineDerivAt v)
  obtain ⟨t, ht, he⟩ := exists_hasDerivAt_eq_slope f d zero_lt_one
    (fun t ht => (hf t ht).continuousAt.continuousWithinAt)
    (fun t ht => hf t (Ioo_subset_Icc_self ht))
  refine ⟨t, ht, ?_⟩
  have dt := hd t (Ioo_subset_Icc_self ht)
  have hh : G (p + v) - G p = d t := by
    simpa only [f, one_smul, zero_smul, add_zero, sub_zero, div_one] using he.symm
  change G (p + v) - G p =
    Partial G i (p + t • v) * h + Partial G j (p + t • v) * k
  rw [hh]
  simp only [d, v, Partial, p713_l11, dt.lineDeriv_eq_fderiv, map_add, map_smul,
    smul_eq_mul, mul_comm]

abbrev TwoCoordinateMeanValueOnTheGraphChord := @p779_l19

/-- Uniformly for all intermediate parameters, including any choice produced
by the mean-value theorem, the intermediate point tends to the base point. -/
theorem p779_l43 {v : ℝ → Rn m} (hv : Tendsto v (𝓝 0) (𝓝 0)) {P : Rn m → Prop}
    (hp : ∀ᶠ q in 𝓝 p, P q) :
    ∀ᶠ h in 𝓝 (0 : ℝ), ∀ t ∈ Icc (0 : ℝ) 1, P (p + t • v h) := by
  obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff_ball.mp hp
  have he : Tendsto (fun h => p + v h) (𝓝 0) (𝓝 p) := by
    simpa only [add_zero] using (tendsto_const_nhds (x := p)).add hv
  filter_upwards [he.eventually (Metric.ball_mem_nhds p hr)] with h hh
  intro t ht
  apply hb
  simpa only [add_sub_cancel_left] using
    (convex_ball p r).add_smul_sub_mem (Metric.mem_ball_self hr) hh ht

abbrev EveryIntermediatePointApproachesTheBase := @p779_l43

/-- The minus sign in (85) persists on taking the limit. Here `k h` is
the dependent increment, so the result also works for permuted coordinates. -/
theorem p779_l34_corrected (hd : ∀ᶠ q in 𝓝 p, DifferentiableAt ℝ G q)
    (hi : ContinuousAt (Partial G i) p) (hj : ContinuousAt (Partial G j) p)
    (hn : Partial G j p ≠ 0) {k : ℝ → ℝ} (hk : Tendsto k (𝓝 0) (𝓝 0))
    (hz : ∀ᶠ h : ℝ in 𝓝 0, G (p + (h • Axis i + k h • Axis j)) = G p) :
    Tendsto (fun h => k h / h) (𝓝[≠] 0) (𝓝 (-Partial G i p / Partial G j p)) := by
  let v (h : ℝ) := h • Axis i + k h • Axis j
  have hv : Tendsto v (𝓝 0) (𝓝 0) := by
    simpa only [v, id_eq, Pi.smul_apply, Pi.add_apply, zero_smul, add_zero] using
      ((tendsto_id (x := 𝓝 (0 : ℝ))).smul (tendsto_const_nhds (x := Axis i))).add
        (hk.smul (tendsto_const_nhds (x := Axis j)))
  have hq : ContinuousAt (fun q => -Partial G i q / Partial G j q) p :=
    hi.neg.div hj hn
  have hne : ∀ᶠ q in 𝓝 p, Partial G j q ≠ 0 := hj.eventually_ne hn
  apply tendsto_iff_forall_eventually_mem.mpr
  intro S hS
  have hs : ∀ᶠ q in 𝓝 p, -Partial G i q / Partial G j q ∈ S := hq.tendsto hS
  have hall := p779_l43 hv (hd.and (hne.and hs))
  have hpunct : ∀ᶠ h : ℝ in 𝓝[≠] 0, h ≠ 0 := self_mem_nhdsWithin
  filter_upwards [hall.filter_mono nhdsWithin_le_nhds,
    hz.filter_mono nhdsWithin_le_nhds, hpunct] with h hseg hh h0
  obtain ⟨t, ht, he⟩ := p779_l19 (G := G) p i j h (k h) (fun s hs => (hseg s hs).1)
  obtain ⟨hden, hmem⟩ := (hseg t (Ioo_subset_Icc_self ht)).2
  rw [hh, sub_self] at he
  have heq : k h / h = -Partial G i (p + t • v h) / Partial G j (p + t • v h) := by
    rw [div_eq_div_iff h0 hden, mul_comm (k h), neg_mul]
    dsimp only [v]
    linarith
  rw [heq]
  exact hmem

abbrev LimitOfDependentIncrementsIsNegativePartialRatio := @p779_l34_corrected

end TwoCoordinates

/-- Freeze all but coordinate `i`. The same two-increment calculation as
for Theorem 12.40 now yields that partial, with no differentiability of the
solution presumed. -/
theorem exercise_12_6_3 (hD : IsOpen D) (hF : ContDiffOn ℝ 1 F D)
    (ha : point a (φ a) ∈ D) (hn : Partial F (Fin.last n) (point a (φ a)) ≠ 0)
    (hc : ContinuousAt φ a) (hz : ∀ᶠ x in 𝓝 a, F (point x (φ x)) = 0) (i : Fin n) :
    HasPartialAt φ i a
      (-Partial F i.castSucc (point a (φ a)) / Partial F (Fin.last n) (point a (φ a))) := by
  let k (h : ℝ) := φ (a + h • Axis i) - φ a
  have hu : Tendsto (fun h : ℝ => a + h • Axis i) (𝓝 0) (𝓝 a) := by
    simpa only [id_eq, Pi.smul_apply, Pi.add_apply, zero_smul, add_zero] using (tendsto_const_nhds (x := a)).add
      ((tendsto_id (x := 𝓝 (0 : ℝ))).smul (tendsto_const_nhds (x := Axis i)))
  have hk : Tendsto k (𝓝 0) (𝓝 0) := by
    simpa only [Function.comp_def, sub_self] using
      (hc.tendsto.comp hu).sub (tendsto_const_nhds (x := φ a))
  have hd : ∀ᶠ q in 𝓝 (point a (φ a)), DifferentiableAt ℝ F q := by
    filter_upwards [hD.mem_nhds ha] with q hq
    exact (hF.contDiffAt (hD.mem_nhds hq)).differentiableAt_one
  have hp (j : Fin (n + 1)) :=
    (((continuousPartials_iff hD).mpr hF).2 j).continuousAt (hD.mem_nhds ha)
  apply p713_l12.mpr
  refine p779_l34_corrected hd (hp i.castSucc) (hp (Fin.last n)) hn hk ?_
  filter_upwards [hu.eventually hz] with h hh
  have hsum : φ a + k h = φ (a + h • Axis i) := by dsimp only [k]; ring
  rw [← ScalarImplicit.shift, hsum, hz.self_of_nhds, hh]

abbrev SameScalarProofAfterFreezingTheOtherCoordinates := @exercise_12_6_3

/-- Uniqueness is local in the dependent coordinate: the zero set *in*
`I × J` is exactly the graph. No constraint is imposed outside the base. -/
theorem theorem_12_44 (hD : IsOpen D)
    (hd : ∀ p ∈ D, ∀ i, ∃ d, HasPartialAt F i p d)
    (hp : ∀ i, ContinuousOn (Partial F i) D)
    (ha : point a b ∈ D) (hz : F (point a b) = 0)
    (hn : Partial F (Fin.last n) (point a b) ≠ 0) :
    ∃ I : Set (Rn n), ∃ J : Set ℝ, ∃ φ : Rn n → ℝ,
      IsOpen I ∧ a ∈ I ∧ IsOpen J ∧ b ∈ J ∧
      (∀ x ∈ I, ∀ z ∈ J, point x z ∈ D) ∧
      φ a = b ∧ MapsTo φ I J ∧
      (∀ x ∈ I, ∀ z ∈ J, F (point x z) = 0 ↔ z = φ x) ∧
      ContDiffOn ℝ 1 φ I ∧ (∀ i, ContinuousOn (Partial φ i) I) ∧
      ∀ x ∈ I, Partial F (Fin.last n) (point x (φ x)) ≠ 0 ∧
        ∀ i, HasPartialAt φ i x
          (-Partial F i.castSucc (point x (φ x)) / Partial F (Fin.last n) (point x (φ x))) := by
  have hF := (continuousPartials_iff hD).mp ⟨hd, hp⟩
  obtain ⟨r, hr, c, hc, _, _, _, hbox⟩ := p778_l06_corrected hD hF ha hz
    (mul_self_pos.mpr hn) univ_mem univ_mem zero_lt_one
  obtain ⟨φ, hφ⟩ := p778_l15 hc hn hbox
  let I := base a r
  let J := Ioo (b - c) (b + c)
  have hI : IsOpen I := open_base a r
  have hJ : IsOpen J := isOpen_Ioo
  have hm : MapsTo φ I J := fun x hx => (hφ x hx).1
  have hi (x) (hx : x ∈ I) (z) (hz : z ∈ J) :=
    (hbox x hx).inside z (Ioo_subset_Icc_self hz)
  have hu : ∀ x ∈ I, ∀ z ∈ J, F (point x z) = 0 → z = φ x :=
    fun x hx z hz => (hφ x hx).2.2 z (Ioo_subset_Icc_self hz)
  have hg : ∀ x ∈ I, φ x ∈ J ∧ point x (φ x) ∈ D ∧ F (point x (φ x)) = 0 ∧
      Partial F (Fin.last n) (point x (φ x)) ≠ 0 := by
    intro x hx
    have hh := hi x hx _ (hm hx)
    exact ⟨hm hx, hh.1, (hφ x hx).2.1, right_ne_zero_of_mul hh.2.ne'⟩
  have hcont := p779_l04 hD hF hI hJ hg hu
  have hder (x : Rn n) (hx : x ∈ I) (i : Fin n) :=
    exercise_12_6_3 hD hF (hg x hx).2.1 (hg x hx).2.2.2
      (hcont.continuousAt (hI.mem_nhds hx))
      (show ∀ᶠ y in 𝓝 x, F (point y (φ y)) = 0 from
        (eventually_mem_set.mpr (hI.mem_nhds hx)).mono fun y hy => (hφ y hy).2.1) i
  have hpoint : Continuous (fun p : Rn n × ℝ => point p.1 p.2) :=
    continuous_point continuous_fst continuous_snd
  have hgraph : ContinuousOn (fun x => point x (φ x)) I :=
    hpoint.comp_continuousOn (continuousOn_id.prodMk hcont)
  have hpc : ∀ i, ContinuousOn (Partial φ i) I := by
    intro i
    have hc' (j : Fin (n + 1)) : ContinuousOn (fun x => Partial F j (point x (φ x))) I :=
      (hp j).comp hgraph (fun x hx => (hg x hx).2.1)
    exact ((hc' i.castSucc).neg.div (hc' (Fin.last n)) (fun x hx => (hg x hx).2.2.2)).congr
      (fun x hx => p713_l18 (hder x hx i))
  refine ⟨I, J, φ, hI, center_mem_base a hr, hJ, middle b hc, fun x hx z hz => (hi x hx z hz).1,
    (hu a (center_mem_base a hr) b (middle b hc) hz).symm, hm, ?_,
    (continuousPartials_iff hI).mp ⟨fun x hx i => ⟨_, hder x hx i⟩, hpc⟩, hpc,
    fun x hx => ⟨(hg x hx).2.2.2, hder x hx⟩⟩
  intro x hx z hz
  exact ⟨hu x hx z hz, fun he => by rw [he]; exact (hφ x hx).2.1⟩

abbrev ScalarImplicitFunctionTheorem := @theorem_12_44

abbrev exercise_12_6_4 := @theorem_12_44

abbrev ScalarImplicitFunctionInEveryDimension := @exercise_12_6_4

theorem p777_l22 {ψ : Rn n → ℝ}
    (h : ∀ x ∈ I, ∀ z ∈ J, F (point x z) = 0 ↔ z = φ x)
    (hm : MapsTo ψ I J) (hz : ∀ x ∈ I, F (point x (ψ x)) = 0) :
    EqOn ψ φ I := fun x hx => (h x hx _ (hm hx)).mp (hz x hx)

abbrev UniquenessOfSolutionsValuedInTheChosenNeighborhood := @p777_l22

end Bruckner.ElementaryRealAnalysis.Chapter12
