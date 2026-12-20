import Lebl.GuideToCultivatingComplexAnalysis.Chapter05.Polynomials
import Mathlib.Topology.Order.ProjIcc

noncomputable section
namespace Lebl.GuideToCultivatingComplexAnalysis.Chapter05
open Set Metric Filter Chapter02 Chapter03 Chapter04
open scoped Topology
variable {n : ℕ} {c : ℕ → ℝ → ℂ} {a b t r : ℝ} {p : ℂ}

private def family (n : ℕ) (c : ℕ → ℝ → ℂ) (t : ℝ) :=
  monicFamily n (fun i => c i t)

private lemma extendCoeffs (h : a ≤ b) (d : ∀ i < n, ContinuousOn (c i) (Icc a b)) :
    ∃ C : ℕ → ℝ → ℂ, (∀ i < n, Continuous (C i)) ∧
      ∀ t ∈ Icc a b, family n C t = family n c t := by
  refine ⟨fun i x => c i (projIcc a b h x),fun i hi =>
    (continuousOn_iff_continuous_restrict.mp (d i hi)).comp continuous_projIcc,?_⟩
  intro x hx
  simp [family,projIcc_of_mem h hx]

private lemma joint (d : ∀ i < n, Continuous (c i)) :
    Continuous (fun x : ℝ × ℂ => family n c x.1 x.2) ∧
    Continuous (fun x : ℝ × ℂ => deriv (family n c x.1) x.2) := by
  have D (t : ℝ) (z : ℂ) :
      deriv (family n c t) z = n*z^(n-1) +
        ∑ i ∈ Finset.range n, c i t*((i:ℂ)*z^(i-1)) := by
    exact ((hasDerivAt_pow n z).add (HasDerivAt.fun_sum
      (A := fun i z => c i t*z^i) (u := Finset.range n)
      (fun i _ => (hasDerivAt_pow i z).const_mul (c i t)))).deriv
  constructor
  · exact (continuous_snd.pow n).add (continuous_finsetSum _ fun i hi =>
      ((d i (Finset.mem_range.mp hi)).comp continuous_fst).mul (continuous_snd.pow i))
  simp_rw [D]
  exact (continuous_const.mul (continuous_snd.pow _)).add
    (continuous_finsetSum _ fun i hi => ((d i (Finset.mem_range.mp hi)).comp continuous_fst).mul
      (continuous_const.mul (continuous_snd.pow _)))

private def momentOn (p : ℂ) (r : ℝ) (k : ℕ) (P : ℂ → ℂ) :=
  τ⁻¹ * circleIntegral (fun z => z^k * (deriv P z/P z)) p r

private lemma parameterMoment (d : ∀ i < n, Continuous (c i)) (h : 0 < r)
    (e : ∀ z ∈ sphere p r, family n c t z ≠ 0) (k : ℕ) :
    ContinuousAt (fun x => momentOn p r k (family n c x)) t := by
  let P := family n c
  let G := fun x z => z^k * (deriv (P x) z/P x z)
  obtain ⟨A,B⟩ := joint d
  have j : ∀ᶠ x in 𝓝 t, ∀ z ∈ sphere p r, P x z ≠ 0 :=
    (isCompact_sphere p r).eventually_forall_of_forall_eventually fun z hz =>
      (A.continuousAt (x := (t,z))).eventually (isOpen_ne.mem_nhds (show P t z ≠ (0:ℂ) from e z hz))
  have L (x z) (u : P x z ≠ 0) :
      ContinuousAt (fun y : ℝ × ℂ => G y.1 y.2) (x,z) :=
    (continuous_snd.pow k).continuousAt.mul (B.continuousAt.div A.continuousAt u)
  have W : ∀ᶠ x in 𝓝 t, ContinuousOn (G x) (sphere p r) := by
    filter_upwards [j] with x hx
    intro z hz
    exact ((L x z (hx z hz)).comp (x := z) (f := fun y => (x,y))
      (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt
  have U : TendstoUniformlyOn G (G t) (𝓝 t) (sphere p r) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    apply (isCompact_sphere p r).eventually_forall_of_forall_eventually
    intro z hz
    have R : ContinuousAt (fun y : ℝ × ℂ => G t y.2) (t,z) :=
      (L t z (e z hz)).comp (x := (t,z)) (f := fun y : ℝ × ℂ => (t,y.2)) (continuousAt_const.prodMk continuous_snd.continuousAt)
    exact (R.dist (L t z (e z hz))).eventually (gt_mem_nhds (by simpa using hε))
  exact tendsto_const_nhds.mul (U.tendsto_circleIntegral_of_continuousOn h.le W)

theorem exercise_5_4_6_a (d : ∀ i < n, ContinuousOn (c i) (Icc a b)) (k : ℕ) :
    ContinuousOn (fun t =>
      let P := monicFamily n (fun i => c i t)
      ∑ z ∈ support P univ, (multiplicity P z:ℂ)*z^k) (Icc a b) := by
  rcases le_or_gt a b with h|h
  case inr => simp [Icc_eq_empty_of_lt h]
  obtain ⟨C,A,E⟩ := extendCoeffs h d
  let P := family n C
  let M := fun t => ∑ i ∈ Finset.range n, ‖C i t‖
  have L : Continuous M := continuous_finsetSum _ fun i hi => (A i (Finset.mem_range.mp hi)).norm
  obtain ⟨x,_,u⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr h) L.continuousOn
  let R := max 1 (M x) + 1
  have r₀ : 0 < R := zero_lt_one.trans ((le_max_left _ _).trans_lt (lt_add_one _))
  have N (t) (ht : t ∈ Icc a b) := (exercise_5_4_10 (n := n) (a := fun i => C i t)
    (r := R) ((max_le_max le_rfl (u ht)).trans_lt (lt_add_one _))).2
  have J (t) (ht : t ∈ Icc a b) (z) (hz : z ∈ sphere (0:ℂ) R) : P t z ≠ 0 :=
    N t ht z (by simpa [mem_sphere] using (mem_sphere.mp hz).symm.le)
  refine (show ContinuousOn (fun t => momentOn 0 R k (P t)) (Icc a b) from
    fun t ht => (parameterMoment A r₀ (J t ht) k).continuousWithinAt).congr ?_
  intro t ht
  have D : Holomorphic (P t) univ := familyHolomorphic _ _
  have j : univ \ Good (P t) = ball 0 R \ Good (P t) := by
    ext z
    refine ⟨fun l => ⟨mem_ball_zero_iff.mpr (lt_of_not_ge fun w =>
      l.2 ⟨analytic isOpen_univ D z trivial,N t ht z w⟩),l.2⟩,fun l => ⟨trivial,l.2⟩⟩
  obtain ⟨v,y,l⟩ := circleData (p := (0:ℂ)) r₀ (subset_univ _)
  have K := p138_l08 isOpen_univ v y D (by rw [roundTrace]; exact J t ht) k
  rw [roundAlong,l] at K
  change (∑ z ∈ support (family n c t) univ, (multiplicity (family n c t) z:ℂ)*z^k) = _
  rw [← E t ht]
  unfold P at j
  have E' : support (family n C t) univ = support (family n C t) (ball 0 R) := by
    unfold support
    generalize (univ \ Good (family n C t)) = S at j ⊢
    subst S
    rfl
  rw [E']; exact K.symm
abbrev ContinuousPowerSums := @exercise_5_4_6_a

theorem exercise_5_4_6_b (d : ∀ i < n, ContinuousOn (c i) (Icc a b))
    (m : t ∈ Ioo a b) (h : 0 < r) (v : SimpleZero (monicFamily n (fun i => c i t)) p)
    (s : ∀ z ∈ ball p (2*r), monicFamily n (fun i => c i t) z = 0 → z = p) :
    ∃ ε > (0:ℝ), ∃ ξ : ℝ → ℂ, ContinuousOn ξ (Ioo (t-ε) (t+ε)) ∧ ξ t = p ∧
      ∀ x ∈ Ioo (t-ε) (t+ε), ξ x ∈ ball p r ∧
        SimpleZero (monicFamily n (fun i => c i x)) (ξ x) ∧
        ∀ z ∈ ball p r, monicFamily n (fun i => c i x) z = 0 → z = ξ x := by
  obtain ⟨C,A,E⟩ := extendCoeffs (m.1.trans m.2).le d
  let P := family n C
  have D (x) : Holomorphic (P x) univ := familyHolomorphic _ _
  have H (x z) := analytic isOpen_univ (D x) z trivial
  have V : SimpleZero (P t) p := by rw [show P t = _ from E t (Ioo_subset_Icc_self m)]; exact v
  have W (z) (hz : z ∈ closedBall p r) : P t z = 0 → z = p := by
    rw [show P t = _ from E t (Ioo_subset_Icc_self m)]
    exact s z (closedBall_subset_ball (by linarith : r < 2*r) hz)
  have b₀ := sphereAvoids h W
  have j : ∀ᶠ x in 𝓝 t, ∀ z ∈ sphere p r, ‖P t z-P x z‖ < ‖P t z‖ := by
    apply (isCompact_sphere p r).eventually_forall_of_forall_eventually
    intro z hz
    have k : Continuous (fun y : ℝ × ℂ => P t y.2) :=
      (show Differentiable ℂ (P t) from fun z => D t z trivial).continuous.comp continuous_snd
    exact (k.sub (joint A).1).norm.continuousAt.eventually_lt k.norm.continuousAt
      (by simpa [P] using norm_pos_iff.mpr (b₀ z hz))
  obtain ⟨ε,l,B⟩ := Metric.mem_nhds_iff.mp ((isOpen_Ioo.eventually_mem m).and j)
  have T {x} (hx : x ∈ Ioo (t-ε) (t+ε)) := B (show x ∈ ball t ε by
    rw [mem_ball,Real.dist_eq,abs_lt]
    constructor <;> linarith [hx.1,hx.2])
  let ξ := fun x => momentOn p r 1 (P x)
  have K (x) (hx : x ∈ Ioo (t-ε) (t+ε)) (z) (hz : z ∈ sphere p r) : P x z ≠ 0 :=
    fun e => by simpa [e] using (T hx).2 z hz
  have R (x) (hx : x ∈ Ioo (t-ε) (t+ε)) :
      ξ x ∈ ball p r ∧ SimpleZero (P x) (ξ x) ∧ ∀ z ∈ ball p r, P x z = 0 → z = ξ x := by
    have u : count (P x) (ball p r) = 1 := by
      rw [← strictDisc isOpen_univ h (subset_univ _) (D t) (D x) (T hx).2,
        countOnly (mem_ball_self h) (fun z _ => H t z) V (fun z hz => W z (ball_subset_closedBall hz))]
      simp
    obtain ⟨z,⟨hz,q⟩,e⟩ := countOne isOpen_univ h (subset_univ _) (D x) (K x hx) u
    have U (y) (hy : y ∈ ball p r) (g : P x y = 0) : y = z := e y ⟨hy,g⟩
    obtain ⟨k,Y⟩ := isolatedOrder (H x z) q (by
      filter_upwards [nhdsWithin_le_nhds (isOpen_ball.mem_nhds hz),self_mem_nhdsWithin]
        with y hy w using fun g => w (U y hy g))
    have S : SimpleZero (P x) z := by
      have Z := countOnly hz (fun y _ => H x y) Y U
      obtain rfl : k = 1 := by omega
      exact Y
    obtain ⟨L,N,G⟩ := circleData h (subset_univ (closedBall p r))
    have Y := p138_l18 isOpen_univ L N (D x) (by rw [roundTrace]; exact K x hx)
      (by rwa [G]) S (by rwa [G])
    rw [roundAlong] at Y
    have z₀ : ξ x = z := by simpa [ξ,momentOn] using Y
    rw [z₀]
    exact ⟨hz,S,U⟩
  refine ⟨ε,l,ξ,fun x hx => (parameterMoment A h (K x hx) 1).continuousWithinAt,?_,?_⟩
  · exact ((R t ⟨by linarith,by linarith⟩).2.2 p (mem_ball_self h) (zeroValue V)).symm
  intro x hx
  have L := R x hx
  rw [show P x = _ from E x (Ioo_subset_Icc_self (T hx).1)] at L
  exact L
abbrev ContinuousSimpleBranch := @exercise_5_4_6_b

end Lebl.GuideToCultivatingComplexAnalysis.Chapter05
