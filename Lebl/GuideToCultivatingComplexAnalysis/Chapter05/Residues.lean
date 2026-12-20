import Lebl.GuideToCultivatingComplexAnalysis.Chapter05.Coefficients

noncomputable section
namespace Lebl.GuideToCultivatingComplexAnalysis.Chapter05
open Complex Set Filter Metric Chapter02 Chapter03 Chapter04
open scoped Topology
variable {p : ℂ} {f g : ℂ → ℂ} {U V : Set ℂ} {A : List (ℤ × Track U)} {r R : ℝ}

def definition_5_3_1 (f : ℂ → ℂ) (p : ℂ) := coeff f p (-1)
abbrev Res := definition_5_3_1

theorem p131_l34 (d : Isolated f p) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), Res f p = τ⁻¹ * circleIntegral f p r := by
  filter_upwards [coeffCircle d] with s h
  simp [Res,definition_5_3_1,h,moment]
abbrev SmallCircleResidue := @p131_l34

theorem p131_l24 (d : Holomorphic f (ball p R \ {p})) (h : 0 < r) (l : r < R) :
    τ⁻¹ * circleIntegral f p r = Res f p := by
  simp [Res,definition_5_3_1,momentStable (h.trans l) d h l,moment]
abbrev CircularResidue := @p131_l24

lemma resCongr (e : f =ᶠ[𝓝[≠] p] g) : Res f p = Res g p := congrFun (coeffCongr e) _

lemma noResidue (h : Removable f p) : Res f p = 0 := by
  obtain ⟨g,a,b⟩ := h
  rw [resCongr b]
  simpa [Res,definition_5_3_1] using regularNegative a 0

theorem theorem_5_3_2 (S : Finset ℂ) (o : IsOpen V) (s : V ⊆ U) (i : ↑S ⊆ V)
    (a : Cycle A) (n : NullIn A V) (t : trace A ⊆ V \ ↑S)
    (d : Holomorphic f (V \ ↑S)) :
    τ⁻¹ * Along A f = ∑ z ∈ S, Winding A z * Res f z := by
  classical
  induction S using Finset.induction_on generalizing A V with
  | empty =>
    simp only [Finset.coe_empty,sdiff_empty] at d t
    rw [theorem_4_2_3 o d a t n,mul_zero,Finset.sum_empty]
  | @insert p S u ih =>
    let W := V \ {p}
    have oW : IsOpen W := o.sdiff isClosed_singleton
    have v : p ∈ V := i (Finset.mem_insert_self _ _)
    have E : V \ (↑(insert p S : Finset ℂ) : Set ℂ) = W \ ↑S := by
      ext z; simp [W]; tauto
    have Y : IsOpen (V \ (↑S : Set ℂ)) := o.sdiff S.finite_toSet.isClosed
    obtain ⟨R,l,b⟩ := Metric.mem_nhds_iff.mp (Y.mem_nhds (show p ∈ V \ ↑S from ⟨v,u⟩))
    let r := R/2
    have h : 0 < r := half_pos l
    have q : closedBall p r ⊆ V \ ↑S := (closedBall_subset_ball (half_lt_self l)).trans b
    have m : sphere p r ⊆ U := fun _ hz => s (q (sphere_subset_closedBall hz)).1
    let B := roundChain h m
    obtain ⟨k,hk⟩ := proposition_4_1_2 a (p := p)
      (fun j => (t j).2 (Finset.mem_insert_self _ _))
    have c : Cycle (difference A (scale k B)) :=
      appendCycle a (scaleCycle _ (scaleCycle k (roundCycle h m)))
    have H (z) (hz : z ∉ closedBall p r) :
        Winding (difference A (scale k B)) z = Winding A z := by
      rw [windSub,windScale,(exercise_4_1_6 h m).2 hz,mul_zero,sub_zero]
    have N : NullIn (difference A (scale k B)) W := by
      intro z hz
      by_cases j : z ∈ V
      · have e : z = p := by_contra fun e => hz ⟨j,e⟩
        subst z
        rw [windSub,windScale,(exercise_4_1_6 h m).1 (mem_ball_self h),hk,mul_one,sub_self]
      rw [H z (fun j' => j (q j').1),n _ j]
    have D : Holomorphic f (ball p R \ {p}) := by
      intro z hz
      exact d z (E.symm ▸ (show z ∈ W \ ↑S from ⟨⟨(b hz.1).1,hz.2⟩,(b hz.1).2⟩))
    rw [E] at d t
    have T : trace (difference A (scale k B)) ⊆ W \ ↑S := by
      rw [difference,traceAdd,traceScale,traceScale,show trace B = _ from roundTrace h m]
      exact union_subset t fun z hz =>
        ⟨⟨(q (sphere_subset_closedBall hz)).1,sub_ne_zero.mp (away h hz)⟩,
          (q (sphere_subset_closedBall hz)).2⟩
    have L := ih oW (sdiff_subset.trans s) (fun z hz =>
      ⟨i (Finset.mem_insert_of_mem hz),ne_of_mem_of_not_mem hz u⟩) c N T d
    rw [subtractAlong,(p059_l03 B [] k f).2,show Along B f = _ from roundAlong h m f] at L
    rw [Finset.sum_insert u,hk,← p131_l24 D h (half_lt_self l)]
    have e : (∑ z ∈ S, Winding (difference A (scale k B)) z * Res f z) =
        ∑ z ∈ S, Winding A z * Res f z :=
      Finset.sum_congr rfl fun z hz => by rw [H z (fun j => (q j).2 hz)]
    rw [e] at L
    rw [← L]
    ring
abbrev ResidueTheorem := @theorem_5_3_2

lemma resAdd (a : Isolated f p) (b : Isolated g p) :
    Res (f+g) p = Res f p + Res g p := by
  have u : Isolated (f+g) p := (a.and b).mono fun _ h => h.1.add h.2
  obtain ⟨r,h,l,m,k,v,t⟩ := ((eventually_mem_set.mpr self_mem_nhdsWithin).and ((p131_l34 u).and
    ((p131_l34 a).and ((p131_l34 b).and ((smallCircle a).and (smallCircle b)))))).exists
  have hr : 0 < r := h
  rw [l,m,k,Pi.add_def,circleIntegral.integral_add
    (ContinuousOn.circleIntegrable hr.le fun z hz => (v z hz).continuousAt.continuousWithinAt)
    (ContinuousOn.circleIntegrable hr.le fun z hz => (t z hz).continuousAt.continuousWithinAt),mul_add]

theorem proposition_5_3_3 (a : AnalyticAt ℂ f p) (b : Isolated g p) :
    Res (f+g) p = Res g p := by
  rw [resAdd (eventually_nhdsWithin_of_eventually_nhds
    (a.eventually_analyticAt.mono fun _ h => h.differentiableAt)) b,
    noResidue ⟨f,a,EventuallyEq.rfl⟩,zero_add]
abbrev RegularSummand := @proposition_5_3_3

lemma shiftedRes (d : Isolated f p) {n : ℕ} (a : AnalyticAt ℂ g p)
    (e : clearPower f p (n+1) =ᶠ[𝓝[≠] p] g) : Res f p = taylor g p n := by
  rw [← regularCoeff a,← coeffCongr e,shiftCoeff d,show (n:ℤ)-↑(n+1:ℕ) = -1 by omega]
  rfl

lemma jetAnalytic (a : AnalyticAt ℂ g p) (n : ℕ) : AnalyticAt ℂ (iteratedDeriv n g) p := by
  induction n with
  | zero => simpa
  | succ n ih => rw [iteratedDeriv_succ]; exact ih.deriv

theorem proposition_5_3_4 {k : ℕ} (b : PoleOfOrder f p k) :
    Tendsto (iteratedDeriv (k-1) (clearPower f p k)) (𝓝[≠] p)
      (𝓝 (((k-1).factorial:ℂ) * Res f p)) := by
  obtain ⟨g,a,e⟩ := (boundedExtension (clearIso b.1.1)).mp b.2.1
  have i := Nat.sub_add_cancel (poleSigned b).1
  have E : clearPower f p (k-1+1) =ᶠ[𝓝[≠] p] g := by rwa [i]
  rw [shiftedRes b.1.1 a E,taylor,mul_div_cancel₀ _ (by exact_mod_cast (Nat.factorial_ne_zero _))]
  apply (jetAnalytic a (k-1)).continuousAt.continuousWithinAt.tendsto.congr'
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds
    (eventually_eventually_nhds.mpr (eventually_nhdsWithin_iff.mp e)),
    self_mem_nhdsWithin] with z hz n
  have H : clearPower f p k =ᶠ[𝓝 z] g := by
    filter_upwards [hz,isOpen_ne.mem_nhds (show z ≠ p from n)] with y a b
    exact a b
  exact (H.iteratedDeriv_eq _).symm
abbrev PoleDerivativeResidue := @proposition_5_3_4

theorem p133_l33 (h : SimplePole f p) :
    Tendsto (fun z => (z-p)*f z) (𝓝[≠] p) (𝓝 (Res f p)) := by
  have e := proposition_5_3_4 h; unfold clearPower at e; simpa using e
abbrev SimplePoleLimit := @p133_l33
abbrev exercise_5_3_1 := @proposition_5_3_4
abbrev RecoverResidueByDifferentiation := @exercise_5_3_1

lemma simpleDeriv (h : SimpleZero g p) : deriv g p ≠ 0 := by
  simpa [iteratedDeriv_succ] using
    ((analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero h.2.1).mp h.2.2).2

theorem proposition_5_3_5 (a : AnalyticAt ℂ f p) (h : SimpleZero g p) :
    Res (f/g) p = f p / deriv g p := by
  have e := h.2.1.differentiableAt.hasDerivAt
  rw [hasDerivAt_iff_tendsto_slope] at e
  have t : Tendsto (clearPower (f/g) p 1) (𝓝[≠] p) (𝓝 (f p / deriv g p)) := by
    apply (a.continuousAt.continuousWithinAt.tendsto.div e (simpleDeriv h)).congr'
    filter_upwards [self_mem_nhdsWithin,zeroGerm h] with z hz n
    simp only [slope_def_field,zeroValue h,sub_zero,clearPower,pow_one,Pi.div_apply]
    field_simp [sub_ne_zero.mpr (show z ≠ p from hz)]
  have d : Isolated (f/g) p := ((a.meromorphicAt.div h.2.1.meromorphicAt).eventually_analyticAt).mono
    fun _ b => b.differentiableAt
  have A := fillLimit (clearIso d) t
  rw [shiftedRes (n := 0) d A (fillEq _ _ _)]
  simp [taylor]
abbrev QuotientResidue := @proposition_5_3_5
abbrev exercise_5_3_2 := @proposition_5_3_5
abbrev EvaluateSimpleQuotient := @exercise_5_3_2

def p136_l03 (f : ℂ → ℂ) := Res (fun z => -(z^2)⁻¹*f z⁻¹) 0
abbrev ResidueAtInfinity := p136_l03

end Lebl.GuideToCultivatingComplexAnalysis.Chapter05
