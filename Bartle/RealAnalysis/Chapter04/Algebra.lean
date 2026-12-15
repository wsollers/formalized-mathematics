import Bartle.RealAnalysis.Chapter04.LimitExercises
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Topology.Algebra.Polynomial

/-! §4.2. Local boundedness includes the center when it belongs to the domain. -/
namespace Bartle.RealAnalysis.Chapter04
noncomputable section
open Filter Set Topology Chapter03

variable {A : Set ℝ} {a b c x L M H : ℝ} {f g h : ℝ → ℝ}

def definition_4_2_1 (A : Set ℝ) (c : ℝ) (f : ℝ → ℝ) :=
  ∃ δ > 0, ∃ M > 0, ∀ x ∈ A, |x-c| < δ → |f x| ≤ M

theorem theorem_4_2_2 (_hc : Accum A c) (t : Has A c f L) : definition_4_2_1 A c f := by
  obtain ⟨δ,hd,p⟩ := radius.mp t 1 zero_lt_one
  have B (x) (hx : x ∈ A) (hn : x ≠ c) (e : |x-c| < δ) : |f x| ≤ |L|+1 := by
    have l := abs_add_le (f x-L) L
    rw [sub_add_cancel] at l
    linarith [p x hx hn e]
  by_cases h : c ∈ A
  · refine ⟨δ,hd,max |f c| (|L|+1),lt_max_of_lt_right (by positivity),fun x hx e => ?_⟩
    by_cases hn : x = c
    · subst x; exact le_max_left _ _
    · exact (B x hx hn e).trans (le_max_right _ _)
  · exact ⟨δ,hd,|L|+1,by positivity,fun x hx => B x hx (by rintro rfl; contradiction)⟩

theorem definition_4_2_3 (f g h : ℝ → ℝ) (b : ℝ) (_hh : ∀ x ∈ A, h x ≠ 0) (hx : x ∈ A) :
    (f+g) x = f x+g x ∧ (f-g) x = f x-g x ∧ (f*g) x = f x*g x ∧
    (b • f) x = b*f x ∧ (f/h) x = f x/h x :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem theorem_4_2_4_a (hc : Accum A c) (p : Has A c f L) (q : Has A c g M) (b : ℝ) :
    Has A c (f+g) (L+M) ∧ Has A c (f-g) (L-M) ∧ Has A c (f*g) (L*M) ∧
    Has A c (b • f) (b*L) :=
  ⟨p.add q,p.sub q,(theorem_4_1_8 hc).mpr fun u hu =>
    ((theorem_4_1_8 hc).mp p u hu).mul ((theorem_4_1_8 hc).mp q u hu),p.const_mul b⟩

theorem theorem_4_2_4_b_counterexample :
    Accum univ 0 ∧ (∀ x ∈ (univ : Set ℝ), (1:ℝ) ≠ 0) ∧
    Has univ 0 (fun _ => 1) 1 ∧ NoLimit univ 0 (Real.sign / fun _ => 1) :=
  ⟨fullAccum 0,fun _ _ => one_ne_zero,tendsto_const_nhds,by
    simpa only [show Real.sign / (fun _ => (1:ℝ)) = Real.sign by ext; simp] using
      (show NoLimit univ 0 Real.sign from example_4_1_10_b)⟩

theorem theorem_4_2_4_b_corrected (_hc : Accum A c) (p : Has A c f L)
    (_hh : ∀ x ∈ A, h x ≠ 0) (q : Has A c h H) (e : H ≠ 0) :
    Has A c (f/h) (L/H) := p.div q e

theorem p118_l28 : Has (Ioi 0) 0 (fun x => x) 0 ∧ Has (Ioi 0) 0 (fun x => x/x) 1 ∧
    NoLimit (Ioi 0) 0 (fun x => 1/x) :=
  ⟨inputLim _ _,tendsto_nhds_of_eventually_eq ((inputs _ _).mono fun _ hx => div_self hx.2),
    example_4_1_10_a⟩

theorem p118_l40 (_hc : Accum A c) {n : ℕ} (F : Fin n → ℝ → ℝ) (l : Fin n → ℝ)
    (p : ∀ i, Has A c (F i) (l i)) :
    Has A c (fun x => ∑ i, F i x) (∑ i, l i) ∧
    Has A c (fun x => ∏ i, F i x) (∏ i, l i) :=
  ⟨tendsto_finsetSum _ fun i _ => p i,tendsto_finsetProd _ fun i _ => p i⟩

theorem p118_l54 (_hc : Accum A c) (p : Has A c f L) (n : ℕ) :
    Has A c (fun x => (f x)^n) (L^n) := p.pow n

theorem example_4_2_5_a (c : ℝ) : Has univ c (fun x => x^2) (c^2) ∧
    (0 < c → Has (Ioi 0) c (fun x => 1/x) (1/c)) :=
  ⟨(example_4_1_7_b c).pow 2,fun hc => theorem_4_2_4_b_corrected (rightAccum hc.le)
    (f := fun _ => 1) tendsto_const_nhds (fun _ hx => ne_of_gt hx) (inputLim _ _) hc.ne'⟩

theorem example_4_2_5_b : Has univ 2 (fun x => (x^2+1)*(x^3-4)) 20 := by
  have t := inputLim univ 2
  convert ((t.pow 2).add_const 1).mul ((t.pow 3).sub_const 4) using 2
  norm_num

theorem example_4_2_5_c : Has univ 2 (fun x => x^2+1) 5 ∧
    Has univ 2 (fun x => (x^3-4)/(x^2+1)) (4/5) := by
  have t := inputLim univ 2
  have p : Has univ 2 (fun x => x^2+1) 5 := by convert (t.pow 2).add_const 1 using 2; norm_num
  have q : Has univ 2 (fun x => x^3-4) 4 := by convert (t.pow 3).sub_const 4 using 2; norm_num
  exact ⟨p,q.div p (by norm_num)⟩

theorem p119_l52 : Has univ 2 (fun x => 3*x-6) 0 ∧ (3:ℝ)*2-6 = 0 ∧
    ∀ x : ℝ, x ≠ 2 → (x^2-4)/(3*x-6) = (x+2)/3 := by
  refine ⟨?_,by norm_num,fun x hx => ?_⟩
  · convert ((inputLim univ 2).const_mul 3).sub_const 6 using 2
    norm_num
  · have e : 3*x-6 ≠ 0 := by intro h; apply hx; linarith
    rw [div_eq_div_iff e (by norm_num)]
    ring

theorem example_4_2_5_d : Has {2}ᶜ 2 (fun x => (x^2-4)/(3*x-6)) (4/3) := by
  have t : Has {2}ᶜ 2 (fun x => (x+2)/3) (4/3) := by
    convert ((inputLim {2}ᶜ 2).add_const 2).div_const 3 using 2
    norm_num
  exact t.congr' ((inputs _ _).mono fun x hx => (p119_l52.2.2 x hx.2).symm)

theorem p119_l91 : ¬ definition_4_2_1 {0}ᶜ 0 (fun x => 1/x) := by
  rintro ⟨δ,hd,M,_,B⟩
  obtain ⟨n,hn,hδ,hM⟩ := ((eventually_ge_atTop 1).and
    ((reciprocalPath.1.eventually (gt_mem_nhds hd)).and
      (example_3_6_2_a.eventually (eventually_gt_atTop M)))).exists
  have hx : 0 < reciprocal n := (reciprocalPath.2 n hn).1
  have k := B (reciprocal n) hx.ne' (by rwa [sub_zero,abs_of_pos hx])
  dsimp only at k
  rw [p114_l51.2,abs_of_nonneg (Nat.cast_nonneg _)] at k
  exact not_lt_of_ge k hM

theorem example_4_2_5_e : NoLimit {0}ᶜ 0 (fun x => 1/x) := by
  rintro ⟨L,p⟩
  exact p119_l91 (theorem_4_2_2 (accumMono (rightAccum le_rfl) (fun _ h => ne_of_gt h)) p)

theorem example_4_2_5_f (p : Polynomial ℝ) (c : ℝ) :
    Has univ c (fun x => p.eval x) (p.eval c) := p.continuousWithinAt

theorem p120_l25 (q : Polynomial ℝ) (e : q.eval c ≠ 0) : {x | q.eval x = 0}.Finite :=
  Polynomial.finite_setOf_isRoot (p := q) (by rintro rfl; simp at e)

theorem example_4_2_5_g (p q : Polynomial ℝ) (e : q.eval c ≠ 0) :
    Accum {x | q.eval x ≠ 0} c ∧
    Has {x | q.eval x ≠ 0} c (fun x => p.eval x / q.eval x) (p.eval c / q.eval c) := by
  have o : IsOpen {x | q.eval x ≠ 0} := isOpen_ne_fun q.continuous continuous_const
  refine ⟨?_,p.continuousWithinAt.tendsto.div q.continuousWithinAt.tendsto e⟩
  apply accPt_principal_iff_nhdsWithin.mpr
  change (approach _ c).NeBot
  rw [localApproach (o.mem_nhds e)]
  infer_instance

theorem theorem_4_2_6 (hc : Accum A c) (p : Has A c f L)
    (B : ∀ x ∈ A, x ≠ c → a ≤ f x ∧ f x ≤ b) : a ≤ L ∧ L ≤ b := by
  haveI : (approach A c).NeBot := accPt_principal_iff_nhdsWithin.mp hc
  exact isClosed_Icc.mem_of_tendsto p ((inputs A c).mono fun x hx => B x hx.1 hx.2)

theorem theorem_4_2_7 (_hc : Accum A c) (p : Has A c f L) (q : Has A c h L)
    (B : ∀ x ∈ A, x ≠ c → f x ≤ g x ∧ g x ≤ h x) : Has A c g L :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' p q
    ((inputs A c).mono fun x hx => (B x hx.1 hx.2).1)
    ((inputs A c).mono fun x hx => (B x hx.1 hx.2).2)

theorem theorem_4_2_9 (_hc : Accum A c) (t : Has A c f L) :
    (0 < L → ∃ δ > 0, ∀ x ∈ A, x ≠ c → |x-c| < δ → 0 < L/2 ∧ L/2 < f x) ∧
    (L < 0 → ∃ δ > 0, ∀ x ∈ A, x ≠ c → |x-c| < δ → f x < L/2 ∧ L/2 < 0) := by
  constructor
  · intro h
    obtain ⟨δ,hd,H⟩ := radius.mp t _ (half_pos h)
    exact ⟨δ,hd,fun x hx hn e => ⟨half_pos h,by linarith [(abs_lt.mp (H x hx hn e)).1]⟩⟩
  · intro h
    obtain ⟨δ,hd,H⟩ := radius.mp t _ (half_pos (neg_pos.mpr h))
    exact ⟨δ,hd,fun x hx hn e => ⟨by linarith [(abs_lt.mp (H x hx hn e)).2],by linarith⟩⟩

abbrev BoundedNear := @definition_4_2_1
abbrev LimitBoundsLocally := @theorem_4_2_2
abbrev PointwiseArithmetic := @definition_4_2_3
abbrev LimitArithmetic := @theorem_4_2_4_a
abbrev DenominatorAloneInsufficient := @theorem_4_2_4_b_counterexample
abbrev QuotientLaw := @theorem_4_2_4_b_corrected
abbrev VanishingDenominator := @p118_l28
abbrev FiniteArithmetic := @p118_l40
abbrev PowerLaw := @p118_l54
abbrev AlgebraicSquareReciprocal := @example_4_2_5_a
abbrev ProductTwenty := @example_4_2_5_b
abbrev AlgebraicFourFifths := @example_4_2_5_c
abbrev LinearFactorCancellation := @p119_l52
abbrev RemovableAtTwo := @example_4_2_5_d
abbrev LocallyUnboundedReciprocal := @p119_l91
abbrev NoReciprocalLimit := @example_4_2_5_e
abbrev PolynomialSubstitution := @example_4_2_5_f
abbrev FiniteRealZeros := @p120_l25
abbrev RationalSubstitution := @example_4_2_5_g
abbrev PreserveClosedBounds := @theorem_4_2_6
abbrev FunctionSqueeze := @theorem_4_2_7
abbrev EventualStrictSign := @theorem_4_2_9

end
end Bartle.RealAnalysis.Chapter04
