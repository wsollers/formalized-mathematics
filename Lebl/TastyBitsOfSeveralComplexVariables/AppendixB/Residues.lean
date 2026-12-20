import Lebl.TastyBitsOfSeveralComplexVariables.AppendixB.Laurent

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.AppendixB
open Set Metric Filter Complex Function
open scoped Topology Real Classical
variable {a : ℂ} {U : Set ℂ} {f g : ℂ → ℂ}

lemma residue_of_germ (h : AnalyticAt ℂ g a)
    (e : ∀ᶠ z in 𝓝[≠] a, (z-a) * f z = g z) : Residue f a = g a := by
  obtain ⟨r,p,s⟩ := Metric.mem_nhds_iff.mp
    (h.eventually_analyticAt.and (eventually_nhdsWithin_iff.mp e))
  have d : DifferentiableOn ℂ g (ball a r) := fun _ hz =>
    (s hz).1.differentiableAt.differentiableWithinAt
  have t : ∀ᶠ ρ in 𝓝[>] (0:ℝ), (∮ z in C(a,ρ), f z) = period * g a := by
    filter_upwards [Ioo_mem_nhdsGT p] with ρ hρ
    let A := ringPath a hρ.1
    have b : A.K ⊆ ball a r \ {a} := by unfold A; rw [ring_trace]; exact circle_subset hρ.1 hρ.2
    have q := p205_l40 A isOpen_ball (b.trans sdiff_subset)
      (fun _ hz => A.index_ball (b.trans sdiff_subset) hz) d a (fun ha => (b ha).2 rfl)
    have l : A.J (fun z => g z / (z-a)) = A.J f := by
      apply A.congr ((d.continuousOn.mono (b.trans sdiff_subset)).div
        (continuousOn_id.sub continuousOn_const) (fun _ m => sub_ne_zero.mpr (b m).2))
      intro z hz
      change g z / (z-a) = f z
      rw [← (s (b hz).1).2 (b hz).2,mul_div_cancel_left₀ _ (sub_ne_zero.mpr (b hz).2)]
    rw [l,show A.index a = 1 from ring_index_in a hρ.1 (mem_ball_self hρ.1),one_mul] at q
    rw [← ring_integral a hρ.1,q,mul_inv_cancel_left₀ period_ne]
  unfold Residue p211_l29
  rw [(tendsto_const_nhds.congr' (EventuallyEq.symm t)).limUnder_eq,inv_mul_cancel_left₀ period_ne]

theorem p211_l39 (p : PoleOrder f a 1) :
    Tendsto (fun z => (z-a)*f z) (𝓝[≠] a) (𝓝 (Residue f a)) := by
  obtain ⟨_,g,d,_,e⟩ := p
  simp only [pow_one] at e
  rw [residue_of_germ d e]
  exact d.continuousAt.continuousWithinAt.tendsto.congr' (EventuallyEq.symm e)
abbrev SimplePoleLimit := @p211_l39

-- Remove one point from the domain while subtracting its small circle
-- from the cycle. The remaining indices are unchanged.
theorem theorem_B_24 (A : Contour) (o : IsOpen U) (s : A.K ⊆ U)
    (n : ∀ z ∉ U, A.index z = 0) (S : Finset ℂ) (b : ↑S ⊆ U \ A.K)
    (d : DifferentiableOn ℂ f (U \ ↑S)) :
    A.J f = period * ∑ z ∈ S, A.index z * Residue f z := by
  induction S using Finset.induction_on generalizing A U with
  | empty =>
    simp only [Finset.coe_empty,sdiff_empty] at d
    simp [p206_l49 A o s n d]
  | @insert x S hx ih =>
    have h := b (show x ∈ (↑(insert x S) : Set ℂ) by simp)
    have fit : (↑S : Set ℂ) ⊆ U \ A.K := fun _ hz => b (Finset.mem_insert_of_mem hz)
    obtain ⟨r,p,l⟩ := Metric.mem_nhds_iff.mp ((o.sdiff S.finite_toSet.isClosed).mem_nhds
      (show x ∈ U \ (↑S : Set ℂ) from ⟨h.1,hx⟩))
    let B := ringPath x (half_pos p)
    let T := A.difference B (A.index x)
    have c : B.K ⊆ ball x r \ {x} := by unfold B; rw [ring_trace]; exact circle_subset (half_pos p) (half_lt_self p)
    have v (z) (hz : z ∉ ball x r) : T.index z = A.index z := by
      unfold T
      rw [Contour.index_difference,B.index_ball (c.trans sdiff_subset) hz,mul_zero,sub_zero]
    have t : T.K ⊆ U \ {x} := union_subset
      (fun _ hz => ⟨s hz,ne_of_mem_of_not_mem hz h.2⟩)
      (fun _ hz => ⟨(l (c hz).1).1,(c hz).2⟩)
    have q (z) (hz : z ∉ U \ {x}) : T.index z = 0 := by
      by_cases e : z = x
      · subst z
        unfold T
        rw [Contour.index_difference,show B.index x = 1 from ring_index_in _ _ (mem_ball_self (half_pos p)),
          mul_one,sub_self]
      have m : z ∉ U := fun w => hz ⟨w,e⟩
      rw [v z (fun i => m (l i).1),n z m]
    have outside (z) (hz : z ∈ S) : z ∉ ball x r := fun u => (l u).2 hz
    have u : (↑S : Set ℂ) ⊆ (U \ {x}) \ T.K := fun z hz =>
      ⟨⟨(fit hz).1,ne_of_mem_of_not_mem hz (show x ∉ (↑S : Set ℂ) from hx)⟩,
        fun m => m.elim (fit hz).2 (fun y => outside z hz (c y).1)⟩
    have D : DifferentiableOn ℂ f ((U \ {x}) \ (↑S : Set ℂ)) := by
      rw [Finset.coe_insert] at d
      exact d.mono (by intro z hz; exact ⟨hz.1.1,fun i => i.elim hz.1.2 hz.2⟩)
    have y := ih T (o.sdiff isClosed_singleton) t q u D
    have j := p211_l30 p (D.mono (show ball x r \ {x} ⊆ _ from
      fun z hz => ⟨⟨(l hz.1).1,hz.2⟩,(l hz.1).2⟩)) B c
      (ring_index_in _ _ (mem_ball_self (half_pos p)))
    have w : B.J f = period * Residue f x := by rw [j,mul_inv_cancel_left₀ period_ne]
    have eq := Finset.sum_congr (s₁ := S) (s₂ := S) rfl (fun z hz =>
      congrArg (· * Residue f z) (v z (outside z hz)))
    change A.J f - A.index x * B.J f = _ at y
    rw [eq,w] at y
    rw [Finset.sum_insert hx]
    linear_combination y
abbrev ResidueTheorem := @theorem_B_24

theorem p211_l51 (P : RegularPath) (h : PositiveJordanPath P)
    (s : ∀ z, InBoundedComponent P z → z ∈ U) (t : Trace P ⊆ U) :
    (∀ z ∉ U, Winding P z = 0) ∧
    (∀ z ∉ Trace P, Winding P z = 0 ∨ Winding P z = 1) ∧
    ∀ z ∉ Trace P, Winding P z = 1 ↔ InBoundedComponent P z := by
  have e (z) (n : z ∉ Trace P) (b : ¬ InBoundedComponent P z) :=
    p205_l53_exterior P h.1 (a := z) ⟨n,fun m => b ⟨n,m⟩⟩
  refine ⟨fun z hz => e z (mt (@t z) hz) (mt (s z) hz),fun z hz => ?_,
    fun z hz => ⟨fun l => by_contra fun b => zero_ne_one ((e z hz b).symm.trans l),h.2.2 z⟩⟩
  by_cases b : InBoundedComponent P z
  · exact .inr (h.2.2 z b)
  exact .inl (e z hz b)
abbrev JordanIndexHypotheses := @p211_l51

def weighted (f g : ℂ → ℂ) (z : ℂ) := g z * (deriv f z / f z)

-- Multiplicity is signed; the same computation works for negative powers.
private lemma weighted_germ {h : ℂ → ℂ} (m : ℤ) (d : AnalyticAt ℂ g a) (b : g a ≠ 0)
    (e : ∀ᶠ w in 𝓝[≠] a, f w = (w-a)^m * g w) (u : AnalyticAt ℂ h a) :
    ∃ G : ℂ → ℂ, AnalyticAt ℂ G a ∧ G a = m * h a ∧
      ∀ᶠ w in 𝓝[≠] a, (w-a) * weighted f h w = G w := by
  let G (w : ℂ) := h w * ((m:ℂ) + (w-a) * (deriv g w / g w))
  have D : AnalyticAt ℂ G a := u.mul (analyticAt_const.add
    ((analyticAt_id.sub analyticAt_const).mul (d.deriv.div d b)))
  have t : ∀ᶠ w in 𝓝[≠] a, (w-a) * weighted f h w = G w := by
    filter_upwards [self_mem_nhdsWithin,(eventually_eventually_nhds.mpr
      (eventually_nhdsWithin_iff.mp e)).filter_mono nhdsWithin_le_nhds,
      (d.continuousAt.eventually_ne b).filter_mono nhdsWithin_le_nhds,
      d.eventually_analyticAt.filter_mono nhdsWithin_le_nhds] with w hw v n dw
    have eq : f =ᶠ[𝓝 w] fun z => (z-a)^m * g z := by
      filter_upwards [v,isOpen_compl_singleton.mem_nhds hw] with z hz t using hz t
    have ne : w-a ≠ 0 := sub_ne_zero.mpr hw
    have j := ((hasDerivAt_zpow m (w-a) (.inl ne)).comp w
      ((hasDerivAt_id' w).sub_const a)).mul dw.differentiableAt.hasDerivAt
    unfold weighted G
    rw [eq.deriv_eq,eq.self_of_nhds,show deriv (fun z => (z-a)^m * g z) w = _ from j.deriv,
      zpow_sub₀ ne,zpow_one]
    simp only [comp_apply]
    field_simp [zpow_ne_zero m ne]
    <;> ring
  exact ⟨G,D,by simp [G,mul_comm],t⟩

theorem p212_l34 {h : ℂ → ℂ} (m : ℤ) (d : AnalyticAt ℂ g a) (b : g a ≠ 0)
    (e : ∀ᶠ w in 𝓝[≠] a, f w = (w-a)^m * g w) (u : AnalyticAt ℂ h a) :
    Residue (weighted f h) a = m * h a := by
  obtain ⟨_,D,v,t⟩ := weighted_germ m d b e u
  exact (residue_of_germ D t).trans v
abbrev SignedWeightedResidue := @p212_l34

theorem p212_l36_corrected {h : ℂ → ℂ} {m : ℤ} (n : m ≠ 0)
    (d : AnalyticAt ℂ g a) (b : g a ≠ 0)
    (e : ∀ᶠ w in 𝓝[≠] a, f w = (w-a)^m * g w) (u : AnalyticAt ℂ h a) (v : h a ≠ 0) :
    PoleOrder (weighted f h) a 1 := by
  obtain ⟨G,D,l,t⟩ := weighted_germ m d b e u
  exact ⟨one_pos,G,D,l.symm ▸ mul_ne_zero (Int.cast_ne_zero.mpr n) v,
    by simpa only [pow_one] using t⟩
abbrev SimplePoleWithNonzeroWeight := @p212_l36_corrected

private lemma zero_weight (f : ℂ → ℂ) (a : ℂ) :
    Removable univ (weighted f (fun _ => 0)) a ∧ ¬ Pole (weighted f (fun _ => 0)) a := by
  refine ⟨⟨fun _ => 0,differentiableOn_const 0,fun _ _ => by simp [weighted]⟩,fun p => ?_⟩
  obtain ⟨z,hz⟩ := (p.eventually (Bornology.eventually_ne_cobounded 0)).exists
  exact hz (by simp [weighted])

theorem p212_l36_counterexample :
    analyticOrderAt (id : ℂ → ℂ) 0 = 1 ∧ PoleOrder (fun z : ℂ => z⁻¹) 0 1 ∧
    Differentiable ℂ (fun _ : ℂ => (0:ℂ)) ∧
    ¬ Pole (weighted id (fun _ => 0)) 0 ∧ ¬ Pole (weighted (fun z => z⁻¹) (fun _ => 0)) 0 := by
  have t : analyticOrderAt (id : ℂ → ℂ) 0 = 1 :=
    analyticAt_id.analyticOrderAt_eq_one_of_zero_deriv_ne_zero rfl (by simp)
  exact ⟨t,(p210_l27 analyticAt_id (k := 1) one_pos (by simpa using t)).2,
    differentiable_const _,(zero_weight _ _).2,(zero_weight _ _).2⟩
abbrev VanishingWeightCancelsPole := p212_l36_counterexample

end Lebl.TastyBitsOfSeveralComplexVariables.AppendixB
