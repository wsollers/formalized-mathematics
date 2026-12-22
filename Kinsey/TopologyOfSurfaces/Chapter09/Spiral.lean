import Kinsey.TopologyOfSurfaces.Chapter09.Loops
import Kinsey.TopologyOfSurfaces.Chapter01.Logarithms
import Mathlib.Analysis.SpecificLimits.Basic

namespace Kinsey.TopologyOfSurfaces.Chapter09
open Set Real Filter unitInterval Chapter03
open scoped Topology
noncomputable section

lemma circle_nontrivial : ¬ Subsingleton (definition_9_13 (1 : Circle)) := by
  intro h
  letI := h
  letI : LocallyPathConnectedSpace Circle := figure_3_7.2.locallyPathConnectedSpace
  letI : PathConnectedSpace Circle :=
    figure_3_7.2.surjective.pathConnectedSpace figure_3_7.2.continuous
  have hs : SimplyConnectedSpace Circle := by
    apply simply_connected_iff_loops_nullhomotopic.mpr
    refine ⟨inferInstance,fun x p => ((p201_l08 x).2 _ _).1 ?_⟩
    exact (theorem_9_15_corrected x 1).injective (Subsingleton.elim _ _)
  obtain ⟨L,hL⟩ := @Chapter01.lift_log Circle _ hs inferInstance 1 (fun z => (z : ℂ))
    continuous_subtype_val Circle.coe_ne_zero
  exact Chapter01.no_power_log 1 one_ne_zero L L.continuous (fun z => by simpa using hL z)

namespace Spiral

def trace (r : ℝ) : ℝ × Circle := (r,Circle.exp r⁻¹)
def locus := trace '' Ioi 0 ∪ ({0} ×ˢ (univ : Set Circle))
abbrev Space := ↥locus

def start : Space := ⟨trace 1,Or.inl ⟨1,mem_Ioi.mpr zero_lt_one,rfl⟩⟩
def rim : C(Circle,Space) :=
  ⟨fun z => ⟨(0,z),Or.inr ⟨rfl,trivial⟩⟩,by fun_prop⟩
def angle : C(Space,Circle) := ⟨fun p => p.val.2,continuous_subtype_val.snd⟩

lemma connected : ConnectedSpace Space := by
  have hc : ContinuousOn trace (Ioi 0) :=
    continuousOn_id.prodMk (Circle.exp.continuous.comp_continuousOn
      (continuousOn_id.inv₀ fun r hr => (show (0 : ℝ) < r from hr).ne'))
  have h := isConnected_Ioi.image trace hc
  have limit : ((0,1) : ℝ × Circle) ∈ closure (trace '' Ioi 0) := by
    let a (n : ℕ) : ℝ := (1/((n:ℝ)+1))/(2*π)
    have ha : Tendsto a atTop (𝓝 0) := by
      simpa only [zero_div] using
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).div_const (2*π)
    apply mem_closure_of_tendsto (ha.prodMk_nhds (tendsto_const_nhds (x := (1 : Circle))))
    filter_upwards with n
    refine ⟨a n,show 0 < a n by unfold a; positivity,Prod.ext rfl ?_⟩
    change Circle.exp (a n)⁻¹ = 1
    have e : (a n)⁻¹ = 2 * π * ((↑(n : ℤ) : ℝ) + 1) := by
      unfold a
      push_cast
      simp [div_eq_mul_inv]
    rw [e]
    simpa using Circle.exp_two_pi_mul_int ((n : ℤ) + 1)
  have left := h.subset_closure (subset_insert (0,1) _) (insert_subset limit subset_closure)
  have both := left.union (show (insert (0,1) (trace '' Ioi 0) ∩
    ({0} ×ˢ (univ : Set Circle))).Nonempty from ⟨(0,1),mem_insert _ _,rfl,trivial⟩)
    (isConnected_singleton.prod isConnected_univ)
  have e : insert (0,1) (trace '' Ioi 0) ∪ ({0} ×ˢ (univ : Set Circle)) = locus := by
    rw [insert_union]
    exact insert_eq_of_mem (show (0,1) ∈ locus from Or.inr ⟨rfl,trivial⟩)
  exact isConnected_iff_connectedSpace.mp (e ▸ both)

/-- At a first attempted escape, a continuous angular lift would have to
disagree with the spiral by exactly half a turn. -/
lemma stays (p : BasedLoop start) (s : I) : 0 < (p s).val.1 := by
  let ρ (t : I) := (p t).val.1
  have hc : Continuous ρ := (continuous_subtype_val.comp p.continuous).fst
  let z := angle.comp p.toContinuousMap
  have hz : z 0 = Circle.exp 1 := by
    change (p 0).val.2 = _
    rw [p.source]; simp [start,trace]
  obtain ⟨u,hu,h₀⟩ := Circle.isCoveringMap_exp.exists_path_lifts z 1 hz
  by_contra hn
  have hzero : ρ s = 0 := by
    rcases (p s).property with ⟨r,hr,e⟩ | h
    · exact (hn (by rw [← e]; exact hr)).elim
    · exact h.1
  have hstart : ρ 0 = 1 := by unfold ρ; rw [p.source]; rfl
  have hF : Continuous (fun t => ρ t * (u t + π)) :=
    hc.mul (u.continuous.add continuous_const)
  obtain ⟨t,ht⟩ := intermediate_value_univ s 0 hF
    (show (1 : ℝ) ∈ Icc (ρ s * (u s + π)) (ρ 0 * (u 0 + π)) by
      rw [hzero,hstart,h₀]; constructor <;> linarith [Real.pi_pos])
  change ρ t * (u t + π) = 1 at ht
  have hnz : ρ t ≠ 0 := left_ne_zero_of_mul_eq_one ht
  have he : Circle.exp (ρ t)⁻¹ = z t := by
    change Circle.exp (p t).val.1⁻¹ = (p t).val.2
    rcases (p t).property with ⟨r,_,e⟩ | h
    · rw [← e]; rfl
    · exact (hnz h.1).elim
  have ep : Circle.exp π = -1 := by
    have e := p057_l18.2.2.1
    unfold Wrap p057_l14 at e
    rwa [show 2*π*(1/2) = π by ring] at e
  rw [show (ρ t)⁻¹ = u t + π from inv_eq_of_mul_eq_one_right ht,
    Circle.exp_add,ep,mul_neg_one,show Circle.exp (u t) = z t from congrFun hu t] at he
  exact (z t).neg_ne_self he

private def along : C(↥(Ioi (0 : ℝ)),Space) :=
  ⟨fun r => ⟨trace r,Or.inl ⟨r,r.property,rfl⟩⟩,by
    apply Continuous.subtype_mk
    exact continuous_subtype_val.prodMk (Circle.exp.continuous.comp
      (continuous_subtype_val.inv₀ fun r => (show 0 < r.val from r.property).ne'))⟩

lemma trivial_start : Subsingleton (definition_9_13 start) := by
  have a := (p201_l08 start).1
  constructor
  intro x y
  obtain ⟨p,rfl⟩ := a x
  obtain ⟨q,rfl⟩ := a y
  apply ((p201_l08 start).2 _ _).2
  let o : ↥(Ioi (0 : ℝ)) := ⟨1,mem_Ioi.mpr zero_lt_one⟩
  let back (u : BasedLoop start) : Path o o := {
    toFun := fun t => ⟨(u t).val.1,stays u t⟩
    continuous_toFun := by fun_prop
    source' := Subtype.ext (congrArg (fun x : Space => x.val.1) u.source)
    target' := Subtype.ext (congrArg (fun x : Space => x.val.1) u.target) }
  have e (u : BasedLoop start) : (back u).map along.continuous = u := by
    apply Path.ext
    funext t
    apply Subtype.ext
    change trace (u t).val.1 = (u t).val
    rcases (u t).property with ⟨r,_,hr⟩ | h
    · rw [← hr]; rfl
    · exact ((stays u t).ne' h.1).elim
  letI : ContractibleSpace ↥(Ioi (0 : ℝ)) :=
    (convex_Ioi _).contractibleSpace ⟨o.val,o.property⟩
  have h := (SimplyConnectedSpace.paths_homotopic (back p) (back q)).map along
  rwa [e,e] at h

lemma split : Function.LeftInverse (definition_9_16 angle (rim 1)) (definition_9_16 rim 1) := by
  change ∀ x : definition_9_13 (1 : Circle),
    definition_9_16 angle (rim 1) (definition_9_16 rim 1 x) = x
  intro x
  obtain ⟨p,rfl⟩ := (p201_l08 (1 : Circle)).1 x
  have roundTrip : (p.map rim.continuous).map angle.continuous = p := Path.ext (by rfl)
  exact congrArg (loopClass (x := (1 : Circle))) roundTrip

lemma nontrivial_rim : ¬ Subsingleton (definition_9_13 (rim 1)) := by
  intro h
  letI := h
  exact circle_nontrivial split.injective.subsingleton

end Spiral

theorem theorem_9_15_counterexample :
    T2Space Spiral.Space ∧ ConnectedSpace Spiral.Space ∧
    ¬ Nonempty (definition_9_13 Spiral.start ≃* definition_9_13 (Spiral.rim 1)) := by
  refine ⟨inferInstance,Spiral.connected,?_⟩
  rintro ⟨e⟩
  letI := Spiral.trivial_start
  exact Spiral.nontrivial_rim e.symm.injective.subsingleton
abbrev ConnectedHausdorffWithDifferentLoopGroups := theorem_9_15_counterexample

end
end Kinsey.TopologyOfSurfaces.Chapter09
