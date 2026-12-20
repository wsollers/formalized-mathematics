import Lebl.TastyBitsOfSeveralComplexVariables.Chapter04.Hyperplanes
import Lebl.TastyBitsOfSeveralComplexVariables.Chapter04.Divisors

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter04
open Chapter01 Chapter02 Function Set Filter
open scoped ContDiff Topology
variable {n p q : ℕ} {U : Set (Space n)} {D : Set (Space (n+1))}

lemma coordinate_equation (c : ℂ) :
    ReducedEquation D {x | x 0 = c} (fun x => x 0 - c) := by
  refine ⟨by fun_prop,fun _ _ => sub_eq_zero,fun x _ _ e => ?_⟩
  have h := (hasFDerivAt_apply (𝕜 := ℂ) (0 : Fin (n+1)) x).sub_const c
  rw [h.fderiv] at e
  have z := DFunLike.congr_fun e (fun _ => (1:ℂ))
  simp at z

-- Eliminate one coordinate at a time. The residue of the resulting identity
-- vanishes on the whole slice, so division recovers the omitted coefficient.
theorem p149_l27 (o : IsOpen U)
    (van : ∀ j, 1 ≤ j → j < n → Subsingleton (Dolbeault o 0 j))
    {a : Space n} (na : a ∉ U) :
    ∃ f : Fin n → Space n → ℂ, (∀ i, DifferentiableOn ℂ (f i) U) ∧
      ∀ z ∈ U, ∑ i, (z i - a i) * f i z = 1 := by
  induction n with
  | zero =>
    exact ⟨fun i => Fin.elim0 i,fun i => Fin.elim0 i,fun z hz =>
      (na ((Subsingleton.elim z a) ▸ hz)).elim⟩
  | succ n ih =>
    by_cases hn : n = 0
    · subst n
      have ne (z) (hz : z ∈ U) : z 0 - a 0 ≠ 0 := by
        intro h
        have e : z = a := by funext i; fin_cases i; exact sub_eq_zero.mp h
        exact na (e ▸ hz)
      exact ⟨fun _ z => (z 0 - a 0)⁻¹,fun _ => DifferentiableOn.inv (by fun_prop) ne,
        fun z hz => by simp [Fin.sum_univ_one,ne z hz]⟩
    have v := corollary_4_5_5_coordinate o (a 0) (fun j l k => van j l (by omega))
    obtain ⟨g,d,e⟩ := ih (face_open o (a 0)) v (a := drop a) (by
      rw [mem_preimage,face_drop]; exact na)
    choose G t eq using fun i => p148_l03 o (a 0) (van 1 le_rfl (by omega)) (d i)
    let R (z : Space (n+1)) := ∑ i : Fin n, (z i.succ - a i.succ) * G i z
    have dR : DifferentiableOn ℂ R U :=
      DifferentiableOn.fun_sum fun i _ => DifferentiableOn.mul (by fun_prop) (t i)
    have zero (z) (hz : z ∈ U) (m : z ∈ {z : Space (n+1) | z 0 = a 0}) :
        (1:ℂ) - R z = 0 := by
      have b : face (a 0) (drop z) = z := by rw [← show z 0 = a 0 from m,face_drop]
      have h : drop z ∈ face (a 0) ⁻¹' U := by rw [mem_preimage,b]; exact hz
      refine sub_eq_zero.mpr ((e _ h).symm.trans ?_)
      apply Finset.sum_congr rfl
      intro i _
      rw [← eq i h,comp_apply,b]
      rfl
    obtain ⟨F,r,l⟩ := divide_reduced o ((differentiableOn_const _).sub dR) zero (coordinate_equation _)
    refine ⟨Fin.cons F G,?_,fun z hz => ?_⟩
    · intro i; cases i using Fin.cases <;> simp [r,t]
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero,Fin.cons_succ]
    exact (eq_sub_iff_add_eq.mp (l hz).symm)
abbrev CoordinateBezoutAtMissingPoint := @p149_l27

theorem theorem_4_5_6 (u : Chapter00.p006_l08 U)
    (h : ∀ j, 1 ≤ j → j < n → Subsingleton (Dolbeault u.1 0 j)) :
    definition_2_1_1 U := by
  refine ⟨u,fun W V a x hx => ?_⟩
  by_contra no
  obtain ⟨f,d,t⟩ := p149_l27 u.1 h no
  obtain ⟨v,⟨y,hy⟩,s,w,r⟩ := a
  choose F b e using fun i => r _ (d i)
  have id : EqOn (fun z => ∑ i, (z i - x i) * F i z) (fun _ => 1) W := by
    apply p025_l23 w (of_joint w.1 (DifferentiableOn.fun_sum fun i _ =>
      DifferentiableOn.mul (by fun_prop) (b i))) (of_joint w.1 (differentiableOn_const _)) (s hy).2
    filter_upwards [v.mem_nhds hy] with z hz
    simpa only [Pi.mul_apply,fun i => e i hz] using t z (s hz).1
  simpa using id hx
abbrev IntermediateVanishingForcesHolomorphy := @theorem_4_5_6

abbrev theorem_4_4_2_reverse := @theorem_4_5_6
abbrev VanishingImpliesDomainOfHolomorphy := @theorem_4_4_2_reverse

theorem remark_4_5_8_hulls (u : Chapter00.p006_l08 U) (proper : U ≠ univ) :
    (definition_2_1_1 U ↔ p098_l96 U) ∧
    (definition_2_1_1 U ↔ p100_l07 U) ∧
    (definition_2_1_1 U → p092_l09 U) ∧
    (p150_l24 U → definition_2_1_1 U) := by
  obtain ⟨a,b⟩ := theorem_2_6_3 u proper
  exact ⟨a.trans b,a,fun h => exercise_2_6_1 ((a.trans b).mp h),theorem_4_5_7 u⟩
abbrev HullCriteriaAndLineImplication := @remark_4_5_8_hulls

theorem p146_l14 (A : AffineChart p n) (o : IsOpen U) {f : Space p → ℂ}
    (h : ContDiffOn ℝ ∞ f (place A ⁻¹' U)) :
    ∃ F : Space n → ℂ, ContDiffOn ℝ ∞ F U ∧ EqOn (F ∘ place A) f (place A ⁻¹' U) := by
  have d : ContDiff ℝ ∞ (read A) := (A.proj.restrictScalars ℝ).contDiff.comp (contDiff_id.sub contDiff_const)
  let V := U ∩ read A ⁻¹' (place A ⁻¹' U)
  let W := U ∩ {x | place A (read A x) ≠ x}
  have v : IsOpen V := o.inter ((p149_l03 A o).preimage d.continuous)
  have w : IsOpen W := o.inter (isOpen_ne_fun ((place_diff A).continuous.comp d.continuous)
    continuous_id)
  have e : U = V ∪ W := by
    refine Subset.antisymm (fun x hx => ?_) (union_subset inter_subset_left inter_subset_left)
    by_cases q : place A (read A x) = x
    · exact Or.inl ⟨hx,by rw [mem_preimage,mem_preimage,q]; exact hx⟩
    exact Or.inr ⟨hx,q⟩
  have t : ContDiffOn ℝ ∞ (f ∘ read A) V := h.comp d.contDiffOn fun _ hx => hx.2
  classical
  let F := V.indicator (fun x => f (read A x))
  obtain ⟨u,eu,du,_⟩ := v.exists_contDiff_support_eq (n := ⊤)
  obtain ⟨g,eg,dg,_⟩ := w.exists_contDiff_support_eq (n := ⊤)
  let χ (x : Space n) := (u x)^2 / ((u x)^2 + (g x)^2)
  have nz (x) (hx : x ∈ U) : (u x)^2 + (g x)^2 ≠ 0 := by
    rw [e] at hx
    rcases hx with m|m
    · have ne : u x ≠ 0 := show x ∈ support u by rwa [eu]
      positivity
    have ne : g x ≠ 0 := show x ∈ support g by rwa [eg]
    positivity
  let β : ContDiffBump (1:ℝ) := ⟨1/4,1/2,by norm_num,by norm_num⟩
  have p : ContDiffOn ℝ ∞ χ U :=
    (du.contDiffOn.pow 2).div ((du.contDiffOn.pow 2).add (dg.contDiffOn.pow 2)) nz
  refine ⟨fun x => (β (χ x) : ℂ) * F x,fun x hx => ?_,fun x hx => ?_⟩
  · by_cases m : x ∈ V
    · have D : ContDiffOn ℝ ∞ F V := t.congr fun _ h => indicator_of_mem h _
      exact ((Complex.ofRealCLM.contDiff.comp β.contDiff).comp_contDiffOn p x hx).mul
        ((D.contDiffAt (v.mem_nhds m)).contDiffWithinAt)
    have z : u x = 0 := not_not.mp (show x ∉ support u by rwa [eu])
    have y : 1/2 < dist (χ x) 1 := by norm_num [χ,z]
    apply ContDiffAt.contDiffWithinAt
    apply (contDiffAt_const (c := (0:ℂ))).congr_of_eventuallyEq
    filter_upwards [((p.continuousOn.continuousAt (o.mem_nhds hx)).dist
      continuousAt_const).eventually (lt_mem_nhds y)] with a ha
    simp [β.zero_of_le_dist ha.le]
  have m : place A x ∈ V := ⟨hx,by rw [mem_preimage,read_place A x]; exact hx⟩
  have a : u (place A x) ≠ 0 := show place A x ∈ support u by rwa [eu]
  have b : g (place A x) = 0 := by
    by_contra n
    have k : place A x ∈ W := by rw [← eg]; exact n
    exact k.2 (by rw [read_place A x])
  have one : χ (place A x) = 1 := by simp [χ,b,a]
  simp [F,indicator_of_mem m,one,read_place A x,β.one_of_mem_closedBall (Metric.mem_closedBall_self β.rIn_pos.le)]
abbrev SmoothAffineExtension := @p146_l14

end Lebl.TastyBitsOfSeveralComplexVariables.Chapter04
