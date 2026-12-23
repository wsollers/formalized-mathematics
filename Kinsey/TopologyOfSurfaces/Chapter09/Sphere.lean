import Kinsey.TopologyOfSurfaces.Chapter04.Exploration
import Kinsey.TopologyOfSurfaces.Chapter09.Homotopies
import Kinsey.TopologyOfSurfaces.Chapter06.Balls
import Mathlib.Topology.LocallyConstant.Basic

namespace Kinsey.TopologyOfSurfaces.Chapter09
open Chapter01 Chapter06 Set unitInterval
open scoped ComplexConjugate Topology
noncomputable section

private abbrev Space := ℂ × ℝ
private def dot (x y : Space) := (conj x.1 * y.1).re + x.2 * y.2

private lemma dot_self (x : Globe) : dot x.val x.val = 1 := by
  simpa [dot,Complex.normSq_apply,Complex.mul_re,sq,shell] using x.property

private lemma dot_comm (x y : Space) : dot x y = dot y x := by
  simp [dot,Complex.mul_re]
  ring

private lemma dot_scale (a : ℝ) (x y : Space) :
    dot x (a • y) = a * dot x y := by
  simp [dot,Complex.mul_re,Complex.real_smul]
  ring

private lemma dot_sub (x y z : Space) :
    dot x (y-z) = dot x y - dot x z := by
  simp [dot,mul_sub]
  ring

private def field (f : C(Globe,Globe)) :=
  ∃ v : Globe → Space, Continuous v ∧ ∀ x, dot (f x).val (v x) = 0 ∧ v x ≠ 0

private lemma transport (f g : C(Globe,Globe)) (h : ∀ x, dot (f x).val (g x).val ≠ 0)
    (a : field f) : field g := by
  obtain ⟨v,hv,he⟩ := a
  let c (x : Globe) := dot (g x).val (v x)
  have hc : Continuous c := by unfold c dot; fun_prop
  refine ⟨fun x => v x - c x • (g x).val,by fun_prop,fun x => ⟨?_,?_⟩⟩
  · rw [dot_sub,dot_scale,dot_self,mul_one]
    exact sub_self _
  · intro e
    have hz := (he x).1
    rw [sub_eq_zero.mp e,dot_scale] at hz
    have hzero := (mul_eq_zero.mp hz).resolve_right (h x)
    exact (he x).2 ((sub_eq_zero.mp e).trans (by rw [hzero,zero_smul]))

theorem p195_l05 {f g : C(Globe,Globe)} (H : f.Homotopy g) :
    (∃ v : Globe → Space, Continuous v ∧ ∀ x, dot (f x).val (v x) = 0 ∧ v x ≠ 0) ↔
    (∃ v : Globe → Space, Continuous v ∧ ∀ x, dot (g x).val (v x) = 0 ∧ v x ≠ 0) := by
  letI := Chapter04.exercise_4_4_sphere.1
  have loc : IsLocallyConstant fun t => field (H.curry t) := by
    apply (IsLocallyConstant.iff_eventually_eq _).2
    intro t
    let U := {p : I × Globe | dot (H (t,p.2)).val (H p).val ≠ 0}
    have op : IsOpen U := isOpen_ne_fun (by unfold dot; fun_prop) continuous_const
    have sub : {t} ×ˢ (univ : Set Globe) ⊆ U := by
      rintro ⟨s,x⟩ ⟨hs,_⟩
      change s = t at hs
      subst s
      exact (dot_self _).trans_ne one_ne_zero
    obtain ⟨u,v,hu,_,ht,hv,h⟩ :=
      generalized_tube_lemma isCompact_singleton isCompact_univ op sub
    filter_upwards [hu.mem_nhds (ht (mem_singleton t))] with s hs
    have close (x : Globe) : dot (H (t,x)).val (H (s,x)).val ≠ 0 :=
      h (show (s,x) ∈ u ×ˢ v from ⟨hs,hv (mem_univ _)⟩)
    exact propext ⟨transport _ _ (fun x => by rw [dot_comm]; exact close x),
      transport _ _ close⟩
  change field f ↔ field g
  simpa only [H.curry_zero,H.curry_one] using
    (Iff.of_eq (loc.apply_eq_of_preconnectedSpace 0 1))
abbrev TransportTangentFieldAlongDeformation := @p195_l05

theorem p195_l06 : ¬ DeformationRetract ({equator 1} : Set Globe) := by
  intro h
  obtain ⟨H⟩ := (point_iff _).1 h
  have hc : field (ContinuousMap.const Globe (equator 1)) :=
    ⟨fun _ => (0,1),continuous_const,fun _ => by simp [dot,equator]⟩
  obtain ⟨v,hv,ht⟩ := (p195_l05 H).1 hc
  obtain ⟨x,hx⟩ := p012_l32 v hv (fun x => (ht x).1)
  exact (ht x).2 hx
abbrev SphereCannotShrinkToEquatorialPoint := p195_l06

theorem p195_l07 : ¬ ContractibleSpace Globe := by
  intro hc
  letI := hc
  obtain ⟨x,hx⟩ := id_nullhomotopic Globe
  have path := PathConnectedSpace.somePath (equator 1) x
  exact p195_l06 ((point_iff _).2
    ((show (ContinuousMap.const Globe (equator 1)).Homotopic (ContinuousMap.const _ x)
      from ⟨path.toHomotopyConst⟩).trans hx.symm))
abbrev SphereIsNotContractible := p195_l07

theorem p195_l05_groups :
    ¬ Nonempty (Homology (0 : ℤ →ₗ[ℤ] ℤ) (0 : Null →ₗ[ℤ] ℤ) ≃ₗ[ℤ]
      Homology (0 : Null →ₗ[ℤ] Null) (0 : Null →ₗ[ℤ] Null)) := by
  obtain ⟨a⟩ := example_6_16.1.2
  obtain ⟨b⟩ := p140_l26.1.2
  rintro ⟨e⟩
  let c := (a.symm.trans e).trans b
  exact (one_ne_zero : (1 : ℤ) ≠ 0) (c.injective (Subsingleton.elim _ _))
abbrev SpherePointTopGroupsDiffer := p195_l05_groups

end
end Kinsey.TopologyOfSurfaces.Chapter09
