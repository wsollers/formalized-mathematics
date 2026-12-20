import Wilansky.TopologyForAnalysis.Chapter09.Completion

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter09
open Set Topology

private def tiers := {p : ℤ × ℝ | p.2 = 0 → 0 ≤ p.1}
private def tip : tiers := ⟨(0,0), fun _ => le_rfl⟩
private def raise (p : tiers) : tiers :=
  ⟨(p.val.1 + 1, p.val.2), fun zero => by
    have nonnegative := p.property zero
    omega⟩

theorem problem_9_2_201 : Isometry raise ∧ range raise = {tip}ᶜ ∧ ¬ IsOpen {tip} := by
  refine ⟨Isometry.of_dist_eq ?_, ?_, ?_⟩
  · intro p q
    change dist (p.val.1 + 1, p.val.2) (q.val.1 + 1, q.val.2) = dist p.val q.val
    rw [Prod.dist_eq, Prod.dist_eq, dist_add_right]
  · ext p
    constructor
    · rintro ⟨q, rfl⟩ same
      have zero : q.val.2 = 0 := congrArg (fun p : tiers => p.val.2) (show raise q = tip from same)
      have level : q.val.1 + 1 = 0 := congrArg (fun p : tiers => p.val.1) (show raise q = tip from same)
      have nonnegative := q.property zero
      omega
    · intro different
      have allowed (zero : p.val.2 = 0) : 0 ≤ p.val.1 - 1 := by
        have nonnegative := p.property zero
        have nonzero : p.val.1 ≠ 0 := fun same => different (Subtype.ext (Prod.ext same zero))
        omega
      exact ⟨⟨(p.val.1-1, p.val.2), allowed⟩, Subtype.ext (Prod.ext (sub_add_cancel _ _) rfl)⟩
  · let line : ℝ → tiers := fun t => ⟨(0,t), fun _ => le_rfl⟩
    have regular : Continuous line := (continuous_const.prodMk continuous_id).subtype_mk _
    intro isolated
    apply not_isOpen_singleton (0:ℝ)
    have pre : line ⁻¹' {tip} = {0} := by ext; simp [line, tip]
    rw [← pre]
    exact isolated.preimage regular
abbrev IsometricDeletionOfNonisolatedPoint := problem_9_2_201

private theorem infiniteMetricRemainder {M Y : Type*} [MetricSpace M] [MetricSpace Y]
    {p : M} {shift : M → M} (preserves : Isometry shift) (missing : range shift = {p}ᶜ)
    (crowded : ¬ IsOpen {p}) {e : M → Y} (completion : MetricCompletion e) :
    (range e)ᶜ.Infinite := by
  have dense : DenseRange shift := by
    rw [DenseRange, missing]
    exact dense_compl_singleton_iff_not_open.mpr crowded
  have second : MetricCompletion (e ∘ shift) :=
    ⟨completion.1, ⟨completion.2.1.1.comp preserves.injective, completion.2.1.2.comp preserves⟩,
      completion.2.2.comp dense completion.2.1.2.continuous⟩
  obtain ⟨extension, agrees⟩ := theorem_9_2_1 completion second
  have lifts (x : M) : extension (e x) = e (shift x) := congrFun agrees x
  have stays (y : Y) (outside : y ∉ range (e ∘ shift)) : extension.symm y ∉ range e := by
    rintro ⟨x, equal⟩
    exact outside ⟨x, (lifts x).symm.trans ((congrArg extension equal).trans
      (extension.apply_symm_apply y))⟩
  let R := (range e)ᶜ
  let back : R → R := fun y => ⟨extension.symm y.val,
    stays _ fun ⟨x, equal⟩ => y.property ⟨shift x, equal⟩⟩
  have one : Function.Injective back :=
    fun _ _ same => Subtype.ext (extension.symm.injective (congrArg Subtype.val same))
  have newPoint : e p ∉ range (e ∘ shift) := by
    rintro ⟨x, equal⟩
    have inRange : p ∈ range shift := ⟨x, completion.2.1.1 equal⟩
    rw [missing] at inRange
    exact inRange rfl
  intro finite
  haveI : Finite (↥R) := finite.to_subtype
  obtain ⟨y, equal⟩ := (Finite.surjective_of_injective one) ⟨_, stays _ newPoint⟩
  exact y.property ⟨p, (extension.symm.injective (congrArg Subtype.val equal)).symm⟩

theorem problem_9_2_201_remainder {M Y : Type*} [MetricSpace M] [PseudoMetricSpace Y]
    {p : M} {shift : M → M} (preserves : Isometry shift) (missing : range shift = {p}ᶜ)
    (crowded : ¬ IsOpen {p}) {e : M → Y} (completion : Completes e) :
    (range e)ᶜ.Infinite := by
  haveI := completion.1
  let q := (SeparationQuotient.mk : Y → SeparationQuotient Y)
  have quotient : Isometry q := isometry_iff_dist_eq.mpr SeparationQuotient.dist_mk
  have copy := quotient.comp completion.2.1.2
  have model : MetricCompletion (q ∘ e) :=
    ⟨example_9_1_5, ⟨copy.injective, copy⟩,
      SeparationQuotient.surjective_mk.denseRange.comp completion.2.2 quotient.continuous⟩
  intro finite
  apply infiniteMetricRemainder preserves missing crowded model
  apply (finite.image q).subset
  intro z outside
  obtain ⟨y, rfl⟩ := SeparationQuotient.surjective_mk z
  exact ⟨y, fun ⟨x, hit⟩ => outside ⟨x, congrArg q hit⟩, rfl⟩
abbrev SelfDeletionForcesInfiniteCompletionRemainder := @problem_9_2_201_remainder

end Wilansky.TopologyForAnalysis.Chapter09
