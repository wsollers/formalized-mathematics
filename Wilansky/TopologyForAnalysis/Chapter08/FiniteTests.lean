import Wilansky.TopologyForAnalysis.Chapter08.Retracts
import Wilansky.TopologyForAnalysis.Chapter08.Boundedness
import Wilansky.TopologyForAnalysis.Chapter08.DistanceProfiles
import Wilansky.TopologyForAnalysis.Chapter06.DiskMaps
import Wilansky.TopologyForAnalysis.Chapter06.SorgenfreyPlane

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter08
open Set Topology TopologicalSpace Chapter02 Chapter04 Chapter05 Chapter06 Cardinal
open scoped Cardinal BoundedContinuousFunction
universe u
variable {X : Type u} [TopologicalSpace X]

theorem p175_l27 {D : Set X} (finite : D.Finite)
    (separate : ∀ x y : X, x ≠ y → CompletelySeparated {x} {y}) (x : D) :
    ∃ f : C(X,ℝ), f x.val = 1 ∧ ∀ y : D, y ≠ x → f y.val = 0 := by
  classical
  letI := finite.fintype
  let others := Finset.univ.erase x
  have factors (y : D) : ∃ g : C(X,ℝ), g x = 1 ∧ (y ≠ x → g y = 0) := by
    by_cases same : y = x
    · exact ⟨ContinuousMap.const _ 1,rfl,fun different => (different same).elim⟩
    obtain ⟨g,zero,one,_⟩ := separate y x (fun equal => same (Subtype.ext equal))
    exact ⟨g,one rfl,fun _ => zero rfl⟩
  choose g one zero using factors
  refine ⟨⟨fun z => ∏ y ∈ others, g y z,by fun_prop⟩,?_,?_⟩
  · exact Finset.prod_eq_one fun y _ => one y
  · intro y different
    exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨different,Finset.mem_univ y⟩)
      (zero y different)
abbrev FiniteInterpolationCoordinates := @p175_l27

theorem problem_8_5_7 [T1Space X] :
    (∀ D : Set X, D.Finite → CEmbedded (Subtype.val : D → X)) ↔
      ∀ x y : X, x ≠ y → CompletelySeparated {x} {y} := by
  classical
  constructor
  · intro extend x y different
    let D := ({x,y} : Set X)
    have finite : D.Finite := (finite_singleton _).insert _
    haveI : DiscreteTopology D := isDiscrete_iff_discreteTopology.mp finite.isDiscrete
    let test : C(D,ℝ) := ⟨fun z => if z.val = x then 0 else 1,continuous_of_discreteTopology⟩
    obtain ⟨F,agrees⟩ := extend D finite test
    let g : C(X,ℝ) := ⟨fun z => max 0 (min 1 (F z)),by fun_prop⟩
    have zero : F x = 0 := by simpa [test] using congrFun agrees (⟨x,by simp [D]⟩ : D)
    have one : F y = 1 := by
      simpa [test,different.symm] using congrFun agrees (⟨y,by simp [D]⟩ : D)
    refine ⟨g,?_,?_,fun z => ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩⟩
    · intro z hz
      rw [show z = x from hz]
      change max 0 (min 1 (F x)) = 0
      simp [zero]
    · intro z hz
      rw [show z = y from hz]
      change max 0 (min 1 (F y)) = 1
      simp [one]
  · intro separate D finite f
    letI := finite.fintype
    choose basis one zero using p175_l27 finite separate
    refine ⟨⟨fun z => ∑ y : D, f y * basis y z,by fun_prop⟩,funext fun x => ?_⟩
    change ∑ y : D, f y * basis y x.val = f x
    rw [Finset.sum_eq_single x,one,mul_one]
    · exact fun y _ different => by rw [zero y x different.symm,mul_zero]
    · simp
abbrev FiniteRealExtensionExactlyPointSeparation := @problem_8_5_7

theorem problem_8_5_115 : CompactSpace Circle ∧ ConnectedSpace Circle ∧
    ¬ AbsoluteRetract.{0,0} Circle := by
  refine ⟨inferInstance,inferInstance,fun absolute => ?_⟩
  have regular : Continuous boundaryPoint :=
    (show Continuous fun z : Circle => (z : ℂ) from continuous_subtype_val).subtype_mk _
  obtain ⟨r,fixes⟩ := absolute Disk boundaryPoint (regular.isClosedEmbedding
    (fun _ _ equal => Subtype.ext (congrArg (fun p : Disk => p.val) equal)))
  exact problem_6_5_210_a ⟨r,r.continuous,fixes⟩
abbrev CircleIsNotAbsoluteRetract := problem_8_5_115

theorem problem_8_5_116_uniform {M Y : Type*} [PseudoMetricSpace M] [MetricSpace Y]
    (separated : USemimetric M) (f : C(M,Y)) : UniformContinuous f :=
  problem_4_2_115 separated f.continuous
abbrev USemimetricSufficesForMetricTargets := @problem_8_5_116_uniform

theorem problem_8_5_116_counterexample :
    AbsoluteRetract.{0,0} Unit ∧ (∀ f : C(ℝ,Unit), UniformContinuous f) ∧ ¬ USemimetric ℝ := by
  refine ⟨fun _ _ _ _ _ => ⟨ContinuousMap.const _ (),fun _ => Subsingleton.elim _ _⟩,
    fun f => ?_,fun separated => ?_⟩
  · have same : (f : ℝ → Unit) = fun _ => () := funext fun _ => Subsingleton.elim _ _
    rw [same]; exact uniformContinuous_const
  obtain ⟨δ,positive,control⟩ := Metric.uniformContinuous_iff.mp
    (problem_4_2_115 separated (show Continuous fun x : ℝ => x*x from by fun_prop)) 1 one_pos
  have small : dist (δ⁻¹ + δ/2) δ⁻¹ < δ := by
    rw [Real.dist_eq,add_sub_cancel_left,abs_of_pos (by positivity : 0 < δ/2)]
    linarith
  have bound := control small
  rw [Real.dist_eq,abs_lt] at bound
  nlinarith [mul_inv_cancel₀ positive.ne',sq_nonneg δ]
abbrev SingletonAbsoluteRetractCannotTestUniformity := problem_8_5_116_counterexample

private theorem pathInRetract {Y : Type u} [MetricSpace Y]
    (absolute : AbsoluteRetract.{u,u} Y) (a b : Y) :
    ∃ path : C(ℝ,Y), path 0 = a ∧ path 1 = b := by
  let profile := DistanceProfile a
  let ambient := {p : (Y →ᵇ ℝ) × ℝ | p.2 = 0 → p.1 ∈ range profile}
  let includeY (y : Y) : ambient := ⟨(profile y,0),fun _ => mem_range_self y⟩
  have continuous : Continuous includeY :=
    ((p165_l23 a).1.continuous.prodMk continuous_const).subtype_mk _
  have embedded : IsEmbedding includeY :=
    IsEmbedding.of_comp continuous (continuous_fst.comp continuous_subtype_val)
      (p165_l23 a).1.isEmbedding
  have closed : IsClosed (range includeY) := by
    have rangeHeight : range includeY = {p : ambient | p.val.2 = 0} := by
      ext p
      refine ⟨by rintro ⟨y,rfl⟩; rfl,fun height => ?_⟩
      obtain ⟨y,equal⟩ := p.property height
      exact ⟨y,Subtype.ext (Prod.ext equal (Eq.symm height))⟩
    rw [rangeHeight]
    exact isClosed_eq (continuous_snd.comp continuous_subtype_val) continuous_const
  obtain ⟨retract,fixes⟩ := absolute ambient includeY ⟨embedded,closed⟩
  let arc (t : ℝ) := ((1-t) • profile a + t • profile b,t*(1-t))
  have start : arc 0 = (includeY a).val := by simp [arc,includeY]
  have finish : arc 1 = (includeY b).val := by simp [arc,includeY]
  have inside (t : ℝ) : arc t ∈ ambient := by
    intro height
    rcases mul_eq_zero.mp (show t*(1-t) = 0 from height) with first | last
    · rw [first,start]; exact mem_range_self a
    · rw [(sub_eq_zero.mp last).symm,finish]; exact mem_range_self b
  let lift : C(ℝ,ambient) := ⟨fun t => ⟨arc t,inside t⟩,
    (show Continuous arc by unfold arc; fun_prop).subtype_mk _⟩
  exact ⟨retract.comp lift,(congrArg retract (Subtype.ext start)).trans (fixes a),
    (congrArg retract (Subtype.ext finish)).trans (fixes b)⟩

-- `[Nontrivial Y]` added because of Errata Wilansky-045.
theorem problem_8_5_116_corrected {M : Type*} {Y : Type u} [PseudoMetricSpace M]
    [MetricSpace Y] [Nontrivial Y] (absolute : AbsoluteRetract.{u,u} Y) :
    (∀ f : C(M,Y), UniformContinuous f) ↔ USemimetric M := by
  refine ⟨fun uniform A B left right apart close => ?_,problem_8_5_116_uniform⟩
  obtain ⟨a,b,different⟩ := exists_pair_ne Y
  obtain ⟨path,start,finish⟩ := pathInRetract absolute a b
  obtain ⟨g,zero,one,_⟩ := theorem_4_2_11 left right apart
  obtain ⟨_,⟨x,first,rfl⟩,_,⟨y,second,rfl⟩,near⟩ :=
    problem_4_2_112_a (uniform (path.comp g)) close (dist a b) (dist_pos.mpr different)
  change dist (path (g x)) (path (g y)) < dist a b at near
  rw [show g x = 0 from zero first,show g y = 1 from one second,start,finish] at near
  exact lt_irrefl _ near
abbrev NontrivialMetricAbsoluteRetractsTestUniformity := @problem_8_5_116_corrected

theorem problem_8_5_203_bound [NormalSpace X] [SeparableSpace X] {D : Set X}
    (closed : IsClosed D) (discrete : IsDiscrete D) : #D < 𝔠 := by
  classical
  haveI : DiscreteTopology D := isDiscrete_iff_discreteTopology.mp discrete
  let code (A : Set D) : C(D,ℝ) := ⟨A.indicator (fun _ => 1),continuous_of_discreteTopology⟩
  choose extend agrees using fun A => theorem_8_5_3 closed (code A)
  have injective : Function.Injective extend := by
    intro A B equal
    have coincide : (code A : D → ℝ) = code B := by rw [← agrees A,equal,agrees]
    ext x
    have values := congrFun coincide x
    by_cases first : x ∈ A <;> by_cases second : x ∈ B <;>
      simp [code,first,second] at values ⊢
  refine (Cardinal.cantor #D).trans_le ?_
  rw [← mk_set]
  exact (mk_le_of_injective injective).trans problem_5_3_203
abbrev TietzeBoundsClosedDiscreteCardinality := @problem_8_5_203_bound

-- The continuum hypothesis added because of Errata Wilansky-024.
theorem problem_8_5_203_corrected [NormalSpace X] [SeparableSpace X]
    (ch : (𝔠 : Cardinal.{u}) = ℵ₁) : DiscreteSeparable X := by
  intro D closed discrete
  rw [countable_iff_lt_aleph_one,← ch]
  exact problem_8_5_203_bound closed discrete
abbrev TietzeDiscreteSeparabilityUnderCH := @problem_8_5_203_corrected

theorem problem_8_6_111 {D : Type} [TopologicalSpace D] [DiscreteTopology D]
    (small : #D ≤ 𝔠) : Realcompact D := by
  obtain ⟨label⟩ := (show #D ≤ #ℝ from by rwa [mk_real])
  letI : TopologicalSpace ℝ := RightHalfOpenTopology
  haveI : T4Space ℝ := example_6_7_3_a.1
  have plane : Realcompact (ℝ × ℝ) := by
    let change : (Fin 2 → ℝ) ≃ₜ ℝ × ℝ := Homeomorph.finTwoArrow
    exact lemma_8_6_3 (theorem_8_6_5 (fun _ : Fin 2 => problem_8_6_7))
      ⟨change.symm,change.symm.continuous⟩ ⟨change,change.continuous⟩ change.apply_symm_apply
  let e (x : D) := (label x,-label x)
  have inside : range e ⊆ fallingLine := by rintro _ ⟨x,rfl⟩; rfl
  have closed := isClosed_of_subset_discrete_closed inside example_6_7_3_b.2 example_6_7_3_b.1
  haveI : DiscreteTopology (range e) :=
    isDiscrete_iff_discreteTopology.mp (example_6_7_3_b.2.mono inside)
  let h := Equiv.ofInjective e (fun _ _ equal => label.injective (congrArg Prod.fst equal))
  exact lemma_8_6_3 (problem_8_6_110 plane closed)
    ⟨h,continuous_of_discreteTopology⟩ ⟨h.symm,continuous_of_discreteTopology⟩ h.symm_apply_apply
abbrev ContinuumSmallDiscreteSpacesRealcompact := @problem_8_6_111

end Wilansky.TopologyForAnalysis.Chapter08
