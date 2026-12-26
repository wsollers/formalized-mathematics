import Wilansky.TopologyForAnalysis.Chapter12.GroupExamples
import Wilansky.TopologyForAnalysis.Chapter09.Absolute
import Mathlib.Algebra.Module.LinearMap.Rat
import Mathlib.LinearAlgebra.Basis.Defs

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter12
open Set Topology Filter
open scoped Uniformity

theorem p272_l51 {A : Type*} [CommGroup A] [TopologicalSpace A] [IsTopologicalGroup A] :
    LeftStructure A = RightStructure A ∧ LeftStructure A = BilateralStructure A := by
  have equal : LeftStructure A = RightStructure A := by
    apply UniformSpace.ext
    change comap (fun p : A × A => p.1⁻¹*p.2) (𝓝 1) =
      comap (fun p : A × A => p.2*p.1⁻¹) (𝓝 1)
    exact congrArg (fun difference => comap difference (𝓝 (1 : A))) (funext fun p => mul_comm _ _)
  exact ⟨equal,by rw [BilateralStructure,p262_l54,equal,inf_idem]⟩
abbrev CommutativeGroupUniformitiesAgree := @p272_l51 -- 272:49-51
theorem example_12_2_1 :
    IsTopologicalAddGroup ℝ ∧ ∀ a x y : ℝ, dist (a+x) (a+y) = dist x y :=
  ⟨inferInstance,dist_add_left⟩
abbrev RealAdditiveMetricGroup := example_12_2_1 -- 272:46-51
theorem p272_l52 (f : ℝ →+ ℝ) (r : ℚ) (x : ℝ) : f (r*x) = r * f x :=
  map_ratCast_smul f ℝ ℝ r x
abbrev AdditiveRealMapsRespectRationalScaling := p272_l52 -- 272:51-273:5 map_ratCast_smul
theorem p273_l06 (f : ℝ →+ ℝ) (regular : Continuous f) (a x : ℝ) : f (a*x) = a*f x := by
  have agreement : (fun t => f (t*x)) = (fun t => t*f x) := by
    refine Continuous.ext_on Rat.denseRange_cast (regular.comp (continuous_id.mul continuous_const))
      (continuous_id.mul continuous_const) ?_
    rintro _ ⟨r,rfl⟩
    exact p272_l52 f r x
  exact congrFun agreement a
abbrev ContinuousAdditiveMapsRespectRealScaling := p273_l06 -- 273:5-6
theorem p273_l07 (f : ℝ →+ ℝ) : Continuous f ↔ ∀ x : ℝ, f x = x * f 1 := by
  refine ⟨fun regular x => by simpa using p273_l06 f regular x 1,fun equal => ?_⟩
  change Continuous (fun x => f x)
  rw [show (fun x => f x) = (fun x => x * f 1) from funext equal]
  exact continuous_id.mul continuous_const
abbrev ContinuousAdditiveMapsAreMultiplications := p273_l07 -- 273:6-8

variable {ι : Type*}
def p273_l17 (basis : Module.Basis ι ℚ ℝ) (data : ι → ℝ) : ℝ →+ ℝ :=
  (basis.constr ℚ data).toAddMonoidHom
abbrev RationalBasisExtension := @p273_l17 -- 273:9-19 Module.Basis.constr
theorem example_12_2_2 (basis : Module.Basis ι ℚ ℝ) (data : ι → ℝ)
    (i j : ι) (inconsistent : basis j * data i ≠ basis i * data j) :
    ¬ Continuous (RationalBasisExtension basis data) := by
  intro regular
  let f := RationalBasisExtension basis data
  have values (k : ι) : data k = f (basis k) := (basis.constr_basis ℚ data k).symm
  apply inconsistent
  rw [values i,values j,(p273_l07 f).mp regular (basis i),(p273_l07 f).mp regular (basis j)]
  ring
abbrev InconsistentBasisDataGiveDiscontinuousMap := @example_12_2_2 -- 273:9-20
def problem_12_2_109 (basis : Module.Basis ι ℚ ℝ) : (ι → ℝ) ≃+ (ℝ →+ ℝ) where
  toFun := RationalBasisExtension basis
  invFun f i := f (basis i)
  left_inv data := funext (basis.constr_basis ℚ data)
  right_inv f := by
    change (basis.constr ℚ (fun i => f (basis i))).toAddMonoidHom = f
    have same : basis.constr ℚ (fun i => f (basis i)) = f.toRatLinearMap :=
      basis.constr_eq ℚ (fun _ => rfl)
    rw [same]
    rfl
  map_add' data other := by
    unfold RationalBasisExtension p273_l17
    rw [map_add]
    rfl
abbrev RealEndomorphismsAsBasisCoordinates := @problem_12_2_109 -- 279:15-19

theorem problem_12_2_107 (f : ℝ →+ ℝ) (irregular : ¬ Continuous f) :
    Dense (Chapter06.Graph f) := by
  obtain ⟨x,nonlinear⟩ := not_forall.mp (mt (p273_l07 f).mpr irregular)
  have nonzero := sub_ne_zero.mpr nonlinear
  let plane (p : ℝ × ℝ) := (p.1*x + p.2,p.1*f x + p.2*f 1)
  have regular : Continuous plane :=
    ((continuous_fst.mul continuous_const).add continuous_snd).prodMk
      ((continuous_fst.mul continuous_const).add (continuous_snd.mul continuous_const))
  have grid : range ((↑) : ℚ → ℝ) ×ˢ range ((↑) : ℚ → ℝ) ⊆ plane ⁻¹' Chapter06.Graph f := by
    rintro ⟨_,_⟩ ⟨⟨a,rfl⟩,⟨b,rfl⟩⟩
    change (a : ℝ)*f x + b*f 1 = f (a*x+b)
    rw [map_add,p272_l52,show f (b : ℝ) = b*f 1 by simpa using p272_l52 f b 1]
  rintro ⟨u,v⟩
  let a := (v-u*f 1)/(f x-x*f 1)
  have covers : plane (a,u-a*x) = (u,v) := by
    apply Prod.ext
    · change a*x+(u-a*x) = u
      ring
    change a*f x+(u-a*x)*f 1 = v
    have identity : a*(f x-x*f 1) = v-u*f 1 := div_mul_cancel₀ _ nonzero
    linarith
  have dense : Dense (range ((↑) : ℚ → ℝ)) := Rat.denseRange_cast
  have member := regular.closure_preimage_subset (Chapter06.Graph f)
    (closure_mono grid (dense.prod dense (a,u-a*x)))
  change plane (a,u-a*x) ∈ closure (Chapter06.Graph f) at member
  rwa [covers] at member
abbrev DiscontinuousAdditiveMapHasDenseGraph := problem_12_2_107 -- 278:59-63

theorem problem_12_2_108 (f : ℝ →+ ℝ) (delta : IsGδ (Chapter06.Graph f)) : Continuous f := by
  by_contra irregular
  let S : Subgroup (Multiplicative (ℝ × ℝ)) := {
    carrier := Multiplicative.toAdd ⁻¹' Chapter06.Graph f
    one_mem' := (map_zero f).symm
    mul_mem' := by
      intro p q hp hq
      change p.toAdd.2 = f p.toAdd.1 at hp
      change q.toAdd.2 = f q.toAdd.1 at hq
      change p.toAdd.2 + q.toAdd.2 = f (p.toAdd.1 + q.toAdd.1)
      rw [hp,hq,map_add]
    inv_mem' := by
      intro p hp
      change p.toAdd.2 = f p.toAdd.1 at hp
      change -p.toAdd.2 = f (-p.toAdd.1)
      rw [hp,map_neg] }
  have full := problem_12_1_116 S (problem_12_2_107 f irregular) delta
  have impossible : Multiplicative.ofAdd ((0,1) : ℝ × ℝ) ∈ S := by rw [full]; trivial
  exact one_ne_zero ((show (1 : ℝ) = f 0 from impossible).trans (map_zero f))
abbrev GDeltaAdditiveGraphForcesContinuity := problem_12_2_108 -- 278:64-279:14

theorem problem_12_2_108_note (f : ℝ →+ ℝ) (irregular : ¬ Continuous f) :
    ¬ Nonempty (↥((range ((↑) : ℚ → ℝ))ᶜ : Set ℝ) ≃ₜ ↥(Chapter06.Graph f)) := by
  rintro ⟨chart⟩
  haveI := Chapter09.problem_9_1_205
  have delta := Chapter09.problem_9_1_206 (IsEmbedding.subtypeVal.comp chart.isEmbedding)
  rw [range_comp,chart.surjective.range_eq,image_univ,Subtype.range_coe] at delta
  exact irregular (problem_12_2_108 f delta)
abbrev DiscontinuousAdditiveGraphCannotBeIrrationalLine := problem_12_2_108_note -- 279:13-14

private def exchange := Equiv.swap (0 : ℝ) 1

theorem problem_12_2_113_image_note :
    ∃ f : ℝ → ℝ, (∀ A : Set ℝ, (interior A).Nonempty → (interior (f '' A)).Nonempty) ∧
      ¬ IsOpenMap f := by
  refine ⟨exchange,?_,?_⟩
  · intro A large
    obtain ⟨x,inside,irrational⟩ := dense_irrational.inter_open_nonempty _ isOpen_interior large
    let V := interior A ∩ ({0,1} : Set ℝ)ᶜ
    have opened : IsOpen V :=
      isOpen_interior.inter ((finite_singleton (1 : ℝ)).insert 0).isClosed.isOpen_compl
    have contained : V ⊆ exchange '' A := by
      rintro y ⟨member,other⟩
      simp only [mem_compl_iff,mem_insert_iff,mem_singleton_iff,not_or] at other
      exact ⟨y,interior_subset member,Equiv.swap_apply_of_ne_of_ne other.1 other.2⟩
    exact ⟨x,interior_maximal contained opened ⟨inside,by simp [irrational.ne_zero,irrational.ne_one]⟩⟩
  intro opened
  have cut : exchange '' Iio (1/2 : ℝ) ∩ Ioi (1/2) = {1} := by
    ext x
    constructor
    · rintro ⟨⟨y,small,rfl⟩,large⟩
      by_cases zero : y = 0
      · simp [zero,exchange]
      have different : y ≠ 1 := ne_of_lt (lt_trans small (by norm_num))
      have fixed : exchange y = y := Equiv.swap_apply_of_ne_of_ne zero different
      exact False.elim ((mem_Iio.mp small).not_ge ((mem_Ioi.mp large).le.trans_eq fixed))
    rintro rfl
    exact ⟨⟨0,by norm_num,by simp [exchange]⟩,by norm_num⟩
  exact not_isOpen_singleton (1 : ℝ) (cut ▸ (opened _ isOpen_Iio).inter isOpen_Ioi)
abbrev InteriorImagesWithoutOpennessForArbitraryFunctions := problem_12_2_113_image_note -- 279:40-41

theorem problem_12_2_113_preimage_note :
    ∃ f : ℝ → ℝ, (∀ A : Set ℝ, (interior A).Nonempty → (interior (f ⁻¹' A)).Nonempty) ∧
      ¬ Continuous f := by
  let f : ℝ → ℝ := fun x => if x = 0 then 1 else x
  refine ⟨f,?_,?_⟩
  · intro A large
    obtain ⟨x,inside,irrational⟩ := dense_irrational.inter_open_nonempty _ isOpen_interior large
    have contained : interior A ∩ ({0} : Set ℝ)ᶜ ⊆ f ⁻¹' A := by
      intro y member
      simpa [f,show y ≠ 0 from member.2] using interior_subset member.1
    exact ⟨x,interior_maximal contained (isOpen_interior.inter isOpen_compl_singleton)
      ⟨inside,irrational.ne_zero⟩⟩
  intro regular
  have same : f = id := regular.ext_on dense_irrational continuous_id
    (fun x irrational => if_neg irrational.ne_zero)
  have conflict := congrFun same 0
  simp [f] at conflict
abbrev InteriorPreimagesWithoutContinuityForArbitraryFunctions := problem_12_2_113_preimage_note -- 279:40-41

end Wilansky.TopologyForAnalysis.Chapter12
