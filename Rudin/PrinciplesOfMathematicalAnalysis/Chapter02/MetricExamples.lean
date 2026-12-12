import Rudin.PrinciplesOfMathematicalAnalysis.Chapter02.MetricSpaces
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.DerivedSet

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter02
open Filter Topology

def example_2_21a : Set ℂ := Metric.ball 0 1
abbrev OpenComplexUnitDisk := @example_2_21a

def example_2_21b : Set ℂ := Metric.closedBall 0 1
abbrev ClosedComplexUnitDisk := @example_2_21b

theorem example_2_21a_properties : ¬IsClosed example_2_21a ∧ IsOpen example_2_21a ∧
    ¬Perfect example_2_21a ∧ Bornology.IsBounded example_2_21a := by
  have hn : ¬IsClosed example_2_21a := by
    intro h
    have hm : (1 : ℂ) ∈ closure example_2_21a := by
      rw [example_2_21a,closure_ball _ one_ne_zero]; norm_num
    rw [h.closure_eq] at hm
    norm_num [example_2_21a] at hm
  exact ⟨hn,Metric.isOpen_ball,fun h => hn h.closed,Metric.isBounded_ball⟩
abbrev OpenUnitDiskPropertyTable := @example_2_21a_properties

theorem example_2_21b_properties : IsClosed example_2_21b ∧ ¬IsOpen example_2_21b ∧
    Perfect example_2_21b ∧ Bornology.IsBounded example_2_21b := by
  have hn : ¬IsOpen example_2_21b := by
    intro h
    have he := h.interior_eq
    rw [example_2_21b,interior_closedBall _ one_ne_zero] at he
    have hm : (1 : ℂ) ∈ Metric.closedBall (0 : ℂ) 1 := by norm_num
    rw [← he] at hm
    norm_num at hm
  refine ⟨Metric.isClosed_closedBall,hn,?_,Metric.isBounded_closedBall⟩
  rw [example_2_21b,← closure_ball _ one_ne_zero]
  exact Metric.isOpen_ball.perfect_closure
abbrev ClosedUnitDiskPropertyTable := @example_2_21b_properties

theorem example_2_21c_properties (E : Set ℂ) (hfin : E.Finite) (hne : E.Nonempty) :
    IsClosed E ∧ ¬IsOpen E ∧ ¬Perfect E ∧ Bornology.IsBounded E := by
  obtain ⟨p,hp⟩ := hne
  have hn : ¬AccPt p (𝓟 E) := fun h => Set.Infinite.of_accPt h hfin
  exact ⟨hfin.isClosed,fun h => hn (h.preperfect p hp),fun h => hn (h.acc p hp),hfin.isBounded⟩
abbrev NonemptyFinitePlaneSetPropertyTable := @example_2_21c_properties

def example_2_21d : Set ℂ := Set.range ((↑) : ℤ → ℂ)
abbrev IntegerPointsInComplexPlane := @example_2_21d

theorem helper_discrete_no_member_limit {X : Type*} [TopologicalSpace X] (E : Set X)
    (hE : IsDiscrete E) {p : X} (hp : p ∈ E) : ¬AccPt p (𝓟 E) := by
  intro h
  exact h.ne (isDiscrete_iff_nhdsNE.mp hE p hp)
abbrev DiscreteSetMembersAreNotAccumulationPoints := @helper_discrete_no_member_limit

theorem helper_integer_points_discrete : IsDiscrete example_2_21d :=
  Complex.isClosedEmbedding_intCast.isEmbedding.isDiscrete_range
abbrev IntegerPointsAreDiscrete := @helper_integer_points_discrete

theorem example_2_21d_properties : IsClosed example_2_21d ∧ ¬IsOpen example_2_21d ∧
    ¬Perfect example_2_21d ∧ ¬Bornology.IsBounded example_2_21d := by
  have h0 : (0 : ℂ) ∈ example_2_21d := ⟨0,by simp⟩
  have hn := helper_discrete_no_member_limit _ helper_integer_points_discrete h0
  refine ⟨Complex.isClosed_range_intCast,fun h => hn (h.preperfect 0 h0),fun h => hn (h.acc 0 h0),?_⟩
  intro hb
  obtain ⟨M,hM⟩ := hb.exists_norm_le
  obtain ⟨n,hnM⟩ := exists_nat_gt M
  have hh := hM (n : ℂ) ⟨(n : ℤ),by simp⟩
  simp only [Complex.norm_natCast] at hh
  linarith
abbrev IntegerPlaneSetPropertyTable := @example_2_21d_properties

def example_2_21e : Set ℂ := Set.range (fun n : ℕ => ((n : ℂ)+1)⁻¹)
abbrev ReciprocalPositiveIntegerPoints := @example_2_21e

theorem example_2_21e_zero_limit : definition_2_18b example_2_21e 0 := by
  intro r hr
  obtain ⟨n,hn⟩ := exists_nat_gt (1/r)
  have hn0 : (0 : ℝ) < n+1 := by positivity
  have hsmall : (1 : ℝ)/(n+1) < r := by
    apply (div_lt_iff₀ hn0).mpr
    have ht := (div_lt_iff₀ hr).mp hn
    nlinarith
  refine ⟨((n : ℂ)+1)⁻¹,⟨n,rfl⟩,?_,?_⟩
  · apply inv_ne_zero
    have hh : (0 : ℝ) < n+1 := by positivity
    intro he; have he' := congrArg Complex.re he; simp at he'; linarith
  · have he : ‖(n : ℂ)+1‖ = (n : ℝ)+1 := by
      simpa only [Nat.cast_add,Nat.cast_one] using Complex.norm_natCast (n+1)
    simpa only [dist_zero_left,norm_inv,he,one_div] using hsmall
abbrev ZeroIsLimitPointOfReciprocals := @example_2_21e_zero_limit

theorem example_2_21e_no_member_limit (p : ℂ) (hp : p ∈ example_2_21e) :
    ¬definition_2_18b example_2_21e p := by
  obtain ⟨n,rfl⟩ := hp
  intro h
  have hz : (n : ℂ)+1 ≠ 0 := by exact_mod_cast (show (n : ℤ)+1 ≠ 0 by omega)
  have hm := ((helper_limit_point_iff _ _).mp h).map (continuousAt_inv₀ (inv_ne_zero hz)) inv_injective
  rw [Filter.map_principal,inv_inv] at hm
  have hi : Inv.inv '' example_2_21e ⊆ example_2_21d := by
    rintro z ⟨w,⟨m,rfl⟩,rfl⟩
    exact ⟨(m : ℤ)+1,by simp⟩
  have hn := helper_discrete_no_member_limit _ helper_integer_points_discrete
    (show (n : ℂ)+1 ∈ example_2_21d from ⟨(n : ℤ)+1,by simp⟩)
  exact hn (hm.mono (Filter.principal_mono.mpr hi))
abbrev EveryReciprocalPointIsIsolated := @example_2_21e_no_member_limit

theorem example_2_21e_properties : ¬IsClosed example_2_21e ∧ ¬IsOpen example_2_21e ∧
    ¬Perfect example_2_21e ∧ Bornology.IsBounded example_2_21e := by
  have hnclosed : ¬IsClosed example_2_21e := by
    intro h
    have hm := (isClosed_iff_accPt.mp h) 0 ((helper_limit_point_iff _ _).mp example_2_21e_zero_limit)
    obtain ⟨n,hn⟩ := hm
    have hz : (n : ℂ)+1 ≠ 0 := by exact_mod_cast (show (n : ℤ)+1 ≠ 0 by omega)
    exact inv_ne_zero hz hn
  have h1 : (1 : ℂ) ∈ example_2_21e := ⟨0,by norm_num⟩
  have hn := example_2_21e_no_member_limit 1 h1
  refine ⟨hnclosed,fun h => hn ((helper_limit_point_iff _ _).mpr (h.preperfect 1 h1)),
    fun h => hnclosed h.closed,?_⟩
  apply (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := 1)).subset
  rintro z ⟨n,rfl⟩
  have he : ‖(n : ℂ)+1‖ = (n : ℝ)+1 := by
    simpa only [Nat.cast_add,Nat.cast_one] using Complex.norm_natCast (n+1)
  simp only [Metric.mem_closedBall,dist_zero_right,norm_inv,he]
  have hn : (1 : ℝ) ≤ n+1 := by have := Nat.cast_nonneg (α := ℝ) n; linarith
  exact inv_le_one_of_one_le₀ hn
abbrev ReciprocalSequencePropertyTable := @example_2_21e_properties

theorem example_2_21f_properties : IsClosed (Set.univ : Set ℂ) ∧ IsOpen (Set.univ : Set ℂ) ∧
    Perfect (Set.univ : Set ℂ) ∧ ¬Bornology.IsBounded (Set.univ : Set ℂ) := by
  refine ⟨isClosed_univ,isOpen_univ,PerfectSpace.univ_perfect ℂ,?_⟩
  intro h
  exact example_2_21d_properties.2.2.2 (h.subset (Set.subset_univ _))
abbrev WholeComplexPlanePropertyTable := @example_2_21f_properties

def example_2_21g (a b : ℝ) : Set ℂ := Complex.ofReal '' Set.Ioo a b
abbrev RealSegmentInsideComplexPlane := @example_2_21g

theorem helper_real_axis_subset_not_open (E : Set ℂ) (hne : E.Nonempty)
    (haxis : E ⊆ Set.range Complex.ofReal) : ¬IsOpen E := by
  intro h
  obtain ⟨p,hp⟩ := hne
  obtain ⟨r,hr,hrE⟩ := Metric.isOpen_iff.mp h p hp
  have hq : p + ((r/2 : ℝ) : ℂ)*Complex.I ∈ Metric.ball p r := by
    simp only [Metric.mem_ball,dist_eq_norm,add_sub_cancel_left,norm_mul,
      Complex.norm_real,Real.norm_eq_abs,Complex.norm_I,mul_one]
    rw [abs_of_pos (by linarith : 0 < r/2)]
    linarith
  obtain ⟨x,hx⟩ := haxis hp
  obtain ⟨y,hy⟩ := haxis (hrE hq)
  have hpim := congrArg Complex.im hx
  have hqim := congrArg Complex.im hy
  simp at hpim hqim
  linarith
abbrev NonemptyRealAxisSubsetIsNotPlaneOpen := @helper_real_axis_subset_not_open

theorem example_2_21g_properties (a b : ℝ) (hab : a < b) :
    ¬IsClosed (example_2_21g a b) ∧ ¬IsOpen (example_2_21g a b) ∧
    ¬Perfect (example_2_21g a b) ∧ Bornology.IsBounded (example_2_21g a b) ∧
    IsOpen (Set.Ioo a b) := by
  have hn : ¬IsClosed (example_2_21g a b) := by
    intro h
    have ha : (a : ℂ) ∈ closure (example_2_21g a b) := by
      rw [example_2_21g,Complex.isometry_ofReal.isClosedEmbedding.closure_image_eq,closure_Ioo hab.ne]
      exact ⟨a,⟨le_rfl,hab.le⟩,rfl⟩
    rw [h.closure_eq] at ha
    obtain ⟨x,hx,hxa⟩ := ha
    have hxa' : x=a := Complex.ofReal_injective hxa
    subst x; exact (lt_irrefl a) hx.1
  have hne : (example_2_21g a b).Nonempty := (Set.nonempty_Ioo.mpr hab).image Complex.ofReal
  refine ⟨hn,helper_real_axis_subset_not_open _ hne (Set.image_subset_range _ _),
    fun h => hn h.closed,?_,isOpen_Ioo⟩
  exact Complex.isometry_ofReal.lipschitz.isBounded_image (Metric.isBounded_Ioo a b)
abbrev SegmentPropertyTableAndAmbientDependence := @example_2_21g_properties

end Rudin.PrinciplesOfMathematicalAnalysis.Chapter02
