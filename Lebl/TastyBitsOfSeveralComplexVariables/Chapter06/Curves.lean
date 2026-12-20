import Lebl.TastyBitsOfSeveralComplexVariables.Chapter06.Hypervarieties
import Lebl.TastyBitsOfSeveralComplexVariables.Chapter06.Parameters
import Mathlib.Analysis.Complex.Schwarz

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter06
open Set Filter Chapter01 Complex
open scoped Topology

def cusp := {z : Space 2 | z 0 ^ 3 = z 1 ^ 2}

def cuspMap (t : ℂ) : Space 2 := ![t^2,t^3]

theorem example_6_7_5 : Differentiable ℂ cuspMap ∧ Function.Injective cuspMap ∧
    range cuspMap = cusp := by
  refine ⟨differentiable_pi.mpr (fun i => by fin_cases i <;> simp [cuspMap] <;> fun_prop),?_,?_⟩
  · intro x y e
    have a : x^2 = y^2 := congrFun e 0
    have b : x^3 = y^3 := congrFun e 1
    by_cases h : y = 0
    · simpa [h] using a
    apply mul_right_cancel₀ (pow_ne_zero 2 h)
    linear_combination b - x*a
  · ext z
    constructor
    · rintro ⟨t,rfl⟩
      change (t^2)^3 = (t^3)^2; ring
    · intro h
      change z 0 ^ 3 = z 1 ^ 2 at h
      by_cases a : z 0 = 0
      · have b : z 1 = 0 := by simpa [a] using h.symm
        exact ⟨0,by funext j; fin_cases j <;> simp [cuspMap,a,b]⟩
      have e : (z 1/z 0)^2 = z 0 := by field_simp; linear_combination -h
      refine ⟨z 1/z 0,?_⟩
      funext j; fin_cases j
      · exact e
      · change (z 1/z 0)^3 = z 1
        rw [pow_succ,e,mul_div_cancel₀ _ a]
abbrev CuspNormalization := example_6_7_5

lemma cusp_hypersurface : p188_l04 univ cusp ∧ cusp ⊆ closure (Reg cusp) := by
  let f (z : Space 2) := z 0 ^ 3 - z 1 ^ 2
  obtain ⟨s,_,t,h⟩ := theorem_6_5_9 (n := 1) ⟨isOpen_univ,isConnected_univ⟩
    (show DifferentiableOn ℂ f univ by unfold f; fun_prop)
  have e : {z ∈ univ | f z = 0} = cusp := by simp [f,cusp,sub_eq_zero]
  rw [e] at s t h
  refine ⟨⟨s,?_⟩,t⟩
  rcases h with h|h|h
  · have m : (0 : Space 2) ∈ cusp := by simp [cusp]
    rw [h] at m; exact False.elim m
  · exact h.2
  · have m : (![0,1] : Space 2) ∈ cusp := h.symm ▸ mem_univ _
    simp [cusp] at m

theorem exercise_6_5_7 : (0 : Space 2) ∉ Reg cusp := by
  obtain ⟨a,ha⟩ := IsAlgClosed.exists_pow_nat_eq (-3 : ℂ) zero_lt_two
  let w := (a-1)/2
  have hw : w ^ 3 = 1 := by unfold w; linear_combination (a-3)/8 * ha
  have hn : w ≠ 1 := by
    intro e
    have u : a = 3 := by unfold w at e; linear_combination 2 * e
    norm_num [u] at ha
  have z (t) : cuspMap t ∈ cusp := example_6_7_5.2.2 ▸ mem_range_self t
  have c (b : ℂ) : Tendsto (fun t => cuspMap (b*t)) (𝓝 0) (𝓝 0) := by
    have d : Continuous (fun t => cuspMap (b*t)) :=
      example_6_7_5.1.continuous.comp (by fun_prop : Continuous (fun t => b*t))
    have e : cuspMap 0 = 0 := by funext i; fin_cases i <;> simp [cuspMap]
    simpa [e] using d.tendsto 0
  apply collisions cusp_hypersurface.1.2
  intro i
  obtain ⟨b,ne,h⟩ : ∃ b : ℂ, b ≠ 1 ∧ ∀ t : ℂ, ∀ j, j ≠ i →
      cuspMap (b*t) j = cuspMap (1*t) j := by
    fin_cases i
    · refine ⟨w,hn,?_⟩
      intro t j u; fin_cases j <;> simp_all [cuspMap,mul_pow]
    · refine ⟨-1,by norm_num,?_⟩
      intro t j u; fin_cases j <;> simp_all [cuspMap,mul_pow]
  exact ⟨_,_,c b,c 1,fun t => ⟨z _,z _,h t⟩,
    fun _ ht he => ne (mul_right_cancel₀ ht (example_6_7_5.2.1 he))⟩
abbrev CuspSingularity := exercise_6_5_7

theorem example_6_5_6_cusp : Reg cusp = cusp \ {0} ∧ Sing cusp = {0} ∧ p186_l44 cusp 1 := by
  have r : Reg cusp = cusp \ {0} := by
    ext z
    constructor
    · rintro ⟨k,a⟩
      exact ⟨a.1,fun e => exercise_6_5_7 ⟨k,(show z = 0 from e) ▸ a⟩⟩
    · rintro ⟨m,b⟩
      have ne : z 1 ≠ 0 := by
        intro h
        have a : z 0 = 0 := by simpa [h] using (show z 0 ^ 3 = z 1 ^ 2 from m)
        exact b (show z = 0 by funext i; fin_cases i <;> simp [a,h])
      let f (x : Space 2) := x 0 ^ 3 - x 1 ^ 2
      have d := of_joint isOpen_univ (show DifferentiableOn ℂ f univ by unfold f; fun_prop)
      refine ⟨1,from_axis_graph (graph_of_auxiliary isOpen_univ d d (mem_univ z)
        (sub_eq_zero.mpr m) (fun _ _ => id) (fun _ _ => sub_eq_zero.symm) (i := 1) ?_)⟩
      rw [(p015_l36 d (mem_univ z) 1).1,show slice f z 1 =
        (fun t => z 0 ^ 3 - t ^ 2) by funext t; simp [slice,f]]
      erw [(((hasDerivAt_id' (z 1)).pow 2).const_sub _).deriv]
      simp [ne]
  refine ⟨r,?_,cusp_hypersurface.1.2⟩
  have h : (0 : Space 2) ∈ cusp := by simp [cusp]
  rw [Sing,p185_l15,r]; grind
abbrev RegularCuspComplement := example_6_5_6_cusp

theorem example_6_5_6_crossing :
    let X := {z : Space 2 | z 0 ^ 2 = z 1 ^ 2}
    X = {z | z 0 = z 1} ∪ {z | z 0 = -z 1} ∧ p186_l44 X 1 ∧
      Reg X = X \ {0} ∧ Sing X = {0} := by
  intro X
  let f (x : Space 2) := x 0 ^ 2 - x 1 ^ 2
  have df : DifferentiableOn ℂ f univ := by unfold f; fun_prop
  have m : (0 : Space 2) ∈ X := by simp [X]
  have p : p186_l44 X 1 := by
    have b := (theorem_6_5_9 ⟨isOpen_univ,isConnected_univ⟩ df).2.2.2
    rw [show {x ∈ univ | f x = 0} = X by simp [X,f,sub_eq_zero]] at b
    rcases b with e|i|u
    · exact False.elim (by simp [e] at m)
    · exact i.2
    · have a : (![1,0] : Space 2) ∈ X := u.symm ▸ mem_univ _
      simp [X] at a
  have bad : (0 : Space 2) ∉ Reg X := by
    apply collisions p
    intro i
    let A (t : ℂ) : Space 2 := fun _ => t
    let B (t : ℂ) : Space 2 := fun j => if j = i then -t else t
    have c : Continuous B := continuous_pi fun j => by
      by_cases h : j = i <;> simp [B,h] <;> fun_prop
    refine ⟨A,B,(show Continuous A by unfold A; fun_prop).tendsto 0,?_,?_,?_⟩
    · simpa [show B 0 = 0 by ext; simp [B]] using c.tendsto 0
    · intro t
      refine ⟨rfl,?_,fun j h => by simp [A,B,h]⟩
      fin_cases i <;> simp [X,B]
    · intro t ht e
      have a : t = -t := by simpa [A,B] using congrFun e i
      exact ht (by linear_combination a / 2)
  have r : Reg X = X \ {0} := by
    ext z
    constructor
    · rintro ⟨k,a⟩
      exact ⟨a.1,fun e => bad ⟨k,(show z = 0 from e) ▸ a⟩⟩
    rintro ⟨h,ne⟩
    have nz : z 1 ≠ 0 := by
      intro v
      have w : z 0 = 0 := by simpa [v] using (show z 0 ^ 2 = z 1 ^ 2 from h)
      exact ne (show z = 0 by funext i; fin_cases i <;> simp [v,w])
    have d := of_joint isOpen_univ df
    refine ⟨1,from_axis_graph (graph_of_auxiliary isOpen_univ d d (mem_univ z)
      (sub_eq_zero.mpr h) (fun _ _ => id) (fun _ _ => sub_eq_zero.symm) (i := 1) ?_)⟩
    rw [(p015_l36 d (mem_univ z) 1).1,show slice f z 1 =
      (fun t => z 0 ^ 2 - t ^ 2) by funext t; simp [slice,f]]
    erw [(((hasDerivAt_id' (z 1)).pow 2).const_sub _).deriv]
    simp [nz]
  refine ⟨Set.ext fun _ => sq_eq_sq_iff_eq_or_eq_neg,p,r,?_⟩
  rw [Sing,p185_l15,r]; grind
abbrev TwoLinesCrossing := example_6_5_6_crossing

theorem example_6_5_8 : definition_6_5_7 cusp 0 1 ∧ p186_l39 cusp 1 ∧ p186_l44 cusp 1 := by
  have m : (0 : Space 2) ∈ cusp := by simp [cusp]
  have d := cusp_hypersurface.2 m
  have s := cusp_hypersurface.1.2
  have u : Reg cusp ⊆ {z | GraphAt cusp z 1} := fun z h => s z h
  obtain ⟨z,_,h⟩ := mem_closure_iff_nhds.mp d _ univ_mem
  refine ⟨⟨m,closure_mono u d,?_⟩,⟨⟨z,u h⟩,?_⟩,s⟩
  · intro k l
    obtain ⟨q,_,a⟩ := mem_closure_iff_nhds.mp l _ univ_mem
    exact chart_dimension_le a (s _ ⟨k,a⟩)
  · rintro k ⟨q,a⟩
    exact chart_dimension_le a (s _ ⟨k,a⟩)
abbrev CuspDimension := example_6_5_8

open Metric

theorem exercise_6_7_8_bounded {n : ℕ} {X : Set (Space n)} {p : Space n}
    (m : p ∈ X) (b : Bornology.IsBounded X)
    (h : ∀ q ∈ X, ∃ f : ℂ → Space n, DifferentiableOn ℂ f (ball 0 1) ∧
      MapsTo f (ball 0 1) X ∧ f 0 = p ∧ f (1/2) = q) : X = {p} := by
  let S := (fun q => dist q p) '' X
  obtain ⟨r,u⟩ := (isBounded_iff_subset_closedBall p).mp b
  have bounded : BddAbove S := ⟨r,by rintro _ ⟨q,t,rfl⟩; exact u t⟩
  have bound (q) (t : q ∈ X) : dist q p ≤ sSup S := le_csSup bounded ⟨q,t,rfl⟩
  have a : sSup S ≤ sSup S / 2 := by
    refine csSup_le ⟨_,p,m,rfl⟩ ?_
    rintro _ ⟨q,t,rfl⟩
    obtain ⟨f,d,j,v,w⟩ := h q t
    have i : MapsTo f (ball 0 1) (closedBall (f 0) (sSup S)) := by
      rw [v]
      exact fun _ y => bound _ (j y)
    have l := dist_le_div_mul_dist_of_mapsTo_ball d i
      (show (1/2:ℂ) ∈ ball 0 1 by norm_num [mem_ball])
    rw [w,v,dist_zero_right,norm_div,norm_one,norm_ofNat,div_one] at l
    linarith
  exact subset_antisymm (fun q t => show q = p from dist_le_zero.mp (by linarith [bound q t]))
    (singleton_subset_iff.mpr m)
abbrev FixedHalfParameterForcesSingleton := @exercise_6_7_8_bounded

theorem exercise_6_7_8_regular {n k : ℕ} {X U : Set (Space n)} {p : Space n}
    (a : GraphAt X p k) (o : U ∈ 𝓝 p) :
    ∀ᶠ q in 𝓝 p, q ∈ X → ∃ f : ℂ → Space n, DifferentiableOn ℂ f (ball 0 1) ∧
      MapsTo f (ball 0 1) (X ∩ U) ∧ f 0 = p ∧ f (1/2) = q := by
  obtain ⟨m,i,g,d,e⟩ := a
  let x := axes i p
  have v : g x = p := e.self_of_nhds m
  have c : Tendsto g (𝓝 x) (𝓝 p) := by simpa only [v] using
    (show ContinuousAt g x from d.self_of_nhds.1.continuousAt).tendsto
  obtain ⟨r,rp,s⟩ := Metric.mem_nhds_iff.mp (d.and (c.eventually (eventually_mem_set.mpr o)))
  filter_upwards [e,(axes i).continuous.continuousAt.preimage_mem_nhds
    (ball_mem_nhds x (half_pos rp))] with q h t
  intro l
  let L (z : ℂ) := x + (2*z) • (axes i q - x)
  have j : MapsTo L (ball 0 1) (ball x r) := by
    intro z hz
    have u : ‖axes i q - x‖ < r/2 := by rw [← dist_eq_norm_sub]; exact t
    have w : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    rw [mem_ball,dist_eq_norm_sub,show L z - x = (2*z) • (axes i q - x) by simp [L],
      norm_smul,norm_mul,norm_ofNat]
    nlinarith [mul_le_mul_of_nonneg_right w.le (norm_nonneg (axes i q - x))]
  have dl : Differentiable ℂ L := by unfold L; fun_prop
  refine ⟨g ∘ L,fun z u => ((s (j u)).1.1.comp _ (dl z)).differentiableWithinAt,
    fun z u => ⟨(s (j u)).1.2.1,(s (j u)).2⟩,by simp [L,v],?_⟩
  have eq : L (1/2) = axes i q := by
    simp only [L,show (2:ℂ)*(1/2) = 1 by norm_num,one_smul]
    abel
  rw [Function.comp_apply,eq,h l]
abbrev LocalRegularDiscInterpolation := @exercise_6_7_8_regular

end Lebl.TastyBitsOfSeveralComplexVariables.Chapter06
