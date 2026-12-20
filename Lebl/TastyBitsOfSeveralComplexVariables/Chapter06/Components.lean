import Lebl.TastyBitsOfSeveralComplexVariables.Chapter06.Curves
import Lebl.TastyBitsOfSeveralComplexVariables.Chapter06.UniformEquations
import Lebl.TastyBitsOfSeveralComplexVariables.Chapter06.RegularLocus
import Lebl.TastyBitsOfSeveralComplexVariables.Chapter01.Proper
import Mathlib.Analysis.Normed.Module.Connected

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter06
open Set Filter Metric Chapter01 Complex
open scoped Topology
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {U X Y Z : Set E} {p : E}

def definition_6_7_1 (X : Set E) (p : E) :=
  EquationsAt p X ∧ ∃ Y Z, EquationsAt p Y ∧ EquationsAt p Z ∧
    X =ᶠ[𝓝 p] (Y ∪ Z : Set E) ∧ ¬ (∀ᶠ x in 𝓝 p, x ∈ Y → x ∈ Z) ∧ ¬ (∀ᶠ x in 𝓝 p, x ∈ Z → x ∈ Y)
abbrev ReducibleGerm := @definition_6_7_1

def p193_l15 (U X : Set E) := Subvariety U X ∧ ∃ Y Z,
  Subvariety U Y ∧ Subvariety U Z ∧ X = Y ∪ Z ∧ ¬ Y ⊆ Z ∧ ¬ Z ⊆ Y
abbrev GloballyReducible := @p193_l15

def p194_l17 (X Y : Set E) (p : E) :=
  EquationsAt p Y ∧ p ∈ Y ∧ ¬ definition_6_7_1 Y p ∧
  (∀ᶠ x in 𝓝 p, x ∈ Y → x ∈ X) ∧
  ∀ Z, EquationsAt p Z → ¬ definition_6_7_1 Z p →
    (∀ᶠ x in 𝓝 p, x ∈ Y → x ∈ Z) → (∀ᶠ x in 𝓝 p, x ∈ Z → x ∈ X) → Z =ᶠ[𝓝 p] Y
abbrev IrreducibleComponentGerm := @p194_l17

lemma equation_germ {f : E → ℂ} (d : ∀ᶠ z in 𝓝 p, DifferentiableAt ℂ f z) :
    EquationsAt p {x | f x = 0} := by
  obtain ⟨V,s,o,m⟩ := _root_.mem_nhds_iff.mp d
  refine ⟨V,{f},o,m,?_,by simp⟩
  rintro _ rfl
  exact fun _ h => (s h).differentiableWithinAt

lemma meet_equations (a : EquationsAt p X) (b : EquationsAt p Y) :
    EquationsAt p (X ∩ Y) := by
  obtain ⟨V,F,o,m,d,e⟩ := a
  obtain ⟨W,G,t,l,c,r⟩ := b
  refine ⟨_,F ∪ G,o.inter t,⟨m,l⟩,?_,?_⟩
  · rintro f (h|h)
    · exact (d _ h).mono inter_subset_left
    · exact (c _ h).mono inter_subset_right
  · intro x h
    rw [mem_inter_iff,e _ h.1,r _ h.2]
    exact ⟨fun u f m => m.elim (u.1 f) (u.2 f),fun u =>
      ⟨fun f m => u f (Or.inl m),fun f m => u f (Or.inr m)⟩⟩

theorem exercise_6_7_1_forward (a : EquationsAt p X) (m : p ∈ X)
    (h : ¬ definition_6_7_1 X p) : (VanishingIdeal p X).IsPrime := by
  refine Ideal.isPrime_iff.mpr ⟨(Ideal.ne_top_iff_one _).mpr ?_,?_⟩
  · intro e
    change ∀ᶠ z in 𝓝 p, z ∈ X → (1:ℂ) = 0 at e
    exact one_ne_zero (e.self_of_nhds m)
  · intro u v t
    obtain ⟨f,d,rfl⟩ := represent u
    obtain ⟨g,c,rfl⟩ := represent v
    change ∀ᶠ z in 𝓝 p, z ∈ X → f z * g z = 0 at t
    rw [mem_van,mem_van]
    by_contra bad
    have e := not_or.mp bad
    apply h
    refine ⟨a,_,_,meet_equations a (equation_germ d),meet_equations a (equation_germ c),?_,?_,?_⟩
    · filter_upwards [t] with x tx
      exact propext ⟨fun r => (mul_eq_zero.mp (tx r)).imp (fun b => ⟨r,b⟩) (fun b => ⟨r,b⟩),
        fun b => b.elim And.left And.left⟩
    · intro i
      apply e.2
      filter_upwards [t,i] with x tx ix using fun r =>
        (mul_eq_zero.mp (tx r)).elim (fun b => (ix ⟨r,b⟩).2) id
    · intro i
      apply e.1
      filter_upwards [t,i] with x tx ix using fun r =>
        (mul_eq_zero.mp (tx r)).elim id (fun b => (ix ⟨r,b⟩).2)
abbrev IrreducibleImpliesPrime := @exercise_6_7_1_forward

theorem exercise_6_7_1_finite (a : (VanishingIdeal p X).IsPrime)
    (b : FiniteCut p Y) (c : FiniteCut p Z) (e : X =ᶠ[𝓝 p] (Y ∪ Z : Set E)) :
    (∀ᶠ x in 𝓝 p, x ∈ Y → x ∈ Z) ∨ (∀ᶠ x in 𝓝 p, x ∈ Z → x ∈ Y) := by
  obtain ⟨k,f,d,s⟩ := b
  obtain ⟨l,g,t,r⟩ := c
  have cut (i j) : germ p (f i) (d i) ∈ VanishingIdeal p X ∨
      germ p (g j) (t j) ∈ VanishingIdeal p X := by
    apply a.mem_or_mem
    change ∀ᶠ x in 𝓝 p, x ∈ X → f i x * g j x = 0
    filter_upwards [e,s,r] with x hx u v
    intro m
    exact mul_eq_zero.mpr ((show x ∈ Y ∨ x ∈ Z from Eq.mp hx m).imp
      (fun q => u.mp q i) (fun q => v.mp q j))
  by_cases h : ∀ i, germ p (f i) (d i) ∈ VanishingIdeal p X
  · right
    filter_upwards [e,s,eventually_all.mpr (fun i => mem_van.mp (h i))] with x hx m v
    exact fun q => m.mpr fun i => v i (Eq.mpr hx (Or.inr q))
  · left
    obtain ⟨i,u⟩ := not_forall.mp h
    filter_upwards [e,r,eventually_all.mpr (fun j => mem_van.mp ((cut i j).resolve_left u))]
      with x hx m v
    exact fun q => m.mpr fun j => v j (Eq.mpr hx (Or.inl q))
abbrev PrimeExcludesFiniteSplitting := @exercise_6_7_1_finite

theorem exercise_6_7_1 {n : ℕ} {p : Space n} {X : Set (Space n)}
    (a : EquationsAt p X) (m : p ∈ X) :
    ¬ definition_6_7_1 X p ↔ (VanishingIdeal p X).IsPrime := by
  refine ⟨exercise_6_7_1_forward a m,?_⟩
  rintro h ⟨_,Y,Z,b,c,e,s,t⟩
  exact (exercise_6_7_1_finite h (p184_l20 b) (p184_l20 c) e).elim s t
abbrev IrreducibleGermIffPrime := @exercise_6_7_1

lemma regular_irreducible {n : ℕ} {p : Space n} {X : Set (Space n)}
    (a : EquationsAt p X) (r : p ∈ Reg X) : ¬ definition_6_7_1 X p := by
  obtain ⟨k,m,i,g,d,e⟩ := r
  let x := axes i p
  have l : Tendsto g (𝓝 x) (𝓝 p) := by
    simpa only [x,e.self_of_nhds m] using d.self_of_nhds.1.continuousAt.tendsto
  let f := pull g l (d.mono fun _ t => t.1)
  have h : VanishingIdeal p X = RingHom.ker f := by
    ext u
    obtain ⟨v,b,rfl⟩ := represent u
    rw [mem_van,RingHom.mem_ker]
    constructor
    · intro y
      exact Subtype.ext (show v ∘ g =ᶠ[𝓝 x] 0 from
        (d.and (l.eventually y)).mono fun _ t => t.2 t.1.2.1).germ_eq
    · intro y
      have t : v ∘ g =ᶠ[𝓝 x] 0 := Germ.coe_eq.mp (congrArg Subtype.val y)
      filter_upwards [(axes i).continuous.continuousAt.eventually t,e] with z u q
      exact fun m => by simpa [Function.comp,q m] using u
  letI := exercise_6_1_3_a x
  exact (exercise_6_7_1 a m).mpr (by rw [h]; exact RingHom.ker_isPrime f)

lemma image_irreducible {f : ℂ → E} (d : Differentiable ℂ f) (e : range f = X) :
    ¬ p193_l15 univ X := by
  rintro ⟨_,Y,Z,a,b,u,h,k⟩
  obtain ⟨x,m,t⟩ := Set.not_subset.mp h
  obtain ⟨y,l,q⟩ := Set.not_subset.mp k
  rw [u] at e
  obtain ⟨z,rfl⟩ := (show x ∈ range f by rw [e]; exact Or.inl m)
  obtain ⟨w,rfl⟩ := (show y ∈ range f by rw [e]; exact Or.inr l)
  have v : f z ∉ closure Z := fun s => t (p183_l15 b ⟨trivial,s⟩)
  have r := exercise_6_5_5 ⟨isOpen_univ,isConnected_univ⟩ d.differentiableOn
    (mapsTo_univ _ _) a (isClosed_closure.isOpen_compl.preimage d.continuous)
    ⟨z,v⟩ (subset_univ _) (fun x hx => (show f x ∈ Y ∪ Z by rw [← e]; exact mem_range_self _).resolve_right
      (fun h => hx (subset_closure h)))
  exact q (r (mem_univ w))

def node := {z : Space 2 | z 1 ^ 2 = z 0 * (z 0 - 1)^2}

theorem example_6_7_2_global : Subvariety univ node ∧ ¬ p193_l15 univ node := by
  let f (t : ℂ) : Space 2 := ![t^2,t*(t^2-1)]
  refine ⟨single_eqn isOpen_univ (subset_univ _) (fun z => z 1 ^ 2 - z 0 * (z 0 - 1)^2)
    (by fun_prop) (fun _ _ => sub_eq_zero.symm),image_irreducible (f := f) ?_ ?_⟩
  · exact differentiable_pi.mpr fun i => by fin_cases i <;> simp [f] <;> fun_prop
  · ext z
    constructor
    · rintro ⟨t,rfl⟩
      change (t*(t^2-1))^2 = t^2*(t^2-1)^2; ring
    · intro h
      change z 1 ^ 2 = z 0 * (z 0 - 1)^2 at h
      by_cases a : z 0 = 1
      · have b : z 1 = 0 := by simpa [a] using h
        refine ⟨1,?_⟩; funext i; fin_cases i <;> simp [f,a,b]
      have hn := sub_ne_zero.mpr a
      have s : (z 1/(z 0 - 1))^2 = z 0 := by rw [div_pow,h,mul_div_cancel_right₀ _ (pow_ne_zero _ hn)]
      refine ⟨z 1/(z 0 - 1),?_⟩
      funext i; fin_cases i
      · exact s
      · change z 1/(z 0 - 1)*((z 1/(z 0 - 1))^2-1) = z 1
        rw [s,div_mul_cancel₀ _ hn]
abbrev IrreducibleNodalImage := example_6_7_2_global

theorem example_6_7_2_local : definition_6_7_1 node ![1,0] := by
  let p : Space 2 := ![1,0]
  let v (t : ℂ) := exp (log t / 2) * (t - 1)
  have d : AnalyticAt ℂ v 1 :=
    (((analyticAt_id.clog (by simp)).div_const).cexp').mul (analyticAt_id.sub analyticAt_const)
  let S (b : ℂ) := {z : Space 2 | z 1 = b * v (z 0)}
  have eqn (b) : EquationsAt p (S b) := by
    rw [show S b = {z : Space 2 | z 1 - b*v (z 0) = 0} by simp [S,sub_eq_zero]]
    apply equation_germ
    filter_upwards [(show Tendsto (fun z : Space 2 => z 0) (𝓝 p) (𝓝 1) from
      (continuous_apply 0).tendsto p).eventually d.eventually_analyticAt] with z hz
    exact (by fun_prop : DifferentiableAt ℂ (fun x : Space 2 => x 1) z).sub
      ((hz.differentiableAt.comp z (by fun_prop : DifferentiableAt ℂ (fun x : Space 2 => x 0) z)).const_mul b)
  have nc (b c : ℂ) (ne : b ≠ c) : ¬ (∀ᶠ z in 𝓝 p, z ∈ S b → z ∈ S c) := by
    intro h
    let L (t : ℂ) : Space 2 := ![t,b*v t]
    have t : ContinuousAt L 1 := continuousAt_pi.mpr fun i => by
      fin_cases i <;> simp [L] <;> fun_prop (disch := exact d.continuousAt)
    have a : L 1 = p := by simp [L,p,v]
    have u : Tendsto L (𝓝 1) (𝓝 p) := by rw [← a]; exact t
    obtain ⟨x,m,k⟩ := ((eventually_mem_nhdsWithin (s := {1}ᶜ) (a := (1:ℂ))).and
      ((u.eventually h).filter_mono nhdsWithin_le_nhds)).exists
    exact ne (mul_right_cancel₀ (show v x ≠ 0 from
      mul_ne_zero (exp_ne_zero _) (sub_ne_zero.mpr m)) (show b*v x = c*v x from k rfl))
  refine ⟨example_6_7_2_global.1.2.2 _ trivial,S 1,S (-1),eqn _,eqn _,?_,
    nc _ _ (by norm_num),nc _ _ (by norm_num)⟩
  filter_upwards [(show ContinuousAt (fun z : Space 2 => z 0) p from (continuous_apply 0).continuousAt).eventually_ne
    (show p 0 ≠ 0 from one_ne_zero)] with z hz
  have r : v (z 0) ^ 2 = z 0 * (z 0 - 1)^2 := by
    unfold v; rw [mul_pow,sq (exp _),← exp_add,add_halves,exp_log hz]
  apply propext
  change z ∈ node ↔ z ∈ S 1 ∪ S (-1)
  simp [node,S,← r,sq_eq_sq_iff_eq_or_eq_neg]
abbrev NodalGermSplits := example_6_7_2_local

theorem example_6_7_2_regular :
    Sing node = {![1,0]} ∧ IsConnected (Reg node) := by
  let P : Space 2 := ![1,0]
  have bad : P ∉ Reg node := fun r =>
    regular_irreducible (example_6_7_2_global.1.2.2 _ trivial) r example_6_7_2_local
  let H (z : Space 2) := z 1 ^ 2 - z 0 * (z 0 - 1)^2
  have d := of_joint isOpen_univ (show DifferentiableOn ℂ H univ by unfold H; fun_prop)
  have reg : Reg node = node \ {P} := by
    ext z
    constructor
    · rintro ⟨k,a⟩
      exact ⟨a.1,fun e => bad ⟨k,(show z = P from e) ▸ a⟩⟩
    rintro ⟨m,q⟩
    have x : z 0 ≠ 1 := by
      intro a
      have b : z 1 = 0 := by simpa [a] using (show z 1 ^ 2 = z 0 * (z 0 - 1)^2 from m)
      exact q (show z = P by funext i; fin_cases i <;> simp [a,b,P])
    have nzpartial : ∃ i, p015_l05 i H z ≠ 0 := by
      by_cases y : z 1 = 0
      · have a : z 0 = 0 := by
          apply (mul_eq_zero.mp (show z 0 * (z 0 - 1)^2 = 0 by rw [← (show z 1 ^ 2 = z 0 * (z 0 - 1)^2 from m),y]; simp)).resolve_right
          exact pow_ne_zero _ (sub_ne_zero.mpr x)
        refine ⟨0,?_⟩
        rw [(p015_l36 d (mem_univ z) 0).1,show slice H z 0 =
          (fun t => z 1 ^ 2 - t * (t-1)^2) by funext t; simp [slice,H]]
        erw [(((hasDerivAt_id' (z 0)).mul
          (((hasDerivAt_id' (z 0)).sub_const 1).pow 2)).const_sub (z 1 ^ 2)).deriv]
        norm_num [a]
      refine ⟨1,?_⟩
      rw [(p015_l36 d (mem_univ z) 1).1,show slice H z 1 =
        (fun t => t ^ 2 - z 0 * (z 0 - 1)^2) by funext t; simp [slice,H]]
      erw [(((hasDerivAt_id' (z 1)).pow 2).sub_const (z 0 * (z 0 - 1)^2)).deriv]
      simp [y]
    obtain ⟨i,t⟩ := nzpartial
    exact ⟨1,from_axis_graph (graph_of_auxiliary isOpen_univ d d (mem_univ z)
      (sub_eq_zero.mpr m) (fun _ _ => id) (fun _ _ => sub_eq_zero.symm) t)⟩
  have m : P ∈ node := by simp [node,P]
  refine ⟨?_,?_⟩
  · change Sing node = {P}
    rw [Sing,p185_l15,reg]
    ext z
    by_cases h : z = P <;> simp [h,m]
  let f (t : ℂ) : Space 2 := ![t^2,t*(t^2-1)]
  have c : Continuous f := continuous_pi fun i => by fin_cases i <;> simp [f] <;> fun_prop
  let T : Set ℂ := {1,-1}
  have u : IsConnected Tᶜ := (show T.Countable by simp [T]).isConnected_compl_of_one_lt_rank
    (by rw [Complex.rank_real_complex]; norm_num)
  have s (t : ℂ) : t ∈ Tᶜ ↔ t^2 ≠ 1 := by
    have e : t^2 = 1 ↔ t = 1 ∨ t = -1 := by
      simpa using (sq_eq_sq_iff_eq_or_eq_neg (a := t) (b := (1:ℂ)))
    simp [T,ne_eq,e]
  have im : f '' Tᶜ = node \ {P} := by
    ext z
    constructor
    · rintro ⟨t,h,rfl⟩
      exact ⟨show (t*(t^2-1))^2 = t^2*(t^2-1)^2 by ring,
        fun e => (s t).mp h (congrFun (show f t = P from e) 0)⟩
    rintro ⟨h,v⟩
    change z 1 ^ 2 = z 0 * (z 0 - 1)^2 at h
    have a : z 0 ≠ 1 := by
      intro a
      have b : z 1 = 0 := by simpa [a] using h
      exact v (show z = P by funext i; fin_cases i <;> simp [a,b,P])
    have nz := sub_ne_zero.mpr a
    have j : (z 1/(z 0 - 1))^2 = z 0 := by rw [div_pow,h,mul_div_cancel_right₀ _ (pow_ne_zero _ nz)]
    refine ⟨z 1/(z 0 - 1),(s _).mpr (fun e => a (j.symm.trans e)),?_⟩
    funext i; fin_cases i
    · exact j
    · change z 1/(z 0 - 1)*((z 1/(z 0 - 1))^2-1) = z 1
      rw [j,div_mul_cancel₀ _ nz]
  rw [reg,← im]; exact u.image _ c.continuousOn
abbrev ConnectedNodalRegularLocus := example_6_7_2_regular

section Propagation
variable {n : ℕ} {W A B : Set (Space n)} {q : Space n}

-- A relative patch propagates in overlapping regular charts; density
-- then takes it through the singular part without using parametrization.
private lemma propagate_patch (a : Subvariety W A) (b : Subvariety W B)
    (c : IsConnected (Reg A)) {T : Set (Space n)} (o : IsOpen T)
    (m : (A ∩ T).Nonempty) (l : A ∩ T ⊆ B) : A ⊆ B := by
  let H := interior {x | x ∈ A → x ∈ B}
  have dense : A ⊆ closure (Reg A) := (lemma_6_5_10_nonempty a (m.mono inter_subset_left)).2.2
  obtain ⟨z,hz,tz⟩ := m
  obtain ⟨y,t,r⟩ := _root_.mem_closure_iff.mp (dense hz) _ o tz
  have first : (Reg A ∩ H).Nonempty :=
    ⟨y,r,interior_maximal (fun _ v u => l ⟨u,v⟩) o t⟩
  have local_step : closure (Reg A ∩ H) ∩ Reg A ⊆ H := by
    rintro p ⟨e,k,h,i,g,d,u⟩
    let x := axes i p
    obtain ⟨s,sp,j⟩ := Metric.mem_nhds_iff.mp d
    have f : DifferentiableOn ℂ g (ball x s) := fun _ m => (j m).1.differentiableWithinAt
    have v : ∀ᶠ w in 𝓝 p, axes i w ∈ ball x s :=
      (axes i).continuous.continuousAt.preimage_mem_nhds (ball_mem_nhds _ sp)
    obtain ⟨w,⟨wx,wi⟩,⟨_,rw'⟩,wh⟩ := mem_closure_iff_nhds.mp e _ (v.and u)
    have ne : (ball x s ∩ g ⁻¹' H).Nonempty :=
      ⟨axes i w,wx,by rw [mem_preimage,wi rw'.1]; exact wh⟩
    have all := exercise_6_5_5 ⟨isOpen_ball,isConnected_ball sp⟩ f
      (fun _ m => a.2.1 (j m).2.1) b (f.continuousOn.isOpen_inter_preimage
        isOpen_ball (show IsOpen H from isOpen_interior)) ne inter_subset_left
      (fun _ m => interior_subset m.2 (j m.1).2.1)
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [v,u] with w wx wi using fun r => by rw [← wi r]; exact all wx
  have cover : Reg A ⊆ H ∪ (closure (Reg A ∩ H))ᶜ :=
    fun _ r => or_iff_not_imp_right.mpr fun e => local_step ⟨not_not.mp e,r⟩
  have incl : Reg A ⊆ B := by
    intro x r
    suffices x ∈ H by obtain ⟨_,u⟩ := r; exact interior_subset this u.1
    by_contra bad
    obtain ⟨w,v,l,k⟩ := c.isPreconnected _ _ isOpen_interior isClosed_closure.isOpen_compl
      cover first ⟨x,r,(cover r).resolve_left bad⟩
    exact k (subset_closure ⟨v,l⟩)
  exact fun _ r => p183_l15 b ⟨a.2.1 r,closure_mono incl (dense r)⟩

theorem exercise_6_7_3_connected (c : IsConnected (Reg A)) : ¬ p193_l15 W A := by
  rintro ⟨a,Y,Z,b,d,e,l,u⟩
  obtain ⟨y,h,m⟩ := Set.not_subset.mp l
  have v : A ∩ (closure Z)ᶜ ⊆ Y := by
    rw [e]
    exact fun _ t => t.1.resolve_right fun i => t.2 (subset_closure i)
  have r := propagate_patch a b c isClosed_closure.isOpen_compl
    ⟨y,by rw [e]; exact Or.inl h,fun k => m (p183_l15 d ⟨b.2.1 h,k⟩)⟩ v
  exact u fun z t => r (by rw [e]; exact Or.inr t)
abbrev ConnectedRegularImpliesIrreducible := @exercise_6_7_3_connected

theorem exercise_6_7_2_connected
    (c : ∀ V ∈ 𝓝 q, ∃ W B, q ∈ W ∧ W ⊆ V ∧ B ⊆ A ∧ Subvariety W B ∧
      B =ᶠ[𝓝 q] A ∧ IsConnected (Reg B)) : ¬ definition_6_7_1 A q := by
  rintro ⟨_,Y,Z,⟨V,F,o,v,d,e⟩,⟨T,G,t,u,g,f⟩,a,l,r⟩
  obtain ⟨W,B,_,s,sub,h,m,k⟩ := c _ ((o.eventually_mem v).and ((t.eventually_mem u).and a))
  have y : Subvariety W (B ∩ Y) := by
    refine ⟨h.1,inter_subset_left.trans h.2.1,fun x w => meet_equations (h.2.2 _ w) ?_⟩
    exact ⟨V,F,o,(s w).1,d,e⟩
  have z : Subvariety W (B ∩ Z) := by
    refine ⟨h.1,inter_subset_left.trans h.2.1,fun x w => meet_equations (h.2.2 _ w) ?_⟩
    exact ⟨T,G,t,(s w).2.1,g,f⟩
  have bad (L R : Set (Space n)) (i : L ⊆ Y ∪ Z)
      (j : ¬ (∀ᶠ x in 𝓝 q, x ∈ L → x ∈ R)) : ¬ B ∩ L ⊆ B ∩ R := by
    intro w
    apply j
    filter_upwards [m,a] with x u v using fun d => (w ⟨Eq.mpr u (Eq.mpr v (i d)),d⟩).2
  apply exercise_6_7_3_connected (W := W) k
  refine ⟨h,_,_,y,z,?_,bad _ _ subset_union_left l,bad _ _ subset_union_right r⟩
  ext x
  exact ⟨fun i => (show x ∈ Y ∨ x ∈ Z from Eq.mp (s (h.2.1 i)).2.2 (sub i)).imp
    (fun t => ⟨i,t⟩) (fun t => ⟨i,t⟩),fun t => t.elim And.left And.left⟩
abbrev ConnectedRepresentativesImplyIrreducibleGerm := @exercise_6_7_2_connected

end Propagation

theorem theorem_6_7_4_iii_bounded {k l : ℕ} {B : Set (Space k)} {D : Set (Space l)}
    {Y : Set (Space k × Space l)} (a : Subvariety (B ×ˢ D) Y)
    (b : Bornology.IsBounded D) (avoid : Disjoint (closure Y) (B ×ˢ frontier D)) :
    properOn Y B Prod.fst := by
  refine ⟨continuous_fst.continuousOn,fun _ h => (a.2.1 h).1,?_⟩
  intro K s c
  have eq : Y ∩ Prod.fst ⁻¹' K = closure Y ∩ (K ×ˢ closure D) := by
    ext y
    refine ⟨fun h => ⟨subset_closure h.1,h.2,subset_closure (a.2.1 h.1).2⟩,?_⟩
    rintro ⟨m,x,t⟩
    have v : y.2 ∈ D := by
      by_contra ne
      exact disjoint_left.mp avoid m ⟨s x,t,fun h => ne (interior_subset h)⟩
    exact ⟨p183_l15 a ⟨⟨s x,v⟩,m⟩,x⟩
  rw [eq]
  exact (c.prod b.isCompact_closure).inter_left isClosed_closure
abbrev ProperBoundedVerticalProjection := @theorem_6_7_4_iii_bounded

theorem exercise_6_7_9_counterexample :
    ∃ X : Set (Space 2), p193_l15 univ X ∧
      ∀ x ∈ X, ∃ f : ℂ → Space 2, Differentiable ℂ f ∧ MapsTo f (ball 0 1) X ∧
        f 0 = 0 ∧ x ∈ f '' ball 0 1 ∧ Function.Injective f := by
  let A (i : Fin 2) := {z : Space 2 | z i = 0}
  have s (i) : Subvariety univ (A i) :=
    single_eqn isOpen_univ (subset_univ _) (fun z => z i) (by fun_prop) (fun _ _ => Iff.rfl)
  refine ⟨A 0 ∪ A 1,⟨single_eqn isOpen_univ (subset_univ _) (fun z => z 0*z 1)
    (by fun_prop) (fun _ _ => mul_eq_zero.symm),_,_,s 0,s 1,rfl,?_,?_⟩,?_⟩
  · exact fun h => one_ne_zero (h (show (![0,1] : Space 2) ∈ A 0 from rfl))
  · exact fun h => one_ne_zero (h (show (![1,0] : Space 2) ∈ A 1 from rfl))
  intro x m
  by_cases a : x = 0
  · refine ⟨fun t => ![0,t],differentiable_pi.mpr (fun i => by
      fin_cases i <;> simp <;> fun_prop),fun _ _ => Or.inl rfl,?_,?_,fun _ _ h => congrFun h 1⟩
    · funext i; fin_cases i <;> rfl
    · refine ⟨0,mem_ball_self one_pos,?_⟩
      subst x; funext i; fin_cases i <;> rfl
  refine ⟨fun t => (2*t) • x,by fun_prop,?_,by simp,⟨1/2,by
    norm_num [mem_ball,norm_div],by norm_num⟩,?_⟩
  · intro t _
    exact m.imp (fun h => by simp [A,show x 0 = 0 from h])
      (fun h => by simp [A,show x 1 = 0 from h])
  · intro t u h
    exact mul_left_cancel₀ (by norm_num : (2:ℂ) ≠ 0) (smul_left_injective ℂ a h)
abbrev DiscChainsDoNotDetectIrreducibility := exercise_6_7_9_counterexample

end Lebl.TastyBitsOfSeveralComplexVariables.Chapter06
