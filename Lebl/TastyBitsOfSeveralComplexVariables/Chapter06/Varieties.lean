import Lebl.TastyBitsOfSeveralComplexVariables.Chapter06.Ideals
import Lebl.TastyBitsOfSeveralComplexVariables.Chapter03.RealForms
import Mathlib.RingTheory.Ideal.Quotient.Defs

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter06
open Set Metric Filter Chapter01
open scoped Topology

variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup H] [NormedSpace ℂ H]
  {U X Y : Set E} {p : E}

def EquationsAt (p : E) (X : Set E) :=
  ∃ (V : Set E) (F : Set (E → ℂ)), IsOpen V ∧ p ∈ V ∧
    (∀ f ∈ F, DifferentiableOn ℂ f V) ∧ ∀ x ∈ V, x ∈ X ↔ ∀ f ∈ F, f x = 0

def definition_6_5_1 (U X : Set E) := IsOpen U ∧ X ⊆ U ∧ ∀ p ∈ U, EquationsAt p X
abbrev Subvariety (U X : Set E) := definition_6_5_1 U X

def p182_l42 (U X : Set E) := Subvariety U X ∧ X.Nonempty ∧ X ⊂ U
abbrev ProperSubvariety := @p182_l42

def p183_l12 (U X : Set E) := IsOpen U ∧ X ⊆ U ∧ ∀ p ∈ X, EquationsAt p X
abbrev LocalVariety (U X : Set E) := p183_l12 U X

lemma eqns {ι : Type} (o : IsOpen U) (s : X ⊆ U) (f : ι → E → ℂ)
    (d : ∀ i, DifferentiableOn ℂ (f i) U)
    (e : ∀ x ∈ U, x ∈ X ↔ ∀ i, f i x = 0) : Subvariety U X := by
  refine ⟨o,s,fun p hp => ⟨U,range f,o,hp,?_,?_⟩⟩
  · rintro _ ⟨i,rfl⟩; exact d i
  · intro x hx; simp only [Set.forall_mem_range]; exact e x hx

lemma single_eqn (o : IsOpen U) (s : X ⊆ U) (f : E → ℂ)
    (d : DifferentiableOn ℂ f U) (e : ∀ x ∈ U, x ∈ X ↔ f x = 0) : Subvariety U X :=
  eqns o s (fun _ : Unit => f) (fun _ => d) fun x hx => by simpa using e x hx

theorem example_6_5_2 (n : ℕ) : Subvariety univ ({0} : Set (Space n)) ∧
    Subvariety univ (univ : Set (Space n)) ∧ Subvariety univ (∅ : Set (Space n)) := by
  refine ⟨eqns isOpen_univ (subset_univ _) (fun i x => x i) (fun i => by fun_prop)
    (fun x _ => ?_),single_eqn isOpen_univ (subset_univ _) 0 (differentiableOn_const 0)
      (by simp),single_eqn isOpen_univ (subset_univ _) 1 (differentiableOn_const 1) (by simp)⟩
  exact ⟨fun h i => by simp [show x = 0 from h],fun h => funext h⟩
abbrev PointWholeAndEmpty := example_6_5_2

theorem example_6_5_3 : Subvariety {z : Space 2 | z 0 ≠ 0}
    {z : Space 2 | z 0 ≠ 0 ∧ z 1 = Complex.exp (1/z 0)} := by
  refine single_eqn (isOpen_ne_fun (continuous_apply _) continuous_const)
    (fun _ h => h.1) (fun z => z 1 - Complex.exp (1/z 0)) ?_ ?_
  · simp only [one_div]
    apply DifferentiableOn.sub (by fun_prop)
    apply DifferentiableOn.cexp
    exact DifferentiableOn.inv (by fun_prop) (fun _ h => h)
  · intro x hx; simp [show x 0 ≠ 0 from hx,sub_eq_zero]
abbrev EssentialGraph := example_6_5_3

theorem p183_l14 (o : IsOpen U) (s : X ⊆ U) :
    LocalVariety U X ↔ ∃ V, V ⊆ U ∧ Subvariety V X := by
  constructor
  · intro h
    let V := U ∩ {x | EquationsAt x X}
    refine ⟨V,inter_subset_left,?_,fun x m => ⟨s m,h.2.2 _ m⟩,fun _ m => m.2⟩
    apply isOpen_iff_mem_nhds.mpr
    rintro p ⟨hp,W,F,w,q,d,e⟩
    filter_upwards [o.mem_nhds hp,w.mem_nhds q] with y hy t using ⟨hy,W,F,w,t,d,e⟩
  · rintro ⟨V,_,h⟩
    exact ⟨o,s,fun x m => h.2.2 x (h.2.1 m)⟩
abbrev LocalIffAnalyticInSomeNeighborhood := @p183_l14

theorem p183_l15 (h : Subvariety U X) : U ∩ closure X ⊆ X := by
  rintro p ⟨m,c⟩
  obtain ⟨V,F,o,t,d,e⟩ := h.2.2 p m
  refine (e p t).mpr fun f hf => ?_
  by_contra l
  have n := (d f hf).continuousOn.continuousAt (o.mem_nhds t)
  obtain ⟨x,⟨a,b⟩,j⟩ := mem_closure_iff_nhds.mp c _ (inter_mem (o.mem_nhds t) (n.eventually_ne l))
  exact b ((e _ a).mp j _ hf)
abbrev RelativelyClosedVariety := @p183_l15

theorem example_6_5_3_maximal {U : Set (Space 2)}
    (h : Subvariety U {z | z 0 ≠ 0 ∧ z 1 = Complex.exp (1/z 0)}) :
    U ⊆ {z | z 0 ≠ 0} := by
  intro z m
  change z 0 ≠ 0
  intro e
  let L (t : ℂ) : Space 2 := ![0,t]
  have c : Continuous L := continuous_pi fun i => by fin_cases i <;> simp [L] <;> fun_prop
  have b : L (z 1) = z := by funext i; fin_cases i; exact e.symm; rfl
  obtain ⟨a,na,ma⟩ := ((eventually_mem_nhdsWithin (s := {z 1}ᶜ) (a := z 1)).and
    ((c.continuousAt.eventually (h.1.eventually_mem (show L (z 1) ∈ U by rw [b]; exact m))).filter_mono nhdsWithin_le_nhds)).exists
  obtain ⟨w,nw,mw⟩ : ∃ w : ℂ, w ≠ 0 ∧ L w ∈ U := by
    by_cases v : z 1 = 0
    · exact ⟨a,by simpa [v] using na,ma⟩
    exact ⟨_,v,by rw [b]; exact m⟩
  apply (p183_l15 h (show L w ∈ U ∩ closure _ from ⟨mw,?_⟩)).1 rfl
  rw [Metric.mem_closure_iff]
  intro ε hp
  obtain ⟨k,hk⟩ := exists_nat_gt ((ε⁻¹ + ‖Complex.log w‖)/(2*Real.pi))
  let t := Complex.log w + (k:ℂ) * (2 * Real.pi * Complex.I)
  have lt : ε⁻¹ < ‖t‖ := by
    have i := (div_lt_iff₀ (by positivity : 0 < 2*Real.pi)).mp hk
    have n := norm_sub_le t (Complex.log w)
    rw [show t - Complex.log w = (k:ℂ) * (2 * Real.pi * Complex.I) by
      unfold t; abel,norm_mul,norm_mul,norm_mul,Complex.norm_I,mul_one,
      Complex.norm_natCast,Complex.norm_ofNat,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos Real.pi_pos] at n
    linarith
  have nz : t ≠ 0 := norm_pos_iff.mp ((inv_pos.mpr hp).trans lt)
  have exp : Complex.exp t = w := by
    rw [show t = Complex.log w + k • (2 * Real.pi * Complex.I : ℂ) by
      rw [nsmul_eq_mul],Complex.exp_add,Complex.exp_nsmul,Complex.exp_two_pi_mul_I,
      one_pow,mul_one,Complex.exp_log nw]
  refine ⟨![t⁻¹,w],⟨inv_ne_zero nz,?_⟩,(dist_pi_lt_iff hp).mpr ?_⟩
  · change w = Complex.exp (1/t⁻¹)
    rw [one_div,inv_inv,exp]
  · intro i
    fin_cases i
    · change dist (0:ℂ) t⁻¹ < ε
      rw [dist_zero_left,norm_inv]
      simpa using inv_strictAnti₀ (inv_pos.mpr hp) lt
    · exact (dist_self w).trans_lt hp
abbrev EssentialGraphMaximalAmbient := @example_6_5_3_maximal

theorem p183_l16 :
    let X := {x : Space 2 | x 0 = 0 ∧ ‖x 1‖ < 1}
    LocalVariety univ X ∧ ¬ Subvariety univ X ∧ Subvariety (UnitBall 2) X := by
  intro X
  have o : IsOpen (UnitBall 2) := by
    unfold UnitBall p014_l16 p014_l09
    exact isOpen_lt (by unfold p013_l45; fun_prop) continuous_const
  have m (x : Space 2) (a : x 0 = 0) : x ∈ UnitBall 2 ↔ ‖x 1‖ < 1 := by
    simp [UnitBall,p014_l16,p014_l09,p013_l45,Fin.sum_univ_two,a,Real.sqrt_sq (norm_nonneg _)]
  have s : Subvariety (UnitBall 2) X := single_eqn o
    (fun x h => (m x h.1).mpr h.2) (fun x => x 0) (by fun_prop)
    (fun x h => ⟨fun a => a.1,fun a => ⟨a,(m x a).mp h⟩⟩)
  refine ⟨(p183_l14 isOpen_univ (subset_univ _)).mpr ⟨_,subset_univ _,s⟩,fun h => ?_,s⟩
  let L (t : ℂ) : Space 2 := ![0,t]
  have c : Continuous L := continuous_pi fun i => by fin_cases i <;> simp [L] <;> fun_prop
  have j : (1 : ℂ) ∈ closure (ball 0 1) := by
    rw [closure_ball _ one_ne_zero]; simp [mem_closedBall]
  have k : L 1 ∈ closure X := closure_mono (show L '' ball 0 1 ⊆ X by
    rintro _ ⟨t,mt,rfl⟩; simpa [X,L,mem_ball] using mt) (mem_closure_image c.continuousAt j)
  have b := (p183_l15 h ⟨trivial,k⟩).2
  simp [L] at b
abbrev OpenAxisDisc := p183_l16

theorem exercise_6_5_5 {D : Set H} (u : Chapter00.Domain D)
    {f : H → E} (d : DifferentiableOn ℂ f D) (s : MapsTo f D U) (h : Subvariety U X)
    {W : Set H} (o : IsOpen W) (a : W.Nonempty) (b : W ⊆ D) (m : MapsTo f W X) :
    MapsTo f D X := by
  let T := interior (f ⁻¹' X)
  suffices D ⊆ T from fun _ hx => interior_subset (s := f ⁻¹' X) (this hx)
  obtain ⟨w,hw⟩ := a
  refine u.2.isPreconnected.subset_of_closure_inter_subset isOpen_interior
    ⟨w,b hw,interior_maximal m o hw⟩ ?_
  rintro x ⟨l,i⟩
  obtain ⟨V,F,v,y,dF,e⟩ := h.2.2 _ (s i)
  obtain ⟨r,rp,j⟩ := Metric.mem_nhds_iff.mp (inter_mem (u.1.mem_nhds i)
    ((d.continuousOn.continuousAt (u.1.mem_nhds i)).preimage_mem_nhds (v.mem_nhds y)))
  obtain ⟨z,hz,t⟩ := _root_.mem_closure_iff.mp l _ isOpen_ball (mem_ball_self rp)
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [ball_mem_nhds x rp] with q hq
  refine (e _ (j hq).2).mpr fun g hg => ?_
  have k : DifferentiableOn ℂ (g ∘ f) (ball x r) :=
    (dF _ hg).comp (d.mono fun _ l => (j l).1) fun _ l => (j l).2
  refine Chapter03.extend_germ ⟨isOpen_ball,(convex_ball x r).isConnected ⟨z,hz⟩⟩
    k (differentiableOn_const (0 : ℂ)) hz ?_ hq
  filter_upwards [isOpen_ball.mem_nhds hz,mem_interior_iff_mem_nhds.mp t] with w a b
  exact (e _ (j a).2).mp b _ hg
abbrev AnalyticTargetIdentity := @exercise_6_5_5

def p183_l30 (p : E) (X : Set E) : Ideal (O p) where
  carrier := {a | ((fun x => x ∈ X) : Germ (𝓝 p) Prop) ≤ p168_l35 a.val}
  zero_mem' := show ∀ᶠ x in 𝓝 p, x ∈ X → (0:ℂ) = 0 from Eventually.of_forall fun _ _ => rfl
  add_mem' := by
    intro a b
    obtain ⟨f,d,rfl⟩ := represent a
    obtain ⟨g,c,rfl⟩ := represent b
    change (∀ᶠ x in 𝓝 p, x ∈ X → f x = 0) → (∀ᶠ x in 𝓝 p, x ∈ X → g x = 0) →
      ∀ᶠ x in 𝓝 p, x ∈ X → f x + g x = 0
    intro h k
    filter_upwards [h,k] with x u v using fun t => by rw [u t,v t,add_zero]
  smul_mem' := by
    intro a b
    obtain ⟨f,d,rfl⟩ := represent a
    obtain ⟨g,c,rfl⟩ := represent b
    change (∀ᶠ x in 𝓝 p, x ∈ X → g x = 0) → ∀ᶠ x in 𝓝 p, x ∈ X → f x*g x = 0
    exact fun h => h.mono fun _ u t => by rw [u t,mul_zero]
abbrev VanishingIdeal (p : E) (X : Set E) := p183_l30 p X

lemma mem_van {f : E → ℂ} {d : ∀ᶠ x in 𝓝 p, DifferentiableAt ℂ f x} :
    germ p f d ∈ VanishingIdeal p X ↔ ∀ᶠ x in 𝓝 p, x ∈ X → f x = 0 := Iff.rfl

theorem p183_l40 (h : X =ᶠ[𝓝 p] Y) : VanishingIdeal p X = VanishingIdeal p Y := by
  ext a
  change (((fun x => x ∈ X) : Germ (𝓝 p) Prop) ≤ p168_l35 a.val) ↔
    (((fun x => x ∈ Y) : Germ (𝓝 p) Prop) ≤ p168_l35 a.val)
  have e : (fun x => x ∈ X) =ᶠ[𝓝 p] (fun x => x ∈ Y) := h
  rw [e.germ_eq]
abbrev VanishingDependsOnSetGerm := @p183_l40

theorem p184_l22 {ι : Type} (f : ι → O p) :
    Ideal.span (range f) = VanishingIdeal p X ↔
      (∀ i, f i ∈ VanishingIdeal p X) ∧
      ∀ a ∈ VanishingIdeal p X, a ∈ Ideal.span (range f) := by
  rw [le_antisymm_iff,Ideal.span_le,Set.range_subset_iff]
  exact Iff.rfl
abbrev DefiningGerms := @p184_l22

structure Presentation (p : E) (J : Ideal (O p)) (ι : Type) [Fintype ι] where
  f : ι → E → ℂ
  d : ∀ i, ∀ᶠ x in 𝓝 p, DifferentiableAt ℂ (f i) x
  span : Ideal.span (range (fun i => germ p (f i) (d i))) = J

variable {ι κ : Type} [Fintype ι] [Fintype κ] {J : Ideal (O p)}

def p183_l46 (A : Presentation p J ι) : Set E := {z | ∀ i, A.f i z = 0}
abbrev PresentedZeros (A : Presentation p J ι) := p183_l46 A

theorem p183_l49 (A : Presentation p J ι) (X : Set E) :
    J ≤ VanishingIdeal p X ↔ ∀ᶠ x in 𝓝 p, x ∈ X → x ∈ PresentedZeros A := by
  have l : J ≤ VanishingIdeal p X ↔ ∀ i, germ p (A.f i) (A.d i) ∈ VanishingIdeal p X := by
    conv_lhs => rw [← A.span,Ideal.span_le]
    exact Set.range_subset_iff
  rw [l]
  simp only [mem_van]
  constructor
  · intro h
    exact (eventually_all.mpr h).mono fun _ e t i => e i t
  · exact fun h i => h.mono fun _ e t => e t i
abbrev FiniteZeroAdjunction := @p183_l49

theorem exercise_6_5_1 (A : Presentation p J ι) (B : Presentation p J κ) :
    PresentedZeros A =ᶠ[𝓝 p] PresentedZeros B := by
  have a := (p183_l49 A (PresentedZeros A)).mpr (Eventually.of_forall fun _ => id)
  have b := (p183_l49 B (PresentedZeros B)).mpr (Eventually.of_forall fun _ => id)
  filter_upwards [(p183_l49 B _).mp a,(p183_l49 A _).mp b] with x u v using propext ⟨u,v⟩
abbrev GeneratorIndependentZeroGerm := @exercise_6_5_1

def FiniteCut (p : E) (X : Set E) :=
  ∃ (k : ℕ) (f : Fin k → E → ℂ),
    (∀ i, ∀ᶠ x in 𝓝 p, DifferentiableAt ℂ (f i) x) ∧
      ∀ᶠ x in 𝓝 p, x ∈ X ↔ ∀ i, f i x = 0

theorem exercise_6_5_2_finite (h : FiniteCut p X)
    (A : Presentation p (VanishingIdeal p X) ι) : X =ᶠ[𝓝 p] PresentedZeros A := by
  obtain ⟨k,f,d,e⟩ := h
  have t := (p183_l49 A (PresentedZeros A)).mpr (Eventually.of_forall fun _ => id)
  have s (i) : ∀ᶠ x in 𝓝 p, x ∈ PresentedZeros A → f i x = 0 :=
    mem_van.mp (t (show germ p (f i) (d i) ∈ VanishingIdeal p X from
      mem_van.mpr (e.mono fun _ a m => (a.mp m) i)))
  filter_upwards [e,eventually_all.mpr s,(p183_l49 A X).mp le_rfl] with x j b a
  exact propext ⟨a,fun m => j.mpr fun i => b i m⟩
abbrev RecoverFiniteEquationGerm := @exercise_6_5_2_finite

theorem exercise_6_5_3_inclusion (A : Presentation p J ι) :
    J ≤ VanishingIdeal p (PresentedZeros A) :=
  (p183_l49 A _).mpr (Eventually.of_forall fun _ => id)
abbrev VanishingContainsPresentedIdeal := @exercise_6_5_3_inclusion

abbrev p184_l27 := @Ideal.radical
abbrev RadicalOfIdeal := @p184_l27

theorem p184_l32_easy (A : Presentation p J ι) :
    J.radical ≤ VanishingIdeal p (PresentedZeros A) := by
  intro a h
  obtain ⟨f,d,rfl⟩ := represent a
  obtain ⟨m,t⟩ := Ideal.mem_radical_iff.mp h
  have v := exercise_6_5_3_inclusion A t
  change (((fun x => x ∈ PresentedZeros A) : Germ (𝓝 p) Prop) ≤
    p168_l35 (((f : Germ (𝓝 p) ℂ))^m)) at v
  rw [← Germ.coe_pow] at v
  change ∀ᶠ x in 𝓝 p, x ∈ PresentedZeros A → f x ^ m = 0 at v
  exact mem_van.mpr (v.mono fun _ b c => eq_zero_of_pow_eq_zero (b c))
abbrev RadicalVanishes := @p184_l32_easy

theorem example_6_5_4 :
    let z := (0 : Space 2)
    let J := Ideal.span ({coord z 0 ^ 2,coord z 1 ^ 2} : Set (O z))
    {x : Space 2 | x 0 ^ 2 = 0 ∧ x 1 ^ 2 = 0} = {z} ∧
      J < VanishingIdeal z {z} ∧ J.radical = maximal z ∧ VanishingIdeal z {z} = maximal z := by
  intro z J
  have e : VanishingIdeal z {z} = maximal z := by
    ext a
    obtain ⟨f,d,rfl⟩ := represent a
    rw [mem_van]
    exact ⟨fun h => exercise_6_4_1_b _ (h.self_of_nhds rfl),fun h =>
      Eventually.of_forall fun x hx => by
        obtain rfl : x = z := hx
        exact RingHom.mem_ker.mp (coord_kernel _ h)⟩
  have l : J ≤ maximal z := by
    refine Ideal.span_le.mpr ?_
    rintro _ (rfl|h)
    · rw [sq]; exact (maximal z).mul_mem_left _ (Ideal.subset_span (mem_range_self _))
    · rw [mem_singleton_iff] at h
      rw [h,sq]; exact (maximal z).mul_mem_left _ (Ideal.subset_span (mem_range_self _))
  have r : J.radical = maximal z := by
    refine le_antisymm ((exercise_6_4_1_c z).1.isPrime.radical_le_iff.mpr l)
      (Ideal.span_le.mpr ?_)
    rintro _ ⟨i,rfl⟩
    exact Ideal.mem_radical_iff.mpr ⟨2,Ideal.subset_span (by fin_cases i <;> simp)⟩
  rw [e]
  refine ⟨?_,lt_of_le_not_ge l ?_,r,rfl⟩
  · ext x
    simp only [mem_setOf_eq,mem_singleton_iff]
    refine ⟨fun h => ?_,fun h => by simp [h,z]⟩
    funext i
    fin_cases i
    · exact eq_zero_of_pow_eq_zero h.1
    · exact eq_zero_of_pow_eq_zero h.2
  · intro u
    obtain ⟨a,b,eq⟩ := Ideal.mem_span_pair.mp (u (show coord z 0 ∈ maximal z from
      Ideal.subset_span (mem_range_self _)))
    obtain ⟨f,d,rfl⟩ := represent a
    obtain ⟨g,_,rfl⟩ := represent b
    rw [sq,sq] at eq
    have t : ∀ᶠ x in 𝓝 z, f x * ((x 0-z 0)*(x 0-z 0)) +
        g x * ((x 1-z 1)*(x 1-z 1)) = x 0-z 0 :=
      Germ.coe_eq.mp (congrArg Subtype.val eq)
    let L (w : ℂ) : Space 2 := ![w,0]
    have c : Continuous L := continuous_pi fun i => by fin_cases i <;> simp [L] <;> fun_prop
    have zero : L 0 = z := by funext i; fin_cases i <;> rfl
    have lim : Tendsto L (𝓝 0) (𝓝 z) := zero ▸ c.tendsto 0
    have h : Tendsto (fun w => f (L w) * w) (𝓝 (0:ℂ)) (𝓝 0) := by
      simpa using (d.self_of_nhds.continuousAt.tendsto.comp lim).mul tendsto_id
    obtain ⟨w,nw,v,y⟩ := (eventually_mem_nhdsWithin.and
      (((lim.eventually t).and (h.eventually (isClosed_singleton.isOpen_compl.eventually_mem
        (show (0:ℂ) ∈ ({1} : Set ℂ)ᶜ from zero_ne_one)))).filter_mono
          (nhdsWithin_le_nhds (s := {(0:ℂ)}ᶜ)))).exists
    apply y
    apply mul_right_cancel₀ (show w ≠ 0 from nw)
    simpa [L,z,mul_assoc] using v
abbrev SquaredCoordinatesLoseTheIdeal := example_6_5_4

def p184_l59 (p : E) (X : Set E) := O p ⧸ VanishingIdeal p X
abbrev LocalFunctionRing := @p184_l59

theorem p184_l60 {f g : E → ℂ} {d : ∀ᶠ x in 𝓝 p, DifferentiableAt ℂ f x}
    {c : ∀ᶠ x in 𝓝 p, DifferentiableAt ℂ g x} :
    Ideal.Quotient.mk (VanishingIdeal p X) (germ p f d) =
      Ideal.Quotient.mk (VanishingIdeal p X) (germ p g c) ↔
      ∀ᶠ x in 𝓝 p, x ∈ X → f x = g x := by
  rw [Ideal.Quotient.mk_eq_mk_iff_sub_mem]
  change (∀ᶠ x in 𝓝 p, x ∈ X → f x - g x = 0) ↔ _
  simp only [sub_eq_zero]
abbrev QuotientEqualityOnGerm := @p184_l60

end Lebl.TastyBitsOfSeveralComplexVariables.Chapter06
