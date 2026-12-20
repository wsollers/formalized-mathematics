import Lebl.TastyBitsOfSeveralComplexVariables.Chapter06.Germs
import Lebl.TastyBitsOfSeveralComplexVariables.Chapter04.Divisors
import Mathlib.Analysis.Analytic.Order
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.RingTheory.Finiteness.Ideal

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter06
open Set Filter Metric Chapter01
open scoped Topology

abbrev p180_l31 := Ideal
abbrev GermIdealConvention := p180_l31
abbrev p180_l33_intersection := @Ideal.mem_sInf
abbrev IntersectionOfIdeals := @p180_l33_intersection
abbrev p180_l33 := @Ideal.span
abbrev IdealGeneratedBy := @p180_l33
abbrev p180_l36 := @Ideal.mem_span_range_iff_exists_fun
abbrev FiniteGeneratorCriterion := @p180_l36
abbrev p180_l37 {R : Type*} [CommRing R] (J : Ideal R) := J.IsPrincipal
abbrev PrincipalIdeal := @p180_l37
abbrev p181_l11 := IsNoetherianRing
abbrev NoetherianConvention := p181_l11
abbrev p181_l40 := @Irreducible
abbrev IrreducibleElement := @p181_l40

variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup H] [NormedSpace ℂ H] {p : E} {q : H}

theorem exercise_6_4_1_a (a : O p) (h : atPoint p a ≠ 0) :
    Ideal.span {a} = ⊤ := Ideal.span_singleton_eq_top.mpr ((exercise_6_1_4 a).mpr h)
abbrev NonzeroValueGeneratesRing := @exercise_6_4_1_a

def pull (F : H → E) (h : Tendsto F (𝓝 q) (𝓝 p))
    (d : ∀ᶠ x in 𝓝 q, DifferentiableAt ℂ F x) : O p →+* O q where
  toFun a := ⟨Germ.map' (lc := 𝓝 q) (fun f => f ∘ F)
      (fun _ _ e => h.eventually e) a.val,by
    obtain ⟨f,t,rfl⟩ := represent a
    exact (germ q (f ∘ F) (((h.eventually t).and d).mono
      fun _ b => b.1.comp _ b.2)).property⟩
  map_zero' := Subtype.ext rfl
  map_one' := Subtype.ext rfl
  map_add' a b := by
    obtain ⟨_,_,rfl⟩ := represent a
    obtain ⟨_,_,rfl⟩ := represent b
    exact Subtype.ext rfl
  map_mul' a b := by
    obtain ⟨_,_,rfl⟩ := represent a
    obtain ⟨_,_,rfl⟩ := represent b
    exact Subtype.ext rfl

def exercise_6_4_3 (F : H → E) (G : E → H) (h : Tendsto F (𝓝 q) (𝓝 p))
    (l : Tendsto G (𝓝 p) (𝓝 q)) (d : ∀ᶠ x in 𝓝 q, DifferentiableAt ℂ F x)
    (c : ∀ᶠ x in 𝓝 p, DifferentiableAt ℂ G x)
    (e : F ∘ G =ᶠ[𝓝 p] id) (r : G ∘ F =ᶠ[𝓝 q] id) : O p ≃+* O q where
  toFun := pull F h d
  invFun := pull G l c
  left_inv a := by
    obtain ⟨f,_,rfl⟩ := represent a
    exact Subtype.ext (show f ∘ F ∘ G =ᶠ[𝓝 p] f from
      e.mono fun _ t => congrArg f t).germ_eq
  right_inv a := by
    obtain ⟨f,_,rfl⟩ := represent a
    exact Subtype.ext (show f ∘ G ∘ F =ᶠ[𝓝 q] f from
      r.mono fun _ t => congrArg f t).germ_eq
  map_add' := map_add _
  map_mul' := map_mul _
abbrev BiholomorphicPullback := @exercise_6_4_3

section Coordinates
variable {n : ℕ} {z : Space n}

def coord (z : Space n) (i : Fin n) : O z :=
  germ z (fun x => x i - z i) (Eventually.of_forall fun _ => by fun_prop)

def maximal (z : Space n) := Ideal.span (range (coord z))

lemma coord_kernel (z : Space n) : maximal z ≤ RingHom.ker (atPoint z) := by
  apply Ideal.span_le.mpr
  rintro _ ⟨i,rfl⟩
  exact RingHom.mem_ker.mpr (show z i - z i = 0 from sub_self _)

theorem exercise_6_4_1_b (a : O z) (h : atPoint z a = 0) : a ∈ maximal z := by
  classical
  obtain ⟨f,t,rfl⟩ := represent a
  change f z = 0 at h
  obtain ⟨r,rp,s⟩ := Metric.mem_nhds_iff.mp t
  let B := ball z r
  let mask (J : Finset (Fin n)) (x : Space n) : Space n := fun i => if i ∈ J then x i else z i
  have maps (J) : MapsTo (mask J) B B := by
    intro x hx
    refine (dist_pi_lt_iff rp).mpr fun i => ?_
    by_cases m : i ∈ J
    · simpa [mask,m] using (dist_pi_lt_iff rp).mp hx i
    · simp [mask,m,rp]
  have dm (J) : Differentiable ℂ (mask J) := differentiable_pi.mpr fun i => by
    by_cases m : i ∈ J <;> simp only [mask,m,ite_true,ite_false] <;> fun_prop
  have df : DifferentiableOn ℂ f B := fun _ hx =>
    (show DifferentiableAt ℂ f _ from s hx).differentiableWithinAt
  have d (J) := df.comp (dm J).differentiableOn (maps J)
  let m : B ∈ 𝓝 z := ball_mem_nhds _ rp
  let A (J) := germ z (f ∘ mask J) ((eventually_mem_set.mpr m).mono fun _ hx =>
    (d J).differentiableAt (isOpen_ball.mem_nhds hx))
  have all (J : Finset (Fin n)) : A J ∈ maximal z := by
    induction J using Finset.induction_on with
    | empty =>
      have e : A ∅ = 0 := Subtype.ext (show f ∘ mask ∅ =ᶠ[𝓝 z] 0 from
        Eventually.of_forall fun x => by simpa [mask] using h).germ_eq
      rw [e]; exact Ideal.zero_mem _
    | @insert i J hi ih =>
      have red : Chapter04.ReducedEquation B {x | x i = z i} (fun x => x i - z i) := by
        refine ⟨by fun_prop,fun _ _ => sub_eq_zero,fun x _ _ e => ?_⟩
        rw [((hasFDerivAt_apply (𝕜 := ℂ) i x).sub_const (z i)).fderiv] at e
        have b := DFunLike.congr_fun e (fun _ => (1 : ℂ))
        simp at b
      have vanish (x) (_ : x ∈ B) (e : x i = z i) :
          (f ∘ mask (insert i J) - f ∘ mask J) x = 0 := by
        apply sub_eq_zero.mpr
        apply congrArg f
        funext j
        by_cases l : j = i
        · subst j; simp [mask,e]
        · simp [mask,l]
      obtain ⟨g,b,e⟩ := Chapter04.divide_reduced isOpen_ball ((d _).sub (d _)) vanish red
      let u := germ z g ((eventually_mem_set.mpr m).mono fun _ hx =>
        b.differentiableAt (isOpen_ball.mem_nhds hx))
      have j : A (insert i J) - A J = coord z i * u :=
        Subtype.ext (e.eventuallyEq_of_mem m).germ_eq
      rw [← sub_add_cancel (A (insert i J)) (A J),j,mul_comm]
      exact (maximal z).add_mem ((maximal z).mul_mem_left _ (Ideal.subset_span
        (mem_range_self i))) ih
  have e : A Finset.univ = germ z f t := Subtype.ext
    (show f ∘ mask Finset.univ =ᶠ[𝓝 z] f from
      Eventually.of_forall fun x => by simp [mask]).germ_eq
  exact e ▸ all Finset.univ
abbrev CoordinateGeneration := @exercise_6_4_1_b

theorem exercise_6_4_1_c (z : Space n) : (maximal z).IsMaximal ∧
    ∀ J : Ideal (O z), J ≠ ⊤ → J ≤ maximal z := by
  have u {J : Ideal (O z)} (x : O z) (m : x ∈ J) (h : x ∉ maximal z) : J = ⊤ :=
    J.eq_top_of_isUnit_mem m ((exercise_6_1_4 x).mpr (mt (exercise_6_4_1_b x) h))
  refine ⟨Ideal.isMaximal_iff.mpr ⟨fun h => ?_,fun J x _ h m => ?_⟩,?_⟩
  · simpa using RingHom.mem_ker.mp (coord_kernel z h)
  · rw [u x m h]; trivial
  · exact fun J h x m => Classical.byContradiction fun b => h (u x m b)
abbrev UniqueMaximalIdeal := @exercise_6_4_1_c

theorem exercise_6_4_5 (hn : 2 ≤ n) (z : Space n) : ¬ IsPrincipalIdealRing (O z) := by
  intro h
  obtain ⟨a,e⟩ := (h.principal (maximal z)).principal
  have v : atPoint z a = 0 := RingHom.mem_ker.mp (coord_kernel z (by
    rw [e]; exact Ideal.mem_span_singleton_self a))
  obtain ⟨f,d,rfl⟩ := represent a
  have eq (i) : ∀ᶠ x in 𝓝 z, f x = 0 → x i = z i := by
    have j : coord z i ∈ maximal z := Ideal.subset_span (mem_range_self i)
    rw [e,Ideal.mem_span_singleton] at j
    obtain ⟨b,k⟩ := j
    obtain ⟨g,t,rfl⟩ := represent b
    have l : (fun x : Space n => x i - z i) =ᶠ[𝓝 z] f*g :=
      Germ.coe_eq.mp (congrArg Subtype.val k)
    filter_upwards [l] with x hx
    intro u
    exact sub_eq_zero.mp (by simpa [u] using hx)
  obtain ⟨r,rp,s⟩ := Metric.mem_nhds_iff.mp d
  have df : DifferentiableOn ℂ f (ball z r) := fun _ hx =>
    (show DifferentiableAt ℂ f _ from s hx).differentiableWithinAt
  apply exercise_1_2_21 hn isOpen_ball (of_joint isOpen_ball df) (mem_ball_self rp) v
  filter_upwards [eventually_mem_nhdsWithin,
    (eventually_all.mpr eq).filter_mono nhdsWithin_le_nhds] with x ne hx
  exact fun m => ne (funext fun i => hx i m)
abbrev HigherDimensionalNonprincipal := @exercise_6_4_5
end Coordinates

section Plane
def parameter (p : ℂ) : O p :=
  germ p (fun z => z-p) (Eventually.of_forall fun _ => by fun_prop)

private lemma factor {p : ℂ} (a : O p) (h : a ≠ 0) :
    ∃ k : ℕ, Ideal.span {a} = Ideal.span {parameter p ^ k} := by
  obtain ⟨f,d,rfl⟩ := represent a
  have u := Complex.analyticAt_iff_eventually_differentiableAt.mpr d
  have ne : analyticOrderAt f p ≠ ⊤ := fun m => h (Subtype.ext
    (show f =ᶠ[𝓝 p] 0 from analyticOrderAt_eq_top.mp m).germ_eq)
  obtain ⟨g,b,c,e⟩ := u.analyticOrderAt_ne_top.mp ne
  let v := germ p g (Complex.analyticAt_iff_eventually_differentiableAt.mp b)
  have hv : IsUnit v := (exercise_6_1_4 v).mpr c
  have eq : germ p f d = parameter p ^ analyticOrderNatAt f p * v := by
    apply Subtype.ext
    have hm := map_pow (Germ.coeRingHom (R := ℂ) (𝓝 p)) (fun z => z-p) (analyticOrderNatAt f p)
    change (f : Germ (𝓝 p) ℂ) = ((Germ.coeRingHom (𝓝 p)) (fun z => z-p)) ^ _ * (g : Germ (𝓝 p) ℂ)
    rw [← hm]
    exact e.germ_eq
  exact ⟨_,by rw [eq,Ideal.span_singleton_mul_right_unit hv]⟩

theorem exercise_6_4_2 (p : ℂ) (J : Ideal (O p)) (h : J ≠ ⊥) :
    ∃ k : ℕ, J = Ideal.span {parameter p ^ k} := by
  classical
  obtain ⟨a,m,b⟩ := J.ne_bot_iff.mp h
  obtain ⟨j,e⟩ := factor a b
  have somePower : ∃ k : ℕ, parameter p ^ k ∈ J :=
    ⟨j,(Ideal.span_singleton_le_iff_mem J).mp (e ▸ (Ideal.span_singleton_le_iff_mem J).mpr m)⟩
  refine ⟨Nat.find somePower,le_antisymm ?_
    ((Ideal.span_singleton_le_iff_mem J).mpr (Nat.find_spec somePower))⟩
  intro x hx
  by_cases z : x = 0
  · rw [z]; exact Ideal.zero_mem _
  obtain ⟨l,t⟩ := factor x z
  have hl : parameter p ^ l ∈ J :=
    (Ideal.span_singleton_le_iff_mem J).mp (t ▸ (Ideal.span_singleton_le_iff_mem J).mpr hx)
  rw [← (Ideal.span_singleton_le_iff_mem (Ideal.span {parameter p ^ Nat.find somePower})),t,Ideal.span_singleton_le_span_singleton]
  exact pow_dvd_pow _ (Nat.find_min' somePower hl)
abbrev LeastOrderGenerator := exercise_6_4_2

lemma planePID (p : ℂ) : IsPrincipalIdealRing (O p) := by
  constructor
  intro J
  by_cases h : J = ⊥
  · exact ⟨0,by rw [h,Submodule.span_zero_singleton]⟩
  exact ⟨by obtain ⟨k,e⟩ := exercise_6_4_2 p J h; exact ⟨_,e⟩⟩

theorem p181_l14 (p : ℂ) : IsNoetherianRing (O p) := by
  letI := planePID p
  infer_instance
abbrev PlaneNoetherian := p181_l14

theorem exercise_6_4_6 (p : ℂ) : IsDomain (O p) ∧ UniqueFactorizationMonoid (O p) := by
  letI : Nontrivial (O p) := ⟨⟨0,1,fun e =>
    zero_ne_one (show (0:ℂ) = 1 from congrArg (atPoint p) e)⟩⟩
  letI : NoZeroDivisors (O p) := by
    constructor
    intro a b e
    obtain ⟨f,d,rfl⟩ := represent a
    obtain ⟨g,t,rfl⟩ := represent b
    have l : f*g =ᶠ[𝓝 p] 0 := Germ.coe_eq.mp (congrArg Subtype.val e)
    have r := (analyticOrderAt_eq_top (f := f*g) (z₀ := p)).mpr l
    rw [analyticOrderAt_mul (Complex.analyticAt_iff_eventually_differentiableAt.mpr d)
      (Complex.analyticAt_iff_eventually_differentiableAt.mpr t),ENat.add_eq_top] at r
    exact r.imp (fun h => Subtype.ext (show f =ᶠ[𝓝 p] 0 from analyticOrderAt_eq_top.mp h).germ_eq)
      (fun h => Subtype.ext (show g =ᶠ[𝓝 p] 0 from analyticOrderAt_eq_top.mp h).germ_eq)
  letI := NoZeroDivisors.to_isDomain (O p)
  letI := planePID p
  exact ⟨inferInstance,inferInstance⟩
abbrev PlaneFactorial := exercise_6_4_6
end Plane

theorem p181_l26 {R S : Type} [CommRing R] [CommRing S] [IsNoetherianRing R]
    (i : R →+* S) (J : Ideal S) (P : R) (m : i P ∈ J)
    (divide : ∀ f ∈ J, ∃ q : S, ∃ r : R, f = q * i P + i r) : J.FG := by
  let I := J.comap i
  have e : I.map i = J := by
    refine le_antisymm (Ideal.map_le_iff_le_comap.mpr le_rfl) ?_
    intro f h
    obtain ⟨q,r,t⟩ := divide f h
    have hr : i r ∈ J := by
      rw [t] at h
      simpa using J.sub_mem h (J.mul_mem_left q m)
    rw [t]
    exact (I.map i).add_mem ((I.map i).mul_mem_left _ (Ideal.mem_map_of_mem i
      (show P ∈ I from m))) (Ideal.mem_map_of_mem i (show r ∈ I from hr))
  rw [← e]
  exact Ideal.FG.map (IsNoetherian.noetherian I) i
abbrev NoetherianContractionStep := @p181_l26

end Lebl.TastyBitsOfSeveralComplexVariables.Chapter06
