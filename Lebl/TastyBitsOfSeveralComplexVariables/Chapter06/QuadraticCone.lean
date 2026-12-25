import Lebl.TastyBitsOfSeveralComplexVariables.Chapter06.Factorial
import Lebl.TastyBitsOfSeveralComplexVariables.Chapter06.Hypervarieties
import Lebl.TastyBitsOfSeveralComplexVariables.Chapter06.Components
import Lebl.TastyBitsOfSeveralComplexVariables.Chapter06.Parameters
import Mathlib.Analysis.Convex.Contractible
import Mathlib.RingTheory.UniqueFactorizationDomain.GCDMonoid

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter06
open Set Filter Metric Chapter01
open scoped Topology

namespace QuadraticCone

def surface := {z : Space 3 | z 0 * z 2 = z 1 ^ 2}

def parametrization (w : Space 2) : Space 3 := ![w 0 ^ 2, w 0 * w 1, w 1 ^ 2]

lemma member (w) : parametrization w ∈ surface := (mul_pow _ _ _).symm

lemma even (w) : parametrization (-w) = parametrization w := by
  simp [parametrization]

lemma origin : parametrization 0 = 0 := by
  funext i
  fin_cases i <;> simp [parametrization]

lemma uniqueZero {w} (h : parametrization w = 0) : w = 0 := by
  have first : w 0 ^ 2 = 0 := congrFun h 0
  have last : w 1 ^ 2 = 0 := congrFun h 2
  funext i
  fin_cases i
  · exact eq_zero_of_pow_eq_zero first
  exact eq_zero_of_pow_eq_zero last

lemma onto {z} (h : z ∈ surface) : ∃ w, parametrization w = z := by
  obtain ⟨s,a⟩ := IsAlgClosed.exists_pow_nat_eq (z 0) zero_lt_two
  obtain ⟨t,b⟩ := IsAlgClosed.exists_pow_nat_eq (z 2) zero_lt_two
  have eq : (s * t) ^ 2 = z 1 ^ 2 := by rw [mul_pow,a,b];exact h
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp eq with same|opp
  · refine ⟨![s,t],?_⟩
    funext i
    fin_cases i <;> simp [parametrization,a,b,same]
  refine ⟨![s,-t],?_⟩
  funext i
  fin_cases i <;> simp [parametrization,a,b,opp]

lemma smoothMap : Differentiable ℂ parametrization := by
  apply differentiable_pi.mpr
  intro i
  fin_cases i <;> simp [parametrization] <;> fun_prop

lemma analytic : Subvariety univ surface ∧ PureDimension surface 2 := by
  let f := fun z : Space 3 => z 0 * z 2 - z 1 ^ 2
  obtain ⟨a,_,_,cases⟩ := theorem_6_5_9 (n := 2) ⟨isOpen_univ,isConnected_univ⟩
    (show DifferentiableOn ℂ f univ by unfold f;fun_prop)
  have eq : {z ∈ univ | f z = 0} = surface := by ext; simp [surface,f,sub_eq_zero]
  rw [eq] at a cases
  refine ⟨a,?_⟩
  rcases cases with empty|h|full
  · exact (Set.notMem_empty _ (empty.subset (member 0))).elim
  · exact h.2
  have impossible : (![1,0,1] : Space 3) ∈ surface := full.symm.subset (mem_univ _)
  simp [surface] at impossible

lemma irreducible : ¬ GloballyReducible univ surface := by
  rintro ⟨_,Y,Z,a,b,u,h,k⟩
  obtain ⟨x,m,t⟩ := Set.not_subset.mp h
  obtain ⟨z,same⟩ := onto (u.symm.subset (Or.inl m))
  have outside : parametrization z ∉ closure Z :=
    fun c => t (p183_l15 b ⟨trivial,same ▸ c⟩)
  have all := exercise_6_5_5 ⟨isOpen_univ,isConnected_univ⟩ smoothMap.differentiableOn
    (mapsTo_univ _ _) a (isClosed_closure.isOpen_compl.preimage smoothMap.continuous)
    ⟨z,outside⟩ (subset_univ _) (fun x hx =>
      (u.subset (member x)).resolve_right (fun h => hx (subset_closure h)))
  apply k
  intro y j
  obtain ⟨w,rfl⟩ := onto (u.symm.subset (Or.inr j))
  exact all (mem_univ w)

variable {p : Space 2}

/-- A square root of a unit is obtained by restricting its values
to a disc that misses the origin. -/
lemma unitRoot (u : O p) (unit : IsUnit u) : ∃ b : O p, b ^ 2 = u := by
  obtain ⟨f,d,rfl⟩ := represent u
  have nz : f p ≠ 0 := (exercise_6_1_4 _).mp unit
  let D := ball (f p) ‖f p‖
  have center : f p ∈ D := mem_ball_self (norm_pos_iff.mpr nz)
  have off : 0 ∉ D := by simp [D]
  haveI : ContractibleSpace D := (convex_ball (f p) ‖f p‖).contractibleSpace ⟨_,center⟩
  obtain ⟨b,hol,root⟩ := p177_l44 isOpen_ball (show IsSimplyConnected D from inferInstanceAs
    (SimplyConnectedSpace D)) off
  have inside := d.self_of_nhds.continuousAt.eventually (isOpen_ball.eventually_mem center)
  have diff : ∀ᶠ x in 𝓝 p, DifferentiableAt ℂ (b ∘ f) x := by
    filter_upwards [d,inside] with x t j
    exact (hol.differentiableAt (isOpen_ball.mem_nhds j)).comp _ t
  refine ⟨germ p _ diff,Subtype.ext ?_⟩
  rw [sq]
  exact (show (b ∘ f) * (b ∘ f) =ᶠ[𝓝 p] f from
    inside.mono fun x h => (sq (b (f x))).symm.trans (root _ h)).germ_eq

/-- If the outer coordinates have a common nonunit factor, each
zero of that factor maps to the vertex. A single equation in two
variables cannot have an isolated zero. -/
lemma relativelyPrime {f g : Space 2 → ℂ}
    (df : ∀ᶠ z in 𝓝 p, DifferentiableAt ℂ f z) (dg : ∀ᶠ z in 𝓝 p, DifferentiableAt ℂ g z)
    (isolated : ∀ᶠ z in 𝓝 p, f z = 0 → g z = 0 → z = p)
    (a : O p) (left : a ∣ germ p f df) (right : a ∣ germ p g dg) : IsUnit a := by
  obtain ⟨u,d,rfl⟩ := represent a
  obtain ⟨b,e⟩ := left
  obtain ⟨c,h⟩ := right
  obtain ⟨v,dv,rfl⟩ := represent b
  obtain ⟨w,dw,rfl⟩ := represent c
  have eq : f =ᶠ[𝓝 p] u * v := Germ.coe_eq.mp (congrArg Subtype.val e)
  have same : g =ᶠ[𝓝 p] u * w := Germ.coe_eq.mp (congrArg Subtype.val h)
  have unique : ∀ᶠ z in 𝓝 p, u z = 0 → z = p := by
    filter_upwards [isolated,eq,same] with z j l r
    intro root
    exact j (by simpa [root] using l) (by simpa [root] using r)
  apply (exercise_6_1_4 _).mpr
  intro zero
  obtain ⟨r,rp,sub⟩ := Metric.mem_nhds_iff.mp d
  have hol : DifferentiableOn ℂ u (ball p r) := fun _ i => (sub i).differentiableWithinAt
  apply exercise_1_2_21 le_rfl isOpen_ball (of_joint isOpen_ball hol) (mem_ball_self rp) zero
  filter_upwards [eventually_mem_nhdsWithin,unique.filter_mono nhdsWithin_le_nhds]
    with _ ne j using fun m => ne (j m)

/-- In the factorial local ring, relatively prime factors of a square
are squares up to units. The unit roots then give a holomorphic lift. -/
lemma lift {a b c : O p} (eq : a * c = b ^ 2)
    (coprime : ∀ d : O p, d ∣ a → d ∣ c → IsUnit d) :
    ∃ s t : O p, a = s ^ 2 ∧ b = s * t ∧ c = t ^ 2 := by
  letI := (theorem_6_4_2 p).1
  letI := (theorem_6_4_2 p).2
  letI := UniqueFactorizationMonoid.toGCDMonoid (O p)
  have square {x y : O p} (h : x * y = b ^ 2) (prime : IsUnit (gcd x y)) :
      ∃ u : O p, x = u ^ 2 := by
    obtain ⟨s,unit,same⟩ := exists_associated_pow_of_mul_eq_pow prime h
    obtain ⟨v,root⟩ := unitRoot unit.val unit.isUnit
    exact ⟨s * v,by rw [mul_pow,root,same]⟩
  obtain ⟨s,hs⟩ := square eq (coprime _ (gcd_dvd_left _ _) (gcd_dvd_right _ _))
  obtain ⟨t,ht⟩ := square ((mul_comm c a).trans eq)
    (coprime _ (gcd_dvd_right _ _) (gcd_dvd_left _ _))
  have sign : b ^ 2 = (s * t) ^ 2 := by rw [← eq,hs,ht,mul_pow]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp sign with same|neg
  · exact ⟨s,t,hs,same,ht⟩
  exact ⟨s,-t,hs,by rw [mul_neg,neg],by rw [neg_sq,ht]⟩

/-- Injectivity rules out a common divisor of the first and last
coordinate germs. The cone equation then factors the whole map. -/
lemma factor {F : Space 2 → Space 3} {V : Set (Space 2)}
    (o : IsOpen V) (m : p ∈ V) (d : DifferentiableOn ℂ F V)
    (inside : MapsTo F V surface) (vertex : F p = 0) (inj : InjOn F V) :
    ∃ G : Space 2 → Space 2, ∀ᶠ z in 𝓝 p,
      DifferentiableAt ℂ G z ∧ F z = parametrization (G z) := by
  let f (i : Fin 3) (z) := F z i
  have hol (i) : ∀ᶠ z in 𝓝 p, DifferentiableAt ℂ (f i) z :=
    (o.eventually_mem m).mono fun z j => (differentiableOn_pi.mp d i).differentiableAt
      (o.mem_nhds j)
  let a (i) := germ p (f i) (hol i)
  have eq : a 0 * a 2 = a 1 ^ 2 := by
    rw [sq]
    exact Subtype.ext (show f 0 * f 2 =ᶠ[𝓝 p] f 1 * f 1 from
      (o.eventually_mem m).mono fun z j => (show F z 0 * F z 2 = F z 1 ^ 2 from inside j).trans
        (sq _)).germ_eq
  have isolated : ∀ᶠ z in 𝓝 p, f 0 z = 0 → f 2 z = 0 → z = p := by
    filter_upwards [o.eventually_mem m] with z j
    intro left right
    have zero : f 1 z = 0 := eq_zero_of_pow_eq_zero
      ((show f 0 z * f 2 z = f 1 z ^ 2 from inside j).symm.trans (by rw [left,zero_mul]))
    apply inj j m
    rw [vertex]
    funext i
    fin_cases i
    · exact left
    · exact zero
    exact right
  obtain ⟨s,t,l,b,r⟩ := lift eq (relativelyPrime (hol 0) (hol 2) isolated)
  obtain ⟨u,h,rfl⟩ := represent s
  obtain ⟨v,w,rfl⟩ := represent t
  rw [sq] at l r
  have first : f 0 =ᶠ[𝓝 p] u * u := Germ.coe_eq.mp (congrArg Subtype.val l)
  have mid : f 1 =ᶠ[𝓝 p] u * v := Germ.coe_eq.mp (congrArg Subtype.val b)
  have last : f 2 =ᶠ[𝓝 p] v * v := Germ.coe_eq.mp (congrArg Subtype.val r)
  refine ⟨fun z => ![u z,v z],?_⟩
  filter_upwards [h,w,first,mid,last] with z du dv x y t
  constructor
  · apply differentiableAt_pi.mpr
    intro i
    fin_cases i
    · exact du
    exact dv
  funext i
  fin_cases i
  · exact x.trans (sq _).symm
  · exact y
  exact t.trans (sq _).symm

/-- The inverse function theorem for the lift puts opposite nonzero
points in its image. Their images on the cone coincide. -/
lemma obstruction {F : Space 2 → Space 3} {V : Set (Space 2)}
    (o : IsOpen V) (m : p ∈ V) (d : DifferentiableOn ℂ F V)
    (inside : MapsTo F V surface) (vertex : F p = 0) : ¬ InjOn F V := by
  intro inj
  obtain ⟨G,h⟩ := factor o m d inside vertex inj
  obtain ⟨U,small,opened,center⟩ := _root_.mem_nhds_iff.mp ((o.eventually_mem m).and h)
  have dg : DifferentiableOn ℂ G U := fun _ j => (small j).2.1.differentiableWithinAt
  have liftInjective : InjOn G U := by
    intro x i y j same
    exact inj (small i).1 (small j).1
      ((small i).2.2.trans ((congrArg parametrization same).trans (small j).2.2.symm))
  have hol := (map_iff opened).mpr dg
  obtain ⟨_,W,L,_,w,_,b,sub,_,_,_,maps,_,inv⟩ :=
    exercise_1_3_6 opened hol center (theorem_1_6_6 opened hol liftInjective _ center)
  have atZero : (0:Space 2) ∈ W := uniqueZero (h.self_of_nhds.2.symm.trans vertex) ▸ b
  have neg : ∀ᶠ z in 𝓝 (0:Space 2), -z ∈ W :=
    continuous_neg.continuousAt.eventually (w.eventually_mem (by simpa using atZero))
  obtain ⟨z,nz,i,j⟩ := (eventually_mem_nhdsWithin.and
    (((w.eventually_mem atZero).and neg).filter_mono
      (nhdsWithin_le_nhds (s := {(0:Space 2)}ᶜ)))).exists
  have hit (x) (u : x ∈ W) : F (L x) = parametrization x :=
    (small (sub (maps u))).2.2.trans (congrArg parametrization (inv u))
  have same := inj (small (sub (maps j))).1 (small (sub (maps i))).1
    ((hit _ j).trans ((even z).trans (hit _ i).symm))
  have equal : -z = z := (inv j).symm.trans ((congrArg G same).trans (inv i))
  exact nz (neg_eq_self.mp equal)

/-- A sufficiently small neighborhood of the vertex on the cone
lifts into any prescribed neighborhood of zero in the plane. -/
lemma smallLifts {W : Set (Space 2)} (near : W ∈ 𝓝 0) :
    ∀ᶠ z in 𝓝 (0:Space 3), z ∈ surface → ∃ w ∈ W, parametrization w = z := by
  obtain ⟨r,pos,small⟩ := Metric.mem_nhds_iff.mp near
  filter_upwards [ball_mem_nhds (0:Space 3) (pow_pos pos 2)] with z j
  intro hit
  obtain ⟨w,rfl⟩ := onto hit
  refine ⟨w,small ?_,rfl⟩
  rw [mem_ball,dist_pi_lt_iff pos]
  rw [mem_ball,dist_pi_lt_iff (pow_pos pos 2)] at j
  have bound {x : ℂ} (b : dist (x ^ 2) 0 < r ^ 2) : dist x 0 < r := by
    rw [dist_zero_right,norm_pow] at b
    rw [dist_zero_right]
    nlinarith [norm_nonneg x]
  intro i
  fin_cases i
  · exact bound (j 0)
  exact bound (j 2)

/-- Small lifts identify the vanishing ideal at the vertex with
the kernel of substitution into the local ring of the plane. -/
lemma locallyIrreducible : ¬ ReducibleGerm surface 0 := by
  have atZero : (0:Space 3) ∈ surface := origin ▸ member 0
  have lim : Tendsto parametrization (𝓝 0) (𝓝 0) := by
    simpa [origin] using smoothMap.continuous.tendsto 0
  let φ := Chapter06.pull parametrization lim (Eventually.of_forall smoothMap)
  have kernel : VanishingIdeal 0 surface = RingHom.ker φ := by
    ext a
    obtain ⟨f,d,rfl⟩ := represent a
    rw [mem_van,RingHom.mem_ker]
    constructor
    · intro h
      exact Subtype.ext (show f ∘ parametrization =ᶠ[𝓝 0] 0 from
        (lim.eventually h).mono fun w j => j (member w)).germ_eq
    intro h
    have zero : f ∘ parametrization =ᶠ[𝓝 0] 0 := Germ.coe_eq.mp (congrArg Subtype.val h)
    filter_upwards [smallLifts (W := {w | f (parametrization w) = 0}) zero] with z j
    intro hit
    obtain ⟨w,t,rfl⟩ := j hit
    exact t
  letI := exercise_6_1_3_a (0:Space 2)
  exact (exercise_6_7_1 (analytic.1.2.2 0 trivial) atZero).mpr
    (by rw [kernel];exact RingHom.ker_isPrime φ)

end QuadraticCone

/-- Page 197. The quadric cone is irreducible globally and at its
vertex. No injective holomorphic map of a plane domain into the cone
can even pass through that vertex. -/
theorem p197_l09_obstruction :
    ∃ X : Set (Space 3), Subvariety univ X ∧ ¬ GloballyReducible univ X ∧
      ¬ ReducibleGerm X 0 ∧ LocalDimension X 0 2 ∧ PureDimension X 2 ∧
      ∀ (V : Set (Space 2)) (F : Space 2 → Space 3), IsOpen V →
        DifferentiableOn ℂ F V → MapsTo F V X → 0 ∈ F '' V → ¬ InjOn F V := by
  have analytic := QuadraticCone.analytic.1
  have pureX := QuadraticCone.analytic.2
  have atZero : (0:Space 3) ∈ QuadraticCone.surface :=
    QuadraticCone.origin ▸ QuadraticCone.member 0
  refine ⟨_,analytic,QuadraticCone.irreducible,QuadraticCone.locallyIrreducible,
    ⟨atZero,?_,?_⟩,pureX,?_⟩
  · exact closure_mono (show Reg QuadraticCone.surface ⊆
      {q | GraphAt QuadraticCone.surface q 2} from fun q j => pureX q j)
      (regular_accumulates (analytic.2.2 0 trivial) atZero)
  · intro l h
    obtain ⟨q,g⟩ := closure_nonempty_iff.mp
      (show (closure {z | GraphAt QuadraticCone.surface z l}).Nonempty from ⟨0,h⟩)
    exact chart_dimension_le g (pureX q ⟨l,g⟩)
  rintro V F o d sub ⟨p,m,e⟩
  exact QuadraticCone.obstruction o m d sub e

abbrev QuadricConeObstruction := p197_l09_obstruction

end Lebl.TastyBitsOfSeveralComplexVariables.Chapter06
