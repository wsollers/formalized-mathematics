import Zorich.MathematicalAnalysis1.Chapter08.Morse
import Mathlib.Analysis.Calculus.LagrangeMultipliers

namespace Zorich.MathematicalAnalysis1.Chapter08
noncomputable section
open Chapter07 Set Filter Topology Metric Module Real
open scoped RealInnerProductSpace ContDiff
variable {m n k p : ℕ} {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ E] [FiniteDimensional ℝ V]

-- 537:11-20 A singular cell is a continuous parametrization of a block, without any rank or injectivity demand.
def p537_l11 (I : Set (Point k)) (f : Point k → Point n) := ContinuousOn f I

-- 537:14-20 Even an everywhere smooth parametrization may have a single-point support.
theorem p537_l14 (I : Set (Point k)) (h : I.Nonempty) (x : Point n) : p537_l11 I (fun _ => x) ∧ (fun _ => x) '' I = {x} :=
  ⟨continuousOn_const,h.image_const _⟩

-- 537:21-48 Choose a full rank projected derivative. Its local inverse makes the original parametrization injective on a patch and gives its image as a graph.
theorem p537_l21 (f : E → E × V) (x : E) (c : ContDiffAt ℝ 1 f x) (d : (fderiv ℝ (Prod.fst ∘ f) x).IsInvertible) :
    ∃ A B : Set E, ∃ g : E → V, A ∈ 𝓝 x ∧ B ∈ 𝓝 (f x).1 ∧ InjOn f A ∧
      ContDiffOn ℝ 1 g B ∧ f '' A = {z | z.1 ∈ B ∧ z.2=g z.1} := by
  obtain ⟨A,B,i,hx,hy,t,⟨o,b,u,v,l,r,_,k⟩,_⟩ := theorem_8_6_1 (c.eventually (by simp)) c.fst one_ne_zero d
  refine ⟨A,B,Prod.snd ∘ f ∘ i,o.mem_nhds hx,b.mem_nhds hy,?_,?_,?_⟩
  · intro y a z q e; exact (l a).symm.trans ((congrArg (i ∘ Prod.fst) e).trans (l q))
  · exact (show ContDiffOn ℝ 1 f A from fun y hy => (show ContDiffAt ℝ 1 f y from t hy).contDiffWithinAt).snd.comp k v
  · ext z; constructor
    · rintro ⟨y,a,rfl⟩; exact ⟨u a,by simp [show i (f y).1=y from l a]⟩
    · rintro ⟨j,w⟩; exact ⟨i z.1,v j,Prod.ext (r j) w.symm⟩

-- 538:4-13 A smooth curve can be regular everywhere and pass twice through the origin, with distinct tangent directions.
theorem figure_8_9 : let c := fun t : ℝ => (t^2-1,t*(t^2-1))
    c (-1)=c 1 ∧ ∀ t, HasDerivAt c (2*t,3*t^2-1) t ∧ (2*t,3*t^2-1) ≠ (0:ℝ × ℝ) := by
  intro c; refine ⟨by norm_num [c],fun t => ⟨?_,?_⟩⟩
  · have d := ((hasDerivAt_id' t).pow 2).sub_const 1
    convert! d.prodMk ((hasDerivAt_id' t).mul d) using 1 <;> ext <;> simp [c,Pi.pow_apply] <;> ring
  · intro h; have a := congrArg Prod.fst h; have b := congrArg Prod.snd h; dsimp at a b; nlinarith

def cube (n : ℕ) := {u : Point n | ∀ i, |u i| < 1}
def slice (k : ℕ) (u : Point n) := ∀ i : Fin n, k ≤ i.val → u i=0

-- 538:14-21 An embedded k-surface of class p uses ambient diffeomorphisms onto the open unit cube, with exact slice image and no global connectivity assumption.
def definition_8_7_1 (p : ℕ∞ω) (k : ℕ) (S : Set (Point n)) := k ≤ n ∧ ∀ x ∈ S,
  ∃ U φ i, x∈U ∧ definition_8_6_1 p U (cube n) φ i ∧ φ '' (S ∩ U) = {u ∈ cube n | slice k u}

-- 538:22-539:7 The image description is equivalent to the vanishing of the final n−k coordinates on the source patch, in both directions.
theorem figure_8_10 {U S : Set (Point n)} {φ i : Point n → Point n} {q : ℕ∞ω} (d : definition_8_6_1 q U (cube n) φ i) :
    φ '' (S ∩ U) = {u ∈ cube n | slice k u} ↔ ∀ x∈U, x∈S ↔ slice k (φ x) := by
  obtain ⟨_,_,u,v,l,r,_⟩ := d; constructor
  · intro h x hx; constructor
    · intro e; have k := mem_image_of_mem φ (show x∈S ∩ U from ⟨e,hx⟩); rw [h] at k; exact k.2
    · intro k; obtain ⟨z,hz,b⟩ := show φ x∈φ '' (S ∩ U) by rw [h];exact ⟨u hx,k⟩
      rw [← l hx,← b,l hz.2]; exact hz.1
  · intro h; ext y; constructor
    · rintro ⟨x,⟨a,b⟩,rfl⟩; exact ⟨u b,(h x b).mp a⟩
    · rintro ⟨b,t⟩; exact ⟨i y,⟨(h _ (v b)).mpr (by rwa [r b]),v b⟩,r b⟩

-- 539:8-15 An origin-preserving invertible map cannot send the interval (1,3) onto (−1,1).
theorem p539_l08_obstruction (L : ℝ ≃L[ℝ] ℝ) : L '' Ioo 1 3 ≠ Ioo (-1) 1 := by
  intro h; obtain ⟨x,hx,e⟩ := (show (0:ℝ)∈L '' Ioo 1 3 by rw [h];norm_num)
  have := L.injective (e.trans L.map_zero.symm); linarith [hx.1]

-- 539:8-15 After recentering and positive scaling each coordinate lies in (−1,1) precisely on its original interval.
theorem p539_l08_corrected (x a r : ℝ) (h : 0<r) : |(x-a)/r|<1 ↔ |x-a|<r := by rw [abs_div,abs_of_pos h,div_lt_iff₀ h,one_mul]

-- 539:8-15 Shrink the target around the chosen point and rescale after translating along the slice.
theorem p539_l14 {S : Set (Point n)} {l : ℕ∞ω} (dim : k≤n)
    (h : ∀ x ∈ S, ∃ (U V : Set (Point n)) (φ i : Point n → Point n), x∈U ∧ definition_8_6_1 l U V φ i ∧ ∀ y∈U, y∈S ↔ slice k (φ y)) :
    definition_8_7_1 l k S := by
  refine ⟨dim,fun x hx => ?_⟩
  obtain ⟨U,V,φ,i,z,⟨a,b,f,g,left,right,c,d⟩,e⟩ := h x hx
  obtain ⟨δ,hd,v⟩ := Metric.isOpen_iff.mp b (φ x) (f z)
  let r := δ / ((n:ℝ)+1)
  have hr : 0<r := by unfold r; positivity
  let F := fun y => r⁻¹ • (φ y-φ x)
  let G := fun y => φ x+r • y
  let W := U ∩ F ⁻¹' cube n
  have fc : ContDiffOn ℝ l F U := by
    unfold F; exact (contDiffOn_const (c := r⁻¹)).smul (c.sub (contDiffOn_const (c := φ x)))
  have gc : ContDiff ℝ l G := by unfold G;fun_prop
  have o : IsOpen (cube n) := by unfold cube; simp only [setOf_forall]; exact isOpen_iInter_of_finite fun j => isOpen_lt (by fun_prop) continuous_const
  have inV : MapsTo G (cube n) V := by
    intro y hy; apply v;rw [mem_ball,dist_eq_norm]; dsimp [G];rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos hr]
    have yn : ‖y‖≤(n:ℝ) := (p450_l25 y).2.trans (by simpa using Finset.sum_le_sum (s:=Finset.univ) (fun j _ => (hy j).le))
    exact (mul_le_mul_of_nonneg_left yn hr.le).trans_lt (by unfold r;rw [div_mul_eq_mul_div,div_lt_iff₀ (by positivity)];nlinarith)
  have back (y) (hy : y∈cube n) : F (i (G y))=y := by
    unfold F;rw [right (inV hy)];simp [G,hr.ne']
  have chart : definition_8_6_1 l W (cube n) F (i ∘ G) := by
    refine ⟨fc.continuousOn.isOpen_inter_preimage a o,o,fun _ t => t.2,
      fun y t => ⟨g (inV t),show F (i (G y))∈cube n by rwa [back y t]⟩,?_,back,
      fc.mono inter_subset_left,d.comp gc.contDiffOn inV⟩
    intro y t;simpa [G,F,hr.ne'] using left t.1
  refine ⟨W,F,i ∘ G,⟨z,by simp [F,cube]⟩,chart,(figure_8_10 chart).mpr fun y t => ?_⟩
  have u : slice k (φ x) := (e x z).mp hx
  rw [e y t.1];unfold slice F; constructor <;> intro p j hj
  · simp [u j hj,p j hj]
  · simpa [u j hj,hr.ne'] using p j hj

-- 539:17-21 A translated cube at any point gives a smooth full-dimensional chart.
theorem example_8_7_1 : definition_8_7_1 ∞ n (univ : Set (Point n)) := by
  refine ⟨le_rfl,fun x _ => ?_⟩
  have o : IsOpen (cube n) := by unfold cube; simp only [setOf_forall]; exact isOpen_iInter_of_finite fun i => isOpen_lt (by fun_prop) continuous_const
  let U := (fun z => z-x) ⁻¹' cube n
  have d : definition_8_6_1 ∞ U (cube n) (fun z => z-x) (fun z => z+x) := by
    exact ⟨o.preimage (by fun_prop),o,fun _ h => h,fun z h => by simpa [U] using h,fun _ _ => by simp,
      fun _ _ => by simp,by fun_prop,by fun_prop⟩
  exact ⟨U,_,_,by simp [U,cube],d,(figure_8_10 d).mpr (fun y _ => iff_of_true trivial (fun j h => False.elim (not_le_of_gt j.isLt h)))⟩

-- 539:18-21 The proposed alternative scalar chart 2 arctan(x)/π and its inverse tan(πu/2), applied in every slot.
theorem p539_l18 (x u : ℝ) (k : |u|<1) : |2*arctan x/π|<1 ∧ tan (π*(2*arctan x/π)/2)=x ∧ 2*arctan (tan (π*u/2))/π=u := by
  have a := abs_lt.mp k
  refine ⟨?_,?_,?_⟩
  · rw [abs_div,abs_of_pos pi_pos,div_lt_iff₀ pi_pos,abs_lt];constructor <;> linarith [arctan_lt_pi_div_two x,neg_pi_div_two_lt_arctan x]
  · rw [show π*(2*arctan x/π)/2=arctan x by field_simp,tan_arctan]
  · rw [arctan_tan (by nlinarith [pi_pos,a.1]) (by nlinarith [pi_pos,a.2])]; field_simp

-- 539:22-24 For the coordinate subspace, translation along the plane preserves the vanishing tail coordinates.
theorem example_8_7_2 (k : ℕ) (h : k≤n) : definition_8_7_1 ∞ k {x : Point n | slice k x} := by
  refine ⟨h,fun x hx => ?_⟩
  have o : IsOpen (cube n) := by unfold cube; simp only [setOf_forall]; exact isOpen_iInter_of_finite fun i => isOpen_lt (by fun_prop) continuous_const
  let U := (fun z => z-x) ⁻¹' cube n
  have d : definition_8_6_1 ∞ U (cube n) (fun z => z-x) (fun z => z+x) := by
    exact ⟨o.preimage (by fun_prop),o,fun _ h => h,fun z h => by simpa [U] using h,fun _ _ => by simp,
      fun _ _ => by simp,by fun_prop,by fun_prop⟩
  refine ⟨U,_,_,by simp [U,cube],d,(figure_8_10 d).mpr fun y _ => ?_⟩
  change slice k y ↔ slice k (y-x); constructor <;> intro H j hj <;> simpa [hx j hj] using H j hj

-- 539:25-540:14 After pivoting, (u,v)↦(u,Au+Bv) straightens the kernel, with explicit inverse via B⁻¹.
theorem example_8_7_3 (A : E →L[ℝ] V) (B : V ≃L[ℝ] V) : let φ := fun z : E × V => (z.1,A z.1+B z.2)
    let i := fun z : E × V => (z.1,B.symm (z.2-A z.1))
    Function.LeftInverse i φ ∧ Function.RightInverse i φ ∧ ContDiff ℝ ∞ φ ∧ ContDiff ℝ ∞ i := by
  intro φ i; exact ⟨fun z => by simp [φ,i],fun z => by simp [φ,i],by unfold φ;fun_prop,by unfold i;fun_prop⟩

lemma splitTail (u : Point (k+n)) :
    (EuclideanSpace.finAddEquivProd (n := k) (m := n) u).2 = 0 ↔ slice k u := by
  -- The last block starts at ambient index k, so its index j reads coordinate k + j.
  have tailCoordinate (j : Fin n) :
      (EuclideanSpace.finAddEquivProd (n := k) (m := n) u).2 j = u (Fin.natAdd k j) := by
    change u (finSumFinEquiv (Sum.inr j)) = _
    rw [finSumFinEquiv_apply_right]
  constructor
  · intro tailZero i inTail
    let j : Fin n := ⟨i.val - k, by omega⟩
    have ambientIndex : i = Fin.natAdd k j := by
      ext
      simp [j]
      omega
    rw [ambientIndex, ← tailCoordinate, tailZero]
    rfl
  · intro onSlice
    ext j
    rw [tailCoordinate]
    exact onSlice _ (by simp)

-- §8.7 Example 3, 539:25–540:14. Keep k original coordinates and use
-- the n equations as the remaining coordinates of the ambient space.
theorem p539_l43 (A : Point (k+n) →L[ℝ] Point n) (rank : finrank ℝ A.range = n) :
    definition_8_7_1 ∞ k {x | A x = 0} := by
  have dim : finrank ℝ A.ker = k := by
    have sum := A.toLinearMap.finrank_range_add_finrank_ker
    change finrank ℝ A.range + finrank ℝ A.ker = finrank ℝ (Point (k+n)) at sum
    rw [rank,p447_l36] at sum
    omega
  obtain ⟨free,separates⟩ := separatingCoordinates A.ker dim
  let read : Point (k+n) →L[ℝ] (Fin k → ℝ) :=
    ContinuousLinearMap.pi fun i => EuclideanSpace.proj (free i)
  let P := (EuclideanSpace.equiv (Fin k) ℝ).symm.toContinuousLinearMap.comp read
  let join : (Point k × Point n) ≃L[ℝ] Point (k+n) := EuclideanSpace.finAddEquivProd.symm
  let L := join.toContinuousLinearMap.comp (P.prod A)
  have injective : Function.Injective L := by
    intro x y same
    have both : (P x,A x) = (P y,A y) := join.injective same
    have inKernel : x-y ∈ A.ker := by
      change A (x-y) = 0
      rw [map_sub,show A x = A y from congrArg Prod.snd both,sub_self]
    have freeZero : P (x-y) = 0 := by
      rw [map_sub,show P x = P y from congrArg Prod.fst both,sub_self]
    have zero : (⟨x-y,inKernel⟩ : A.ker) = 0 :=
      separates _ (fun i => congrArg (fun z : Point k => z i) freeZero)
    exact sub_eq_zero.mp (congrArg Subtype.val zero)
  have bijective : Function.Bijective L :=
    ⟨injective,(LinearMap.injective_iff_surjective (f := L.toLinearMap)).mp injective⟩
  let chart := (LinearEquiv.ofBijective L.toLinearMap bijective).toContinuousLinearEquiv
  apply p539_l14 (by omega)
  intro x _
  refine ⟨univ,univ,chart,chart.symm,mem_univ x,
    ⟨isOpen_univ,isOpen_univ,fun _ _ => trivial,fun _ _ => trivial,
      fun y _ => chart.symm_apply_apply y,fun y _ => chart.apply_symm_apply y,
      chart.contDiff.contDiffOn,chart.symm.contDiff.contDiffOn⟩,?_⟩
  intro y _
  change A y = 0 ↔ slice k (join (P y,A y))
  rw [← splitTail]
  simp [join]
abbrev FullRankLinearSurface := @p539_l43

-- 540:15-26 An ambient shear with inverse addition flattens the graph to the zero-height slice.
theorem example_8_7_4 (f : E → ℝ) (x : E) (y : ℝ) (h : ContDiffAt ℝ p f x) : (y=f x ↔ y-f x=0) ∧
    ContDiffAt ℝ p (fun z : E × ℝ => (z.1,z.2-f z.1)) (x,y) ∧
    ContDiffAt ℝ p (fun z : E × ℝ => (z.1,z.2+f z.1)) (x,y) := ⟨sub_eq_zero.symm,(p526_l16 f x y h).2.2⟩

-- 540:27-29 On the regular polar chart the unit circle has the single equation r=1.
theorem example_8_7_5 (r t : ℝ) (h : 0<r) : (example_8_6_1 r t).1^2+(example_8_6_1 r t).2^2=1 ↔ r=1 := by
  rw [(figure_8_5 r t 1).1];constructor <;> intro <;> nlinarith

-- 540:30-541:5 A regular dependent block gives a C¹ graph, hence an ambient shear flattens the zero system.
theorem example_8_7_6 (F : E × V → V) (q : E × V) (h : ContDiffAt ℝ 1 F q) (z : F q=0) (d : (dy F q).IsInvertible) :
    ∃ g : E → V, ContDiffAt ℝ 1 g q.1 ∧ g q.1=q.2 ∧ ∀ᶠ y in 𝓝 q, F y=0 ↔ y.2=g y.1 := by
  refine ⟨_,h.contDiffAt_implicitFunction one_ne_zero d,h.implicitFunction_apply_self one_ne_zero d,?_⟩
  filter_upwards [h.eventually_apply_eq_iff_implicitFunction one_ne_zero d] with y hy
  rw [← z]; exact hy.trans eq_comm

-- 541:6-11 No regular scalar defining function exists at the intersection. The two independent line velocities force both partials to vanish.
theorem example_8_7_7 (F : ℝ × ℝ → ℝ) (d : DifferentiableAt ℝ F (0,0)) (e : ∀ᶠ z : ℝ × ℝ in 𝓝 (0,0), z.1^2-z.2^2=0 → F z=0) : fderiv ℝ F (0,0)=0 := by
  let L := fderiv ℝ F (0,0)
  have a (v : ℝ × ℝ) (h : v.1^2=v.2^2) : L v=0 := by
    have c : HasDerivAt (fun t : ℝ => t • v) v 0 := by simpa using (hasDerivAt_id' (0:ℝ)).smul_const v
    have r := (show HasFDerivAt F L ((0:ℝ) • v) by rw [zero_smul]; exact d.hasFDerivAt).comp_hasDerivAt 0 c
    apply r.unique ((hasDerivAt_const (0:ℝ) (0:ℝ)).congr_of_eventuallyEq ?_)
    filter_upwards [c.continuousAt.eventually (by rw [zero_smul]; exact e : ∀ᶠ z in 𝓝 ((0:ℝ) • v), z.1^2-z.2^2=0 → F z=0)] with t ht
    apply ht; simp [mul_pow,h]
  apply ContinuousLinearMap.ext; intro z; have k := a (1,1) rfl; have l := a (1,-1) (by norm_num)
  have j : z=((z.1+z.2)/2) • ((1,1):ℝ × ℝ)+((z.1-z.2)/2) • ((1,-1):ℝ × ℝ) := by ext <;> simp <;> ring
  change L z=0; rw [j,map_add,map_smul,map_smul,k,l];simp

-- 541:9-17 Off the crossing, the two signs for x and the two slopes give four disjoint rays. The defining gradient cannot vanish there.
theorem p541_l09 (x y : ℝ) (h : x^2-y^2=0) (u : (x,y)≠(0,0)) :
    (x<0 ∨ 0<x) ∧ (y=x ∨ y= -x) ∧ ¬ (2*x=0 ∧ -2*y=0) := by
  have k := sq_eq_sq_iff_eq_or_eq_neg.mp (sub_eq_zero.mp h).symm
  have n : x≠0 := by intro a; subst x; simp at k; exact u (by simp [k])
  exact ⟨lt_or_gt_of_ne n,k,fun e => n (by linarith [e.1])⟩

-- A lower-dimensional surface has no interior point. In the chart
-- any small change of the first omitted coordinate leaves the slice.
lemma noInteriorOfLowerDimension {S : Set (Point n)} {l : ℕ∞ω} (lower : k < n)
    (surface : definition_8_7_1 l k S) (x : Point n) : S ∉ 𝓝 x := by
  intro neighborhood
  have member := mem_of_mem_nhds neighborhood
  obtain ⟨U,φ,inverse,hx,chart,image⟩ := surface.2 x member
  have criterion := (figure_8_10 chart).mp image
  obtain ⟨_,openCube,forward,back,undo,right,_,smoothBack⟩ := chart
  let j : Fin n := ⟨k,lower⟩
  let curve := fun t : ℝ => φ x + t • EuclideanSpace.single j (1:ℝ)
  have tends : Tendsto curve (𝓝 0) (𝓝 (φ x)) := by
    simpa [curve] using (show Continuous curve by unfold curve; fun_prop).tendsto 0
  have inCube := openCube.mem_nhds (forward hx)
  have near := (smoothBack.continuousOn.continuousAt inCube).preimage_mem_nhds
    (show S ∈ 𝓝 (inverse (φ x)) by rwa [undo hx])
  have stays : ∀ᶠ t in 𝓝 (0:ℝ), curve t ∈ cube n ∧ inverse (curve t) ∈ S :=
    tends.eventually (inter_mem inCube near)
  obtain ⟨t,⟨inside,belongs⟩,positive⟩ :=
    ((stays.filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin : ∀ᶠ t in 𝓝[>] (0:ℝ), t ∈ Ioi 0)).exists
  have zero := (criterion _ (back inside)).mp belongs j le_rfl
  rw [right inside] at zero
  have initial := (criterion _ hx).mp member j le_rfl
  exact (show 0 < t from positive).ne' (by simpa [curve,initial] using zero)

-- PDF 541:18–43. A smooth map from the printed two-dimensional
-- parameter domain can have rank one at zero and full rank nearby.
namespace Fold

def mapping (x : Point 2) : Point 2 :=
  x 0 • EuclideanSpace.single 0 (1:ℝ) + (x 1)^2 • EuclideanSpace.single 1 (1:ℝ)

lemma smooth : ContDiff ℝ ∞ mapping := by
  have first : ContDiff ℝ ∞ (fun x : Point 2 => x 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
  have second : ContDiff ℝ ∞ (fun x : Point 2 => x 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
  exact (first.smul contDiff_const).add ((second.pow 2).smul contDiff_const)

lemma rank : p523_l10 mapping 0 = 1 := by
  let L : Point 2 →L[ℝ] ℝ := EuclideanSpace.proj 0
  let R : Point 2 →L[ℝ] ℝ := EuclideanSpace.proj 1
  let e : Point 2 := EuclideanSpace.single 0 (1:ℝ)
  have square : HasFDerivAt (fun x : Point 2 => (x 1)^2) (0 : Point 2 →L[ℝ] ℝ) 0 := by
    simpa [R] using (R.hasFDerivAt (x := 0)).pow 2
  have derivative : HasFDerivAt mapping (L.smulRight e) 0 := by
    simpa [mapping,L,e,Pi.add_def] using! (L.hasFDerivAt (x := 0)).smul_const e |>.add
      (square.smul_const (EuclideanSpace.single (1 : Fin 2) (1:ℝ)))
  have range : (L.smulRight e).range = Submodule.span ℝ {e} := by
    ext y
    rw [Submodule.mem_span_singleton]
    constructor
    · rintro ⟨x,rfl⟩
      exact ⟨L x,rfl⟩
    rintro ⟨t,rfl⟩
    exact ⟨t • e,by simp [L,e]⟩
  unfold p523_l10
  rw [derivative.fderiv,range]
  exact finrank_span_singleton (by simp [e])

-- Taking the positive square root supplies a right inverse throughout
-- the open upper half-plane. Its continuity at zero gives an open
-- piece of the image of every neighborhood of the origin.
lemma imageHasInterior {U : Set (Point 2)} (near : U ∈ 𝓝 0) :
    ∃ y : Point 2, mapping '' U ∈ 𝓝 y := by
  let root := fun y : Point 2 => y 0 • EuclideanSpace.single (0 : Fin 2) (1:ℝ) +
    √(y 1) • EuclideanSpace.single (1 : Fin 2) (1:ℝ)
  have continuous : Continuous root := by unfold root; fun_prop
  have atZero : root 0 = 0 := by simp [root]
  have right (y : Point 2) (above : 0 < y 1) : mapping (root y) = y := by
    ext i
    fin_cases i <;> simp [mapping,root,Real.sq_sqrt above.le]
  let axis := fun t : ℝ => t • EuclideanSpace.single (1 : Fin 2) (1:ℝ)
  have tends : Tendsto axis (𝓝 0) (𝓝 0) := by
    simpa [axis] using (show Continuous axis by unfold axis; fun_prop).tendsto 0
  have around : root ⁻¹' U ∈ 𝓝 0 :=
    continuous.continuousAt.preimage_mem_nhds (by rwa [atZero])
  have eventuallyInside := tends.eventually (eventually_mem_nhds_iff.mpr around)
  obtain ⟨t,small,positive⟩ :=
    ((eventuallyInside.filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin : ∀ᶠ t in 𝓝[>] (0:ℝ), t ∈ Ioi 0)).exists
  have above : 0 < axis t 1 := by simpa [axis] using (show 0 < t from positive)
  refine ⟨axis t,?_⟩
  have coordinate : Continuous (fun y : Point 2 => y 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous
  filter_upwards [small,coordinate.continuousAt.preimage_mem_nhds (Ioi_mem_nhds above)]
    with y inU hy
  exact ⟨root y,inU,right y hy⟩

end Fold

theorem example_8_7_8_obstruction :
    ContDiff ℝ ∞ Fold.mapping ∧ p523_l10 Fold.mapping 0 = 1 ∧
    ∀ U ∈ 𝓝 (0 : Point 2), ¬ definition_8_7_1 1 1 (Fold.mapping '' U) := by
  refine ⟨Fold.smooth,Fold.rank,?_⟩
  intro U near surface
  obtain ⟨y,interiorPoint⟩ := Fold.imageHasInterior near
  exact noInteriorOfLowerDimension (by decide) surface y interiorPoint

-- In codimension two the printed repetition of component k+1
-- fails already on the graph t ↦ (t,0,t) at t = 1.
theorem repeatedResidualFailure :
    let φ := fun t : ℝ => ((0:ℝ),t)
    let y := ((1:ℝ),φ 1)
    y.2.1 - (φ y.1).1 = 0 ∧ y.2.2 - (φ y.1).1 ≠ 0 ∧ y.2.2 - (φ y.1).2 = 0 := by
  norm_num

-- 541:18-43 With the stated k parameters and invertible selected projection, the complementary graph component supplies one residual per omitted coordinate.
abbrev example_8_7_8_corrected := @p537_l21

-- Return a product chart to the ambient coordinate order required
-- by Definition 1. The second block consists of all omitted coordinates.
private lemma surfaceBlocks (dimension : k ≤ n) :
    ∃ pair : Point n ≃L[ℝ] (Point k × Point (n-k)),
      ∀ y, (pair y).2 = 0 ↔ slice k y := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le dimension
  rw [Nat.add_sub_cancel_left]
  exact ⟨EuclideanSpace.finAddEquivProd,splitTail⟩

-- With k parameters the rank is automatically bounded above by k.
-- Apply the rank theorem with its graph subtraction (8.124), whose
-- residuals now have exactly the separate components in (8.139).
theorem example_8_7_8_surface {f : Point k → Point n} {x : Point k} {G : Set (Point k)}
    (near : G ∈ 𝓝 x) (smooth : ContDiffAt ℝ 1 f x) (full : p523_l10 f x = k) :
    ∃ U : Set (Point k), IsOpen U ∧ x ∈ U ∧ U ⊆ G ∧ definition_8_7_1 1 k (f '' U) := by
  have dimension : k ≤ n := full.symm.le.trans
    ((Submodule.finrank_le (fderiv ℝ f x).range).trans_eq p447_l36)
  obtain ⟨pair,sliceCriterion⟩ := surfaceBlocks dimension
  have regular : ∀ᶠ y in 𝓝 x, p523_l10 f y = k := by
    filter_upwards [exercise_8_6_5 f x smooth] with y lower
    exact le_antisymm ((fderiv ℝ f y).toLinearMap.finrank_range_le.trans_eq p447_l36)
      (full.symm.le.trans lower)
  let D := {y ∈ G | ContDiffAt ℝ 1 f y ∧ p523_l10 f y = k}
  have nearD : D ∈ 𝓝 x := inter_mem near ((smooth.eventually (by simp)).and regular)
  have smoothD : ContDiffOn ℝ (1 : ℕ) f D := fun _ h => h.2.1.contDiffWithinAt
  obtain ⟨rows,free,_,target,A,C,g,U,inverse,restore,_,inside,subset,_,into,
    sourceChart,targetChart,_,graph⟩ := theorem_8_6_2 (p := 1) (k := k) nearD (by simp)
      smoothD (fun _ h => h.2.2)
  let φ := rankParameters f rows free
  let ψ := straightenGraph target g
  let V := target ⁻¹' (A ×ˢ univ)
  let W := A ×ˢ (univ : Set (Point (n-k)))
  obtain ⟨openU,_,forward,back,undo,_,_,_⟩ := sourceChart
  obtain ⟨openV,openW,mapForward,mapBack,left,right,smoothForward,smoothBack⟩ := targetChart
  have chart : definition_8_6_1 1 V (pair ⁻¹' W) (pair.symm ∘ ψ) (restore ∘ pair) := by
    refine ⟨openV,openW.preimage pair.continuous,?_,fun _ h => mapBack h,?_,?_,
      pair.symm.contDiff.comp_contDiffOn smoothForward,
      smoothBack.comp pair.contDiff.contDiffOn (fun _ h => h)⟩
    · intro y hy
      change pair (pair.symm (ψ y)) ∈ W
      rw [pair.apply_symm_apply]
      exact mapForward hy
    · intro y hy
      change restore (pair (pair.symm (ψ y))) = y
      rw [pair.apply_symm_apply]
      exact left hy
    · intro y hy
      change pair.symm (ψ (restore (pair y))) = y
      exact (congrArg pair.symm (right hy)).trans (pair.symm_apply_apply y)
  refine ⟨U,openU,inside,fun _ h => (subset h).1,p539_l14 dimension ?_⟩
  rintro _ ⟨z,hz,rfl⟩
  refine ⟨V,_,_,_,into hz,chart,?_⟩
  intro y hy
  rw [← sliceCriterion,Function.comp_apply,pair.apply_symm_apply]
  constructor
  · rintro ⟨w,hw,rfl⟩
    have identity : ψ (f (inverse (φ w))) = ((φ w).1,0) := graph _ (forward hw)
    rw [show inverse (φ w) = w from undo hw] at identity
    exact congrArg Prod.snd identity
  intro vanishes
  -- The source and target share the first block. Freeze the other
  -- input coordinates at the center to obtain the required preimage.
  let u := ((ψ y).1,(φ x).2)
  have member : u ∈ A ×ˢ C := ⟨(mapForward hy).1,(forward inside).2⟩
  have same : ψ (f (inverse u)) = ψ y :=
    (graph u member).trans (Prod.ext rfl vanishes.symm)
  exact ⟨inverse u,back member,left.injOn (into (back member)) hy same⟩

abbrev RegularParametrizedImage := @example_8_7_8_surface

abbrev NormalizeSliceChart := @p539_l14
abbrev SingularCell := @p537_l11
abbrev CollapsedCell := @p537_l14
abbrev ImmersedPatch := @p537_l21
abbrev CrossingImmersion := @figure_8_9
abbrev EmbeddedSurface := @definition_8_7_1
abbrev SliceCriterion := @figure_8_10
abbrev OffCenterCube := @p539_l08_obstruction
abbrev AffineCubeChange := @p539_l08_corrected
abbrev AmbientSurface := @example_8_7_1
abbrev ArctangentCube := @p539_l18
abbrev CoordinatePlaneSurface := @example_8_7_2
abbrev LinearLevelChart := @example_8_7_3
abbrev GraphChart := @example_8_7_4
abbrev PlanarPolarCircle := @example_8_7_5
abbrev RegularEquations := @example_8_7_6
abbrev CrossingNotRegular := @example_8_7_7
abbrev PuncturedCross := @p541_l09
abbrev ImmersionImage := @example_8_7_8_corrected
abbrev FoldImageIsNotACurve := @example_8_7_8_obstruction

end
end Zorich.MathematicalAnalysis1.Chapter08
