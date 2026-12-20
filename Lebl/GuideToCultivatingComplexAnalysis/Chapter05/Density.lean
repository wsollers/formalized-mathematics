import Lebl.GuideToCultivatingComplexAnalysis.Chapter05.Residues
import Lebl.GuideToCultivatingComplexAnalysis.Chapter04.Examples
import Lebl.GuideToCultivatingComplexAnalysis.Chapter03.Entire
import Lebl.GuideToCultivatingComplexAnalysis.Chapter02.Consequences
import Mathlib.Order.Interval.Set.Infinite

noncomputable section
namespace Lebl.GuideToCultivatingComplexAnalysis.Chapter05
open Set Filter Metric Complex Bornology Chapter01 Chapter02 Chapter03 Chapter04
open scoped Topology
variable {f g : ℂ → ℂ} {p q : ℂ} {U : Set ℂ} {r : ℝ}

theorem theorem_5_2_7 (e : Essential f p) (h : 0 < r) :
    Dense (f '' (ball p r \ {p})) := by
  rw [Metric.dense_iff]
  intro q s hs
  by_contra b
  have B : ∀ᶠ z in 𝓝[≠] p, s ≤ ‖f z-q‖ := by
    filter_upwards [nhdsWithin_le_nhds (ball_mem_nhds p h),self_mem_nhdsWithin] with z hz n
    rw [← dist_eq_norm]
    exact le_of_not_gt fun k => b ⟨f z,k,z,⟨hz,n⟩,rfl⟩
  let G := fun z => (f z-q)⁻¹
  have D : Isolated G p := by
    filter_upwards [e.1,B] with z hz m
    exact (hz.sub_const q).inv (norm_pos_iff.mp (hs.trans_le m))
  have M := meromorphicFill ((boundedExtension D).mp (show BoundedNear G p from
    ⟨s⁻¹,B.mono fun z hz => by
      unfold G
      rw [norm_inv]
      simpa only [one_div] using one_div_le_one_div_of_le hs hz⟩))
  apply (wild e.1).mp e
  apply (M.inv.add (MeromorphicAt.const q p)).congr
  exact Eventually.of_forall fun z => by simp [G]
abbrev CasoratiWeierstrass := @theorem_5_2_7

theorem exercise_5_2_20 (o : IsOpen U) (hp : p ∈ U) (d : Holomorphic f (U \ {p}))
    (h : ∀ r > (0:ℝ), ball p r ⊆ U → Dense (f '' (ball p r \ {p}))) :
    Essential f p := by
  have hit (q : ℂ) : ∃ᶠ z in 𝓝[≠] p, ‖f z-q‖ < 1 := by
    intro k
    obtain ⟨r,b,m⟩ := Metric.mem_nhds_iff.mp
      ((o.eventually_mem hp).and (eventually_nhdsWithin_iff.mp k))
    obtain ⟨_,v,z,hz,rfl⟩ := Metric.dense_iff.mp (h r b (fun _ hz => (m hz).1)) q 1 one_pos
    exact (m hz.1).2 hz.2 (by simpa [mem_ball,dist_eq_norm] using v)
  refine ⟨puncture o hp d,?_,?_⟩
  · intro a
    obtain ⟨q,l⟩ := finiteLimit a
    apply hit (q+2)
    filter_upwards [l.eventually (ball_mem_nhds q one_pos)] with z hz h'
    have t := dist_triangle q (f z) (q+2)
    rw [dist_comm q (f z),dist_eq_norm (f z) (q+2)] at t
    have v : dist q (q+2) = 2 := by simp [dist_eq_norm]
    linarith [mem_ball.mp hz]
  intro a
  apply hit 0
  filter_upwards [(tendsto_norm_cobounded_atTop.comp a.2).eventually (eventually_gt_atTop 1)]
    with z hz
  simpa using hz.le.not_gt
abbrev DenseDiscsImplyEssential := @exercise_5_2_20

theorem exercise_5_2_11 {x y : ℕ → ℂ} {a b : ℂ} (d : Isolated f p)
    (hx : Tendsto x atTop (𝓝[≠] p)) (hy : Tendsto y atTop (𝓝[≠] p))
    (u : Tendsto (f ∘ x) atTop (𝓝 a)) (v : Tendsto (f ∘ y) atTop (𝓝 b)) (n : a ≠ b) :
    Essential f p := by
  refine ⟨d,?_,?_⟩
  · intro h
    obtain ⟨_,l⟩ := finiteLimit h
    exact n ((tendsto_nhds_unique u (l.comp hx)).trans (tendsto_nhds_unique (l.comp hy) v))
  intro h
  obtain ⟨_,l,k⟩ := ((u.norm.eventually (gt_mem_nhds (lt_add_one ‖a‖))).and
    ((tendsto_norm_cobounded_atTop.comp (h.2.comp hx)).eventually
      (eventually_gt_atTop (‖a‖+1)))).exists
  exact l.not_ge k.le
abbrev TwoClusterValues := @exercise_5_2_11

theorem exercise_5_2_14 (a : Pole f p) (b : Essential g p) : Essential (f+g) p := by
  have i : Isolated (f+g) p := (a.1.and b.1).mono fun _ h => h.1.add h.2
  apply (wild i).mpr
  intro m
  exact (wild b.1).mp b (by simpa using m.sub (meromorphicPole a))
abbrev PolePlusEssential := @exercise_5_2_14

def p128_l22 (f : ℂ → ℂ) := fun z : ℂ => f (1/z)
abbrev InfinityGerm := p128_l22

theorem p128_l24 (d : Differentiable ℂ f) : Isolated (InfinityGerm f) 0 := by
  filter_upwards [self_mem_nhdsWithin] with z hz
  exact (d _).comp z ((differentiableAt_const _).div differentiableAt_fun_id hz)
abbrev EntireAtInfinity := @p128_l24

theorem p128_l11 : Essential (fun z : ℂ => exp (1/z)) 0 := by
  have D : Holomorphic (fun z : ℂ => exp (1/z)) (ball 0 1 \ {0}) :=
    fun z hz => ((differentiableAt_const (1:ℂ)).div (differentiableAt_fun_id (𝕜 := ℂ) (x := z)) (show z ≠ 0 from hz.2)).cexp
  have s : ball (0:ℂ) 1 \ {0} ⊆ Ann 0 0 ⊤ := by
    rw [(p104_l03 (r := 0) (s := 1)).2,closedBall_zero]
    exact diff_subset_compl _ _
  have E := uniqueSeries one_pos D
    (show Laurent (fun n => if n ≤ 0 then ((-n).toNat.factorial:ℂ)⁻¹ else 0)
      0 (fun z => exp (1/z)) (ball 0 1 \ {0}) from
        ⟨fun K k => p107_l40.1 K (k.trans s),fun z hz => p107_l40.2 z (s hz)⟩)
  apply (proposition_5_2_5_iii (puncture isOpen_ball (mem_ball_self one_pos) D)).mpr
  rw [← E]
  apply (Set.Iio_infinite (0:ℤ)).mono
  intro j hj
  have a : j < 0 := hj
  exact ⟨a,by simp [a.le,Nat.factorial_ne_zero]⟩
abbrev EssentialReciprocalExponential := p128_l11

theorem p128_l26 : Essential (InfinityGerm exp) 0 := p128_l11
abbrev ExponentialAtInfinity := p128_l26

theorem exercise_5_2_15_a :
    ∃ f g : ℂ → ℂ, Essential f 0 ∧ Essential g 0 ∧ Removable (f+g) 0 := by
  let f := fun z : ℂ => exp (1/z)
  have e : Essential f 0 := p128_l11
  have i : Isolated (-f) 0 := e.1.mono fun _ h => h.neg
  refine ⟨f,-f,e,(wild i).mpr fun h => (wild e.1).mp e (by simpa using h.neg),?_⟩
  rw [add_neg_cancel]
  exact ⟨_,analyticAt_const,EventuallyEq.rfl⟩
abbrev EssentialSumCancellation := exercise_5_2_15_a

theorem exercise_5_2_15_b :
    ∃ f g : ℂ → ℂ, Essential f 0 ∧ Essential g 0 ∧ Removable (f*g) 0 := by
  let f := fun z : ℂ => exp (1/z)
  have e : Essential f 0 := p128_l11
  have i : Isolated f⁻¹ 0 := e.1.mono fun _ h => h.inv (exp_ne_zero _)
  refine ⟨f,f⁻¹,e,(wild i).mpr fun h => (wild e.1).mp e (by simpa using h.inv),?_⟩
  exact ⟨fun _ => 1,analyticAt_const,Eventually.of_forall fun _ => mul_inv_cancel₀ (exp_ne_zero _)⟩
abbrev EssentialProductCancellation := exercise_5_2_15_b

theorem exercise_5_2_8 (h : 0 < r) (d : Holomorphic f (ball 0 r))
    (m : BoundedNear (fun z => f z*exp (1/z)) 0) : EqOn f 0 (ball 0 r) := by
  by_contra n
  have a := analytic isOpen_ball d 0 (mem_ball_self h)
  have b : ∀ᶠ z in 𝓝[≠] (0:ℂ), f z ≠ 0 := by
    by_contra! e
    exact n ((analytic isOpen_ball d).eqOn_zero_of_preconnected_of_frequently_eq_zero
      (convex_ball _ _).isPreconnected (mem_ball_self h) e)
  have i : Isolated (fun z => f z*exp (1/z)) 0 := by
    filter_upwards [nhdsWithin_le_nhds (ball_mem_nhds (0:ℂ) h),p128_l11.1] with z hz e
    exact (d z hz).mul e
  apply (wild p128_l11.1).mp p128_l11
  apply ((meromorphicFill ((boundedExtension i).mp m)).div a.meromorphicAt).congr
  exact b.mono fun _ hz => mul_div_cancel_left₀ _ hz
abbrev CannotSuppressExponential := @exercise_5_2_8

theorem exercise_5_2_19 (h : f ∈ Automorphisms univ) :
    ∃ a b : ℂ, a ≠ 0 ∧ ∀ z, f z = a*z+b := (p036_l63 f).mp h
abbrev AffineEntireBijection := @exercise_5_2_19

theorem exercise_5_2_19_hint (h : f ∈ Automorphisms univ) : SimplePole (InfinityGerm f) 0 := by
  obtain ⟨a,b,n,l⟩ := exercise_5_2_19 h
  let u := fun z : ℂ => z/(a+b*z)
  have A : AnalyticAt ℂ (fun z : ℂ => a+b*z) 0 :=
    analyticAt_const.add (analyticAt_const.mul analyticAt_id)
  have N : a+b*0 ≠ 0 := by simpa using n
  have B : AnalyticAt ℂ u 0 := analyticAt_id.div A N
  have v : SimpleZero u 0 := by
    refine ⟨one_pos,B,B.analyticOrderAt_eq_natCast.mpr
      ⟨fun z => (a+b*z)⁻¹,A.inv N,inv_ne_zero N,?_⟩⟩
    exact Eventually.of_forall fun z => by simp [u,div_eq_mul_inv]
  have e : (InfinityGerm f)⁻¹ =ᶠ[𝓝[≠] (0:ℂ)] u := by
    filter_upwards [self_mem_nhdsWithin] with z hz
    change (f (1/z))⁻¹ = z/(a+b*z)
    rw [l,show a*(1/z)+b = (a+b*z)/z by
      field_simp [show z ≠ 0 from hz]
      <;> ring,inv_div]
  have d := p128_l24 (f := f) (fun z => h.2.1 z trivial)
  have p : Pole (InfinityGerm f) 0 :=
    ⟨d,(p126_l37 v).1.2.congr' (by simpa using e.symm.inv)⟩
  exact reciprocalOrder p v e
abbrev EntireBijectionInfinityPole := @exercise_5_2_19_hint

theorem exercise_5_2_22 (d : Differentiable ℂ f) (n : ¬∃ w, ∀ z, f z = w) :
    DenseRange f := by
  rw [Metric.denseRange_iff]
  intro w ε h
  by_contra! b
  have B (z) : ε ≤ ‖f z-w‖ := by rw [← dist_eq_norm,dist_comm]; exact b z
  have D : Differentiable ℂ (fun z => (f z-w)⁻¹) :=
    fun z => ((d z).sub_const w).inv (norm_pos_iff.mp (h.trans_le (B z)))
  obtain ⟨c,a⟩ := boundedConstant D (M := ε⁻¹) (fun z => by
    rw [norm_inv]; simpa only [one_div] using one_div_le_one_div_of_le h (B z))
  exact n ⟨c⁻¹+w,fun z => by rw [← a z,inv_inv,sub_add_cancel]⟩
abbrev NonconstantEntireDense := @exercise_5_2_22

theorem exercise_5_2_24_counterexample :
    Holomorphic (InfinityGerm exp) (ball 0 1 \ {0}) ∧ Essential (InfinityGerm exp) 0 ∧
    Disjoint (InfinityGerm exp '' (ball 0 1 \ {0})) (segment ℝ (0:ℂ) 0) := by
  rw [segment_same]
  refine ⟨fun z hz => ((differentiableAt_const (1:ℂ)).div (differentiableAt_fun_id (𝕜 := ℂ) (x := z)) (show z ≠ 0 from hz.2)).cexp,
    p128_l26,Set.disjoint_left.mpr ?_⟩
  rintro _ ⟨z,_,rfl⟩ e
  exact exp_ne_zero _ e
abbrev OmittedDegenerateSegment := exercise_5_2_24_counterexample

theorem exercise_5_3_4 (j : ℤ) :
    circleIntegral (fun z : ℂ => z^j*exp (1/z)) 0 1 =
      τ * (if -1 ≤ j then ((j+1).toNat.factorial:ℂ)⁻¹ else 0) := by
  have s : sphere (0:ℂ) 1 ⊆ Ann 0 0 ⊤ := by
    rw [(p104_l03 (r := 0) (s := 1)).2,closedBall_zero]
    intro z hz e
    obtain rfl : z = 0 := e
    simp at hz
  have E := congrFun (p107_l04 one_pos (fun w hw => p107_l40.2 w (s hw))
    (p107_l40.1 _ s (isCompact_sphere _ _))) (-j-1)
  rw [moment,sub_add_cancel] at E
  simp only [sub_zero,zpow_neg,div_inv_eq_mul] at E
  simp only [show (-j-1 ≤ 0) = (-1 ≤ j) by exact propext (by omega),
    show -(-j-1) = j+1 by ring] at E
  rw [E,mul_inv_cancel_left₀ tau_ne]
  apply circleIntegral.integral_congr zero_le_one
  intro z _
  exact mul_comm _ _
abbrev ExponentialCircleMoments := exercise_5_3_4

end Lebl.GuideToCultivatingComplexAnalysis.Chapter05
