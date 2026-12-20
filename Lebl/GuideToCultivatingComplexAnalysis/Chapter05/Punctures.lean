import Lebl.GuideToCultivatingComplexAnalysis.Chapter05.Extensions
import Lebl.GuideToCultivatingComplexAnalysis.Chapter02.Roots
import Lebl.GuideToCultivatingComplexAnalysis.Chapter03.Schwarz
import Mathlib.Topology.Compactness.Lindelof
import Mathlib.Algebra.Polynomial.Reverse

noncomputable section
namespace Lebl.GuideToCultivatingComplexAnalysis.Chapter05
open Set Metric Filter Complex Bornology Chapter01 Chapter02 Chapter03 Chapter04
open scoped Topology ComplexConjugate
variable {f g : ℂ → ℂ} {p : ℂ} {r : ℝ} {S U : Set ℂ}

lemma offFinite (s : S.Finite) (p : ℂ) : ∀ᶠ z in 𝓝[≠] p, z ∉ S :=
  nhdsNE_le_cofinite p (show Sᶜ ∈ Filter.cofinite from mem_cofinite.mpr (by simpa using s))

lemma fillDiscMap (s : S.Finite) (d : Holomorphic f (disc \ S))
    (m : MapsTo f (disc \ S) (disc \ S)) :
    ∃ F, Holomorphic F disc ∧ EqOn f F (disc \ S) ∧ MapsTo F disc disc := by
  obtain ⟨F,D,e,b⟩ := fillDiscrete discOpen (discOpen.sdiff s.isClosed)
    (fun z _ _ => offFinite s z) d (M := 1) (fun z h => (show ‖f z‖ < 1 from (m h).1).le)
  refine ⟨F,D,e,fun z hz => lt_of_le_of_ne (b z hz) ?_⟩
  intro h
  have v := theorem_3_3_6 discOpen (by rw [unitDisc]; exact (convex_ball _ _).isPreconnected)
    ((p027_l15 discOpen).mp D) hz (by
      filter_upwards [discOpen.eventually_mem hz] with w hw
      exact (b w hw).trans h.ge)
  obtain ⟨w,hw,k⟩ := (((discOpen.eventually_mem hz).filter_mono nhdsWithin_le_nhds).and
    (offFinite s z)).exists
  have a : ‖f w‖ < 1 := (m ⟨hw,k⟩).1
  rw [e ⟨hw,k⟩,v w hw,h] at a
  exact a.false

lemma fillDiscAuto (s : S.Finite) (a : f ∈ Automorphisms (disc \ S)) :
    ∃ F ∈ Automorphisms disc, EqOn f F (disc \ S) ∧ MapsTo F (disc ∩ S) S := by
  obtain ⟨b,d,g,i,k⟩ := a
  obtain ⟨F,D,e,m⟩ := fillDiscMap s d b.mapsTo
  obtain ⟨G,K,l,n⟩ := fillDiscMap s k (i.1.mapsTo b.surjOn)
  have J : InvOn G F disc disc := by
    constructor
    · intro z hz
      have h : Tendsto (fun w => G (F w)) (𝓝[≠] z) (𝓝 (G (F z))) :=
        ((K _ (m hz)).continuousAt.comp (D z hz).continuousAt).continuousWithinAt
      refine tendsto_nhds_unique_of_eventuallyEq h (tendsto_id.mono_left nhdsWithin_le_nhds) ?_
      filter_upwards [nhdsWithin_le_nhds (discOpen.mem_nhds hz),offFinite s z] with w hw t
      rw [← e ⟨hw,t⟩,← l (b.mapsTo ⟨hw,t⟩),i.1 ⟨hw,t⟩,id_eq]
    intro z hz
    have h : Tendsto (fun w => F (G w)) (𝓝[≠] z) (𝓝 (F (G z))) :=
      ((D _ (n hz)).continuousAt.comp (K z hz).continuousAt).continuousWithinAt
    refine tendsto_nhds_unique_of_eventuallyEq h (tendsto_id.mono_left nhdsWithin_le_nhds) ?_
    filter_upwards [nhdsWithin_le_nhds (discOpen.mem_nhds hz),offFinite s z] with w hw t
    rw [← l ⟨hw,t⟩,← e (i.1.mapsTo b.surjOn ⟨hw,t⟩),i.2 ⟨hw,t⟩,id_eq]
  refine ⟨F,⟨⟨m,J.1.injOn,fun w hw => ⟨G w,n hw,J.2 hw⟩⟩,D,G,J,K⟩,e,?_⟩
  intro z hz
  by_contra u
  have v := (i.1.mapsTo b.surjOn (show F z ∈ disc \ S from ⟨m hz.1,u⟩)).2
  rw [l ⟨m hz.1,u⟩,J.1 hz.1] at v
  exact v hz.2

theorem exercise_5_2_2 (a : f ∈ Automorphisms (disc \ {0})) :
    ∃ θ : ℝ, ∀ z ∈ disc \ {0}, f z = exp (θ*I)*z := by
  obtain ⟨F,h,e,t⟩ := fillDiscAuto (finite_singleton _) a
  have j : F 0 = 0 := t ⟨zeroDisc,rfl⟩
  obtain ⟨θ,w⟩ := (lemma_3_5_1 h.2.1 h.1.mapsTo j).2.2 (Or.inr (autoNorm h j).2)
  exact ⟨θ,fun z hz => (e hz).trans (w z hz.1)⟩
abbrev PuncturedRotations := @exercise_5_2_2

theorem exercise_5_2_3 (a : f ∈ Automorphisms (disc \ {0,1/2})) :
    EqOn f id (disc \ {0,1/2}) ∨ EqOn f (fun z => (1-2*z)/(2-z)) (disc \ {0,1/2}) := by
  obtain ⟨F,h,e,t⟩ := fillDiscAuto ((finite_singleton _).insert _) a
  have u : (1/2:ℂ) ∈ disc := by norm_num [disc,norm_div]
  have n : F 0 ≠ F (1/2) := fun v => (by norm_num : (0:ℂ) ≠ 1/2) (h.1.injOn zeroDisc u v)
  have b : F (1/2) = 0 ∨ F (1/2) = 1/2 := t ⟨u,by simp⟩
  rcases (show F 0 = 0 ∨ F 0 = 1/2 from t ⟨zeroDisc,by simp⟩) with j|j
  · left
    obtain ⟨θ,w⟩ := (lemma_3_5_1 h.2.1 h.1.mapsTo j).2.2 (Or.inr (autoNorm h j).2)
    have m := b.resolve_left fun l => n (j.trans l.symm)
    have H : exp (θ*I) = 1 := by linear_combination 2*m - 2*w _ u
    intro z hz
    rw [e hz,w z hz.1,H,one_mul,id_eq]
  right
  have m := b.resolve_right fun l => n (j.trans l.symm)
  obtain ⟨q,hq,θ,w⟩ := proposition_3_5_3 h
  have eq : q = 1/2 := h.1.injOn hq u (by rw [m]; simp [w q hq,Shift,p088_l29])
  subst q
  have H : exp (θ*I) = -1 := by
    have k := w _ zeroDisc
    simp [Shift,p088_l29,j] at k
    linear_combination 2*k
  intro z hz
  have l : 2-z ≠ 0 := by
    intro y
    have v : ‖z‖ < 1 := hz.1
    rw [← sub_eq_zero.mp y] at v
    norm_num at v
  rw [e hz,w z hz.1,H]
  simp only [Shift,p088_l29,map_div₀,map_one,map_ofNat]
  field_simp [l,show (1:ℂ)-1/2*z ≠ 0 by intro v; apply l; linear_combination 2*v]
  <;> ring
abbrev TwicePuncturedAutomorphisms := @exercise_5_2_3

theorem exercise_5_2_5 :
    let h := fun z : ℝ × ℝ => z.1*z.2/(z.1^2+z.2^2)
    (∀ z ≠ 0, ContDiffAt ℝ ⊤ h z ∧ |h z| ≤ 1/2) ∧
      ¬∃ g : ℝ × ℝ → ℝ, ContinuousAt g 0 ∧ EqOn g h {0}ᶜ := by
  intro h
  constructor
  · rintro ⟨x,y⟩ m
    have v : 0 < x^2+y^2 := by
      by_cases e : x = 0
      · have l : y ≠ 0 := by rintro rfl; exact m (by simp [e])
        positivity
      positivity
    refine ⟨ContDiffAt.div (by fun_prop) (by fun_prop) v.ne',?_⟩
    change |x*y/(x^2+y^2)| ≤ 1/2
    rw [abs_div,abs_of_pos v,div_le_iff₀ v,abs_le]
    constructor <;> nlinarith [sq_nonneg (x-y),sq_nonneg (x+y)]
  rintro ⟨g,c,e⟩
  have L (y : ℝ) : g 0 = y/(1+y^2) := by
    have T : Tendsto (fun x : ℝ => (x,x*y)) (𝓝[≠] 0) (𝓝 0) := by
      have A : ContinuousAt (fun x : ℝ => (x,x*y)) 0 := by fun_prop
      simpa using! (A.continuousWithinAt (s := {0}ᶜ)).tendsto
    refine tendsto_nhds_unique_of_eventuallyEq (c.tendsto.comp T) tendsto_const_nhds ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    have a : x ≠ 0 := hx
    have b : x^2+(x*y)^2 ≠ 0 := by positivity
    change g (x,x*y) = _
    rw [e (show (x,x*y) ∈ ({0} : Set (ℝ × ℝ))ᶜ by simp [a])]
    change x*(x*y)/(x^2+(x*y)^2) = _
    field_simp [b,show (1:ℝ)+y^2 ≠ 0 by positivity]
    <;> ring
  have j := (L 0).symm.trans (L 1)
  norm_num at j
abbrev BoundedSmoothNonextension := exercise_5_2_5

lemma infinityGrowth (d : Differentiable ℂ f) {k : ℕ} (h : PoleOfOrder (InfinityGerm f) 0 k) :
    ∃ P : Polynomial ℂ, P.natDegree ≤ k ∧ ∀ z, f z = P.eval z := by
  obtain ⟨M,b⟩ := h.2.1
  have B : ∀ᶠ z in cobounded ℂ, ‖f z‖ ≤ M*‖z‖^k := by
    filter_upwards [tendsto_inv₀_cobounded'.eventually b,
      tendsto_norm_cobounded_atTop.eventually (eventually_gt_atTop 0)] with z a n
    simp only [clearPower,InfinityGerm,p128_l22,sub_zero,one_div,inv_inv,norm_mul,norm_pow,
      norm_inv,inv_pow,inv_mul_eq_div,norm_div] at a
    exact (div_le_iff₀ (pow_pos n k)).mp a
  rw [Metric.cobounded_eq_cocompact] at B
  obtain ⟨K,u,s⟩ := mem_cocompact.mp B
  obtain ⟨N,v⟩ := isBounded_iff_forall_norm_le.mp (u.image d.continuous).isBounded
  let C := max 1 (max M N)
  have a : 1 ≤ C := le_max_left _ _
  have l : M ≤ C := (le_max_left M N).trans (le_max_right _ _)
  have j : N ≤ C := (le_max_right M N).trans (le_max_right _ _)
  apply exercise_3_3_29 d k (zero_lt_one.trans_le a)
  intro z
  by_cases q : z ∈ K
  · exact ((v _ (mem_image_of_mem _ q)).trans j).trans
      (le_mul_of_one_le_right (by linarith) (one_le_pow₀ (by simp)))
  exact (show ‖f z‖ ≤ M*‖z‖^k from s q).trans (mul_le_mul l (pow_le_pow_left₀ (norm_nonneg _)
    (le_add_of_nonneg_left zero_le_one) k) (by positivity) (by linarith))

lemma infinityPolynomial (P : Polynomial ℂ) (h : 0 < P.natDegree) :
    PoleOfOrder (InfinityGerm (fun z => P.eval z)) 0 P.natDegree := by
  let F := InfinityGerm (fun z => P.eval z)
  let R := fun z => P.reverse.eval z
  have A := analytic isOpen_univ (proposition_2_1_2 P.reverse) 0 trivial
  have n : R 0 ≠ 0 := by
    rw [show R 0 = P.reverse.coeff 0 from (Polynomial.coeff_zero_eq_eval_zero _).symm,
      Polynomial.coeff_zero_reverse,Polynomial.leadingCoeff_ne_zero]
    rintro rfl
    simp at h
  let G := fun z : ℂ => z^P.natDegree*(R z)⁻¹
  have D : AnalyticAt ℂ G 0 := (analyticAt_id.pow _).mul (A.inv n)
  have v : ZeroOfOrder G 0 P.natDegree :=
    ⟨h,D,D.analyticOrderAt_eq_natCast.mpr
      ⟨fun z => (R z)⁻¹,A.inv n,inv_ne_zero n,Eventually.of_forall fun z => by simp [G]⟩⟩
  have e : F⁻¹ =ᶠ[𝓝[≠] (0:ℂ)] G := by
    filter_upwards [self_mem_nhdsWithin] with z hz
    letI : Invertible z⁻¹ := invertibleOfNonzero (inv_ne_zero (show z ≠ 0 from hz))
    have t := Polynomial.eval₂_reverse_mul_pow (RingHom.id ℂ) z⁻¹ P
    rw [invOf_eq_inv,inv_inv,Polynomial.eval₂_id,Polynomial.eval₂_id] at t
    change (P.eval (1/z))⁻¹ = _
    rw [one_div,← t]
    simp [G,R,inv_pow,mul_comm]
  have a : Pole F 0 :=
    ⟨p128_l24 P.differentiable,(p126_l37 v).1.2.congr' (by simpa using e.symm.inv)⟩
  exact reciprocalOrder a v e

theorem exercise_5_2_18 (d : Differentiable ℂ f) :
    (Pole (InfinityGerm f) 0 ↔ ∃ P : Polynomial ℂ, 0 < P.natDegree ∧ ∀ z, f z = P.eval z) ∧
      ∀ P : Polynomial ℂ, 0 < P.natDegree → (∀ z, f z = P.eval z) →
        PoleOfOrder (InfinityGerm f) 0 P.natDegree := by
  have D (P : Polynomial ℂ) (h : 0 < P.natDegree) (e : ∀ z, f z = P.eval z) :
      PoleOfOrder (InfinityGerm f) 0 P.natDegree := by
    rw [funext e]
    exact infinityPolynomial P h
  refine ⟨⟨fun h => ?_,by rintro ⟨P,k,e⟩; exact (D P k e).1⟩,D⟩
  obtain ⟨k,_,v,_⟩ := corollary_5_2_3_i h
  obtain ⟨P,_,e⟩ := infinityGrowth d v
  refine ⟨P,Nat.pos_of_ne_zero fun t => ?_,e⟩
  have A : AnalyticAt ℂ (InfinityGerm f) 0 := by
    have E : InfinityGerm f = fun _ => P.coeff 0 := by
      funext z
      simp only [InfinityGerm,p128_l22,e]
      conv_lhs => rw [Polynomial.eq_C_of_natDegree_eq_zero t,Polynomial.eval_C]
    rw [E]
    exact analyticAt_const
  exact noPoleAtAnalytic h A
abbrev PolynomialInfinityOrder := @exercise_5_2_18

lemma puncturedConnected (p : ℂ) (h : 0 < r) : IsPreconnected (ball p r \ {p}) := by
  let V := {w : ℂ | w.re < Real.log r}
  have b : Convex ℝ V := convex_halfSpace_lt reCLM.toLinearMap.isLinear _
  have e : (fun w => exp w+p) '' V = ball p r \ {p} := by
    ext z
    constructor
    · rintro ⟨w,hw,rfl⟩
      exact ⟨by simpa [mem_ball,dist_eq_norm,norm_exp] using (Real.lt_log_iff_exp_lt h).mp hw,
        by simp [exp_ne_zero]⟩
    intro hz
    have n : z-p ≠ 0 := sub_ne_zero.mpr hz.2
    refine ⟨log (z-p),?_,by dsimp only; rw [exp_log n,sub_add_cancel]⟩
    change (log (z-p)).re < _
    rw [log_re]
    exact Real.log_lt_log (norm_pos_iff.mpr n) (by simpa [mem_ball,dist_eq_norm] using hz.1)
  rw [← e]
  exact b.isPreconnected.image _ (continuous_exp.add continuous_const).continuousOn

theorem exercise_5_2_23_a (e : Essential f p) (h : 0 < r)
    (d : Holomorphic f (ball p r \ {p})) :
    (fun z => ‖f z‖) '' (ball p r \ {p}) = Ioi 0 ∨
    (fun z => ‖f z‖) '' (ball p r \ {p}) = Ici 0 := by
  have H : Ioi (0:ℝ) ⊆ (fun z => ‖f z‖) '' (ball p r \ {p}) := by
    intro t ht
    obtain ⟨_,u,x,hx,rfl⟩ := Metric.dense_iff.mp (theorem_5_2_7 e h) 0 t ht
    obtain ⟨_,v,y,hy,rfl⟩ := Metric.dense_iff.mp (theorem_5_2_7 e h) (t+1) 1 one_pos
    refine (puncturedConnected p h).intermediate_value hx hy
      (proposition_2_1_3 d).norm ⟨(mem_ball_zero_iff.mp u).le,?_⟩
    have a := norm_sub_norm_le ((t:ℂ)+1) (f y)
    rw [← dist_eq_norm,dist_comm,← ofReal_one,← ofReal_add,norm_real,Real.norm_eq_abs,
      abs_of_pos (add_pos ht one_pos)] at a
    rw [ofReal_add,ofReal_one] at a
    linarith [mem_ball.mp v]
  by_cases b : 0 ∈ (fun z => ‖f z‖) '' (ball p r \ {p})
  · right
    exact Subset.antisymm (by rintro _ ⟨z,_,rfl⟩; exact norm_nonneg _) fun t ht =>
      (show 0 ≤ t from ht).eq_or_lt.elim (fun j => j ▸ b) fun j => H j
  left
  exact Subset.antisymm (by
    rintro _ ⟨z,hz,rfl⟩
    exact lt_of_le_of_ne (norm_nonneg _) fun j => b ⟨z,hz,j.symm⟩) H
abbrev EssentialModuli := @exercise_5_2_23_a

theorem exercise_5_2_23_b :
    let D := ball (0:ℂ) 1 \ {0}
    ∃ f g : ℂ → ℂ, Holomorphic f D ∧ Holomorphic g D ∧ Essential f 0 ∧ Essential g 0 ∧
      (fun z => ‖f z‖) '' D = Ioi 0 ∧ (fun z => ‖g z‖) '' D = Ici 0 := by
  intro D
  let F := fun z : ℂ => exp (1/z)
  let G := fun z => F z-exp 2
  have d : Holomorphic F D :=
    fun z hz => ((differentiableAt_const _).div (differentiableAt_fun_id (x := z)) (show z ≠ 0 from hz.2)).cexp
  have k : Holomorphic G D := fun z hz => (d z hz).sub_const _
  have i := puncture isOpen_ball (mem_ball_self one_pos) k
  have e : Essential G 0 := by
    apply (wild i).mpr
    intro m
    apply (wild p128_l11.1).mp p128_l11
    apply (m.add (MeromorphicAt.const (exp 2) 0)).congr
    exact Eventually.of_forall fun z => by simp [G,F]
  refine ⟨F,G,d,k,p128_l11,e,(exercise_5_2_23_a p128_l11 one_pos d).resolve_right ?_,
    (exercise_5_2_23_a e one_pos k).resolve_left ?_⟩
  · intro b
    obtain ⟨z,_,hz⟩ := (show (0:ℝ) ∈ (fun z => ‖F z‖) '' D by rw [b]; exact mem_Ici.mpr le_rfl)
    exact exp_ne_zero _ (norm_eq_zero.mp hz)
  intro b
  have j : (0:ℝ) ∈ (fun z => ‖G z‖) '' D :=
    ⟨1/2,by norm_num [D,mem_ball,norm_div],by norm_num [G,F]⟩
  rw [b] at j
  exact lt_irrefl _ (mem_Ioi.mp j)
abbrev BothEssentialModulusImages := exercise_5_2_23_b

theorem exercise_5_2_24_corrected (e : Essential f p) (h : 0 < r) {a b : ℂ} (n : a ≠ b) :
    ((f '' (ball p r \ {p})) ∩ segment ℝ a b).Nonempty := by
  let F := fun z => 2*(2*f z-a-b)/(b-a)
  have u : b-a ≠ 0 := sub_ne_zero.mpr n.symm
  by_contra s
  have v : ∀ᶠ z in 𝓝[≠] p, F z ∈ Chapter02.cut := by
    filter_upwards [nhdsWithin_le_nhds (ball_mem_nhds p h),self_mem_nhdsWithin] with z hz k
    by_contra l
    change ¬ ((F z).im ≠ 0 ∨ 2 < |(F z).re|) at l
    push Not at l
    obtain ⟨m,t⟩ := abs_le.mp l.2
    refine s ⟨f z,⟨z,⟨hz,k⟩,rfl⟩,(2-(F z).re)/4,(2+(F z).re)/4,by linarith,
      by linarith,by ring,?_⟩
    have A : ((F z).re:ℂ) = F z := by apply Complex.ext <;> simp [l.1]
    rw [real_smul,real_smul]
    push_cast
    rw [A]
    unfold F
    field_simp [u]
    <;> ring
  obtain ⟨j,_,g,i,d⟩ := exercise_2_2_17.2
  have L : Isolated (g ∘ F) p := by
    filter_upwards [e.1,v] with z dz vz
    exact (d _ vz).comp z ((((dz.const_mul 2).sub_const a).sub_const b).const_mul 2 |>.div_const _)
  have M := meromorphicFill ((boundedExtension L).mp
    ⟨1,v.mono fun z hz => (i.1.mapsTo j.surjOn hz).1.le⟩)
  have W : MeromorphicAt F p := (M.add M.inv).congr (v.mono fun _ hz => i.2 hz)
  apply (wild e.1).mp e
  apply ((((W.mul (MeromorphicAt.const (b-a) p)).div (MeromorphicAt.const 4 p)).add
    (MeromorphicAt.const ((a+b)/2) p))).congr
  exact Eventually.of_forall fun z => by
    change F z*(b-a)/4+(a+b)/2 = f z
    unfold F
    field_simp [u]
    <;> ring
abbrev EssentialMeetsNontrivialSegment := @exercise_5_2_24_corrected

theorem p136_l58_corrected (d : WithPoles f U S)
    (n : ∀ z ∈ U, meromorphicOrderAt f z ≠ ⊤) : (U \ Good f).Countable := by
  apply IsLindelof.of_coe.countable_of_isDiscrete
  rw [isDiscrete_iff_nhdsNE]
  intro z hz
  have m := goodMeromorphic d z hz.1
  rw [inf_principal_eq_bot]
  filter_upwards [m.eventually_analyticAt,
    (meromorphicOrderAt_ne_top_iff_eventually_ne_zero m).mp (n z hz.1)] with w a b
  exact fun k => k.2 ⟨a,b⟩
abbrev CountableNonflatDivisor := @p136_l58_corrected

end Lebl.GuideToCultivatingComplexAnalysis.Chapter05
