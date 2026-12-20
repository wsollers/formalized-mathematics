import Lebl.GuideToCultivatingComplexAnalysis.Chapter05.Inverses
import Lebl.GuideToCultivatingComplexAnalysis.Chapter05.Density
import Lebl.GuideToCultivatingComplexAnalysis.Chapter05.Punctures
import Lebl.GuideToCultivatingComplexAnalysis.Chapter01.Fractional

noncomputable section
namespace Lebl.GuideToCultivatingComplexAnalysis.Chapter05
open Set Filter Complex Bornology Chapter01 Chapter02
open scoped Topology OnePoint
variable {F : RiemannSphere → RiemannSphere} {p : RiemannSphere}

private def sourceChart (p : RiemannSphere) := p.elim
  (fun z : ℂ => Reciprocal (finPt z)) (fun c => fun z => finPt (c+z))

private lemma chartZero (p) : sourceChart p 0 = p := by
  cases p using OnePoint.rec with
  | infty => exact recipZero
  | coe c => exact congrArg finPt (add_zero c)

private lemma chartMap (p) : map (sourceChart p) (𝓝 0) = 𝓝 p := by
  cases p using OnePoint.rec with
  | infty =>
    change map (Reciprocal ∘ finPt) (𝓝 0) = _
    rw [← map_map,← OnePoint.nhds_coe_eq,p019_l04]
  | coe c =>
    change map (finPt ∘ (c+·)) (𝓝 0) = _
    rw [← map_map,map_add_left_nhds_zero,OnePoint.nhds_coe_eq]

private lemma chartData (h : SphereHolomorphicAt F p) :
    ∃ (T : RiemannSphere ≃ₜ RiemannSphere) (g : ℂ → ℂ), AnalyticAt ℂ g 0 ∧
      T (F p) = finPt (g 0) ∧ ∀ᶠ z in 𝓝 0, T (F (sourceChart p z)) = finPt (g z) := by
  classical
  obtain ⟨g,a,b⟩ := h
  let T := if F p = ∞ then reciprocalHomeo else Homeomorph.refl RiemannSphere
  have e : ∀ᶠ z in 𝓝 0, T (F (sourceChart p z)) = finPt (g z) := by
    by_cases j : F p = ∞
    · simp only [T,if_pos j]
      simpa only [if_pos j] using! b
    · simp only [T,if_neg j]
      simpa only [if_neg j] using! b
  exact ⟨T,g,a,by simpa only [chartZero] using e.self_of_nhds,e⟩

private lemma sphereContinuous (h : ∀ p, SphereHolomorphicAt F p) : Continuous F := by
  rw [continuous_iff_continuousAt]
  intro p
  obtain ⟨T,g,a,b,e⟩ := chartData (h p)
  have H := (T.symm.continuous.tendsto (finPt (g 0))).comp
    ((OnePoint.continuous_coe.tendsto (g 0)).comp a.continuousAt.tendsto)
  rw [← show T (F p) = _ from b,T.symm_apply_apply] at H
  rw [ContinuousAt,← chartMap p,tendsto_map'_iff]
  apply H.congr'
  filter_upwards [e] with z hz
  simp only [Function.comp_apply,← hz,T.symm_apply_apply]

private lemma sphereIdentity (h : ∀ p, SphereHolomorphicAt F p) {w : RiemannSphere}
    (e : ∃ᶠ z in 𝓝[≠] p, F z = w) : ∀ᶠ z in 𝓝 p, F z = w := by
  have v : F p = w := by
    have c : IsClosed (F ⁻¹' {w}) := isClosed_singleton.preimage (sphereContinuous h)
    exact isClosed_iff_frequently.mp c p (e.filter_mono nhdsWithin_le_nhds)
  subst w
  obtain ⟨T,g,a,b,t⟩ := chartData (h p)
  have E : ∀ᶠ z in 𝓝 0, g z = g 0 := by
    apply (a.eventually_eq_or_eventually_ne (analyticAt_const (v := g 0))).resolve_right
    intro j
    apply e
    rw [eventually_nhdsWithin_iff,← chartMap p,eventually_map]
    filter_upwards [t,eventually_nhdsWithin_iff.mp j] with z hz u n k
    have N : z ≠ 0 := by rintro rfl; exact n (chartZero p)
    exact u N (OnePoint.coe_injective (hz.symm.trans ((congrArg T k).trans b)))
  rw [← chartMap p,eventually_map]
  filter_upwards [t,E] with z hz k
  exact T.injective (hz.trans ((congrArg finPt k).trans b.symm))

private lemma sphereNonflat (h : ∀ p, SphereHolomorphicAt F p)
    (n : ¬∃ w, ∀ z, F z = w) (p) : ¬∀ᶠ z in 𝓝 p, F z = F p := by
  let S := {z | F z = F p}
  have c : IsClosed (interior S) := by
    apply isClosed_of_closure_subset
    intro x hx
    by_contra j
    apply j
    apply mem_interior_iff_mem_nhds.mpr
    apply sphereIdentity h
    intro l
    obtain ⟨z,hz,k⟩ := mem_closure_iff_nhds.mp hx _ (eventually_nhdsWithin_iff.mp l)
    have u : z ≠ x := by rintro rfl; exact j k
    exact hz u (interior_subset (s := S) k)
  intro l
  have b := (show IsClopen (interior S) from ⟨c,isOpen_interior⟩).eq_univ
    ⟨p,mem_interior_iff_mem_nhds.mpr l⟩
  exact n ⟨F p,fun z => interior_subset (s := S) (show z ∈ interior S by rw [b]; trivial)⟩

theorem exercise_5_2_25_corrected (h : ∀ p, SphereHolomorphicAt F p)
    (n : ¬∃ w, ∀ z, F z = w) (w : RiemannSphere) : {z | F z = w}.Finite := by
  by_contra b
  obtain ⟨z,_,k⟩ := Set.Infinite.exists_accPt_of_subset_isCompact b p020_l08 (subset_univ _)
  have j := sphereIdentity h (w := w) (accPt_iff_frequently_nhdsNE.mp k)
  exact sphereNonflat h n z (j.mono fun _ t => t.trans j.self_of_nhds.symm)
abbrev FiniteNonconstantSphereFibers := @exercise_5_2_25_corrected

theorem exercise_5_2_26 (h : ∀ p, SphereHolomorphicAt F p) :
    (∃ w, ∀ z, F z = w) ∨ Function.Surjective F := by
  refine or_iff_not_imp_left.mpr fun n => ?_
  have o : IsOpen (range F) := by
    apply isOpen_iff_mem_nhds.mpr
    rintro _ ⟨p,rfl⟩
    obtain ⟨T,g,a,b,e⟩ := chartData (h p)
    have k : ¬∀ᶠ z in 𝓝 0, g z = g 0 := by
      intro v
      apply sphereNonflat h n p
      rw [← chartMap p,eventually_map]
      filter_upwards [e,v] with z hz u
      exact T.injective (hz.trans ((congrArg finPt u).trans b.symm))
    have H : ∀ᶠ w in 𝓝 (g 0), T.symm (finPt w) ∈ range F := by
      filter_upwards [imageNhd a k e] with w hw
      obtain ⟨z,hz,rfl⟩ := hw
      exact ⟨sourceChart p z,by rw [← hz,T.symm_apply_apply]⟩
    have Y : ∀ᶠ w in map T.symm (𝓝 (T (F p))), w ∈ range F := by
      rw [eventually_map,b,OnePoint.nhds_coe_eq,eventually_map]
      exact H
    rwa [T.symm_map_nhds_eq] at Y
  have c : IsClopen (range F) := ⟨(isCompact_range (sphereContinuous h)).isClosed,o⟩
  exact range_eq_univ.mp (c.eq_univ (range_nonempty _))
abbrev SphereConstantOrOnto := @exercise_5_2_26

private def scalar (p : RiemannSphere) : ℂ := p.elim 0 id

private lemma scalarInv (p : RiemannSphere) : scalar (Reciprocal p) = (scalar p)⁻¹ := by
  cases p using OnePoint.rec with
  | infty => simp [scalar]
  | coe z =>
    by_cases h : z = 0
    · subst z; rw [recipZero]; simp [scalar,finPt]
    rw [recipFin h]; rfl

private def planeValue (F : RiemannSphere → RiemannSphere) (z : ℂ) := scalar (F (finPt z))

private lemma planeRegular (h : ∀ p, SphereHolomorphicAt F p) {p : ℂ}
    (u : F (finPt p) ≠ ∞) : AnalyticAt ℂ (planeValue F) p := by
  classical
  obtain ⟨g,a,b⟩ := h (finPt p)
  have E : ∀ᶠ t in 𝓝 (0:ℂ), F (finPt (p+t)) = finPt (g t) := by
    simpa only [if_neg u,id_eq] using! b
  apply (a.comp_of_eq (show AnalyticAt ℂ (fun z => z-p) p from
    analyticAt_id.sub analyticAt_const) (sub_self _)).congr
  rw [← map_add_left_nhds_zero p,Filter.EventuallyEq,eventually_map]
  filter_upwards [E] with t ht
  simp only [Function.comp_apply,show p+t-p = t by ring,planeValue,ht]
  rfl

private lemma planePole (h : ∀ p, SphereHolomorphicAt F p)
    (n : ¬∃ w, ∀ z, F z = w) {p : ℂ} (u : F (finPt p) = ∞) :
    ∃ k : ℕ, PoleOfOrder (planeValue F) p k := by
  classical
  obtain ⟨g,a,b⟩ := h (finPt p)
  have E : ∀ᶠ t in 𝓝 (0:ℂ), Reciprocal (F (finPt (p+t))) = finPt (g t) := by
    simpa only [if_pos u] using! b
  have A : AnalyticAt ℂ (planeValue F)⁻¹ p := by
    apply (a.comp_of_eq (show AnalyticAt ℂ (fun z => z-p) p from
      analyticAt_id.sub analyticAt_const) (sub_self _)).congr
    rw [← map_add_left_nhds_zero p,Filter.EventuallyEq,eventually_map]
    filter_upwards [E] with t ht
    simp only [Function.comp_apply,show p+t-p = t by ring,Pi.inv_apply,planeValue,← scalarInv,ht]
    rfl
  have z : (planeValue F)⁻¹ p = 0 := by simp [planeValue,u,scalar]
  have L : ∀ᶠ t in 𝓝[≠] p, (planeValue F)⁻¹ t ≠ 0 := by
    refine (A.eventually_eq_zero_or_eventually_ne_zero).resolve_left fun l => ?_
    apply sphereNonflat h n (finPt p)
    rw [OnePoint.nhds_coe_eq,eventually_map,← map_add_left_nhds_zero p,eventually_map]
    rw [← map_add_left_nhds_zero p,eventually_map] at l
    filter_upwards [E,l] with t ht k
    have j : g t = 0 := by
      change (scalar (F (finPt (p+t))))⁻¹ = 0 at k
      rw [← scalarInv,ht] at k
      exact k
    apply recipTwice.injective
    rw [u,recipInf]
    exact ht.trans (congrArg finPt j)
  obtain ⟨k,v⟩ := isolatedOrder A z L
  exact ⟨k,by simpa using p126_l37 v⟩

private lemma infinityMeromorphic (h : ∀ p, SphereHolomorphicAt F p) :
    MeromorphicAt (InfinityGerm (planeValue F)) 0 := by
  classical
  obtain ⟨g,a,b⟩ := h ∞
  by_cases u : F ∞ = ∞
  · apply a.meromorphicAt.inv.congr
    filter_upwards [self_mem_nhdsWithin,b.filter_mono nhdsWithin_le_nhds] with z hz k
    have j : Reciprocal (F (Reciprocal (finPt z))) = finPt (g z) := by
      simpa only [if_pos u] using! k
    rw [recipFin hz] at j
    have l := congrArg scalar j
    rw [scalarInv] at l
    change (g z)⁻¹ = scalar (F (finPt (1/z)))
    rw [one_div,← inv_inv (scalar _),l]; rfl
  apply a.meromorphicAt.congr
  filter_upwards [self_mem_nhdsWithin,b.filter_mono nhdsWithin_le_nhds] with z hz k
  have j : F (Reciprocal (finPt z)) = finPt (g z) := by simpa only [if_neg u,id_eq] using! k
  rw [recipFin hz] at j
  change g z = scalar (F (finPt (1/z)))
  rw [one_div,j]; rfl

private lemma entireRational {f : ℂ → ℂ} (d : Differentiable ℂ f)
    (m : MeromorphicAt (InfinityGerm f) 0) : ∃ P : Polynomial ℂ, ∀ z, f z = P.eval z := by
  rcases (tame (p128_l24 d)).mp m with j|j
  · obtain ⟨c,l⟩ := finiteLimit j
    have T : Tendsto f (cocompact ℂ) (𝓝 c) := by
      rw [← Metric.cobounded_eq_cocompact]
      simpa [InfinityGerm,p128_l22,Function.comp_def] using l.comp tendsto_inv₀_cobounded'
    exact ⟨Polynomial.C c,fun z => by rw [d.eq_const_of_tendsto_cocompact T,Polynomial.eval_C]; rfl⟩
  obtain ⟨P,_,e⟩ := (exercise_5_2_18 d).1.mp j
  exact ⟨P,e⟩

theorem exercise_5_2_27 (h : ∀ p, SphereHolomorphicAt F p) :
    ∃ P Q : Polynomial ℂ, (∀ z, P.eval z ≠ 0 ∨ Q.eval z ≠ 0) ∧
      (∀ z, F (finPt z) = ratio (P.eval z) (Q.eval z)) ∧
      Tendsto (fun z => ratio (P.eval z) (Q.eval z)) (cobounded ℂ) (𝓝 (F ∞)) := by
  classical
  suffices R : ∃ P Q : Polynomial ℂ, (∀ z, P.eval z ≠ 0 ∨ Q.eval z ≠ 0) ∧
      ∀ z, F (finPt z) = ratio (P.eval z) (Q.eval z) by
    obtain ⟨P,Q,a,e⟩ := R
    exact ⟨P,Q,a,e,((sphereContinuous h).continuousAt.tendsto.comp finiteToInfinity).congr'
      (Eventually.of_forall e)⟩
  by_cases n : ∃ w, ∀ z, F z = w
  · obtain ⟨w,e⟩ := n
    cases w using OnePoint.rec with
    | infty => exact ⟨1,0,by simp,by simp [ratio,e]⟩
    | coe w => exact ⟨Polynomial.C w,1,by simp,by simp [ratio,e,finPt]⟩
  let S := {z : ℂ | F (finPt z) = ∞}
  have T : S.Finite := (exercise_5_2_25_corrected h n ∞).preimage OnePoint.coe_injective.injOn
  choose! k K using (show ∀ z ∈ S, ∃ k, PoleOfOrder (planeValue F) z k from
    fun _ hz => planePole h n hz)
  let W := T.toFinset
  let Q := ∏ z ∈ W, (Polynomial.X-Polynomial.C z)^k z
  have q (w : ℂ) : Q.eval w = ∏ z ∈ W, (w-z)^k z := by
    simp [Q,Polynomial.eval_prod]
  have N (w : ℂ) (hw : w ∉ S) : Q.eval w ≠ 0 := by
    rw [q]
    exact Finset.prod_ne_zero_iff.mpr fun z hz => pow_ne_zero _
      (sub_ne_zero.mpr (ne_of_mem_of_not_mem (T.mem_toFinset.mp hz) hw).symm)
  let g := fun z => Q.eval z * planeValue F z
  have germs (w : ℂ) : ∃ G : ℂ → ℂ, AnalyticAt ℂ G w ∧ g =ᶠ[𝓝[≠] w] G ∧
      (w ∈ S → G w ≠ 0) := by
    by_cases l : w ∈ S
    case neg =>
      exact ⟨g,(analytic isOpen_univ (proposition_2_1_2 Q) _ trivial).mul (planeRegular h l),
        .rfl,fun u => (l u).elim⟩
    obtain ⟨u,a,b,e⟩ := p126_l34 (K w l)
    let H := fun z => ∏ x ∈ W.erase w, (z-x)^k x
    have D : AnalyticAt ℂ H w := Finset.analyticAt_fun_prod _ fun x _ =>
      (analyticAt_id.sub analyticAt_const).pow _
    refine ⟨fun z => H z*u z,D.mul a,?_,fun _ => mul_ne_zero ?_ b⟩
    · filter_upwards [e,self_mem_nhdsWithin] with z hz j
      unfold g H
      rw [q,← W.mul_prod_erase _ (T.mem_toFinset.mpr l),hz]
      field_simp [sub_ne_zero.mpr (show z ≠ w from j)]
    exact Finset.prod_ne_zero_iff.mpr fun x hx =>
      pow_ne_zero _ (sub_ne_zero.mpr (Finset.mem_erase.mp hx).1.symm)
  choose G A E B using germs
  let H := fun z => G z z
  have e (z) (hz : z ∉ S) : H z = g z := by
    have a : AnalyticAt ℂ g z :=
      (analytic isOpen_univ (proposition_2_1_2 Q) _ trivial).mul (planeRegular h hz)
    exact tendsto_nhds_unique_of_eventuallyEq (A z).continuousAt.continuousWithinAt.tendsto
      a.continuousAt.continuousWithinAt.tendsto (E z).symm
  have d : Differentiable ℂ H := by
    intro z
    apply (A z).differentiableAt.congr_of_eventuallyEq
    filter_upwards [eventually_nhdsWithin_iff.mp ((offFinite T z).and (E z))] with w hw
    by_cases l : w = z
    · subst w; rfl
    exact (e w (hw l).1).trans (hw l).2
  have M : MeromorphicAt (InfinityGerm (fun z => Q.eval z)) 0 := by
    rcases Q.natDegree.eq_zero_or_pos with l|l
    · rw [Polynomial.eq_C_of_natDegree_eq_zero l]
      simp only [InfinityGerm,p128_l22,Polynomial.eval_C]
      exact analyticAt_const.meromorphicAt
    exact meromorphicPole (infinityPolynomial Q l).1
  have L : MeromorphicAt (InfinityGerm H) 0 := by
    apply (M.mul (infinityMeromorphic h)).congr
    have U : ∀ᶠ z in cobounded ℂ, z ∉ S := by
      rw [Metric.cobounded_eq_cocompact]
      exact mem_cocompact.mpr ⟨S,T.isCompact,subset_rfl⟩
    filter_upwards [tendsto_inv₀_nhdsNE_zero.eventually U] with z hz
    simpa [InfinityGerm,p128_l22,g,one_div] using (e _ hz).symm
  obtain ⟨P,Y⟩ := entireRational d L
  refine ⟨P,Q,fun z => ?_,fun z => ?_⟩
  · by_cases l : z ∈ S
    · left; rw [← Y]; exact B z l
    exact Or.inr (N z l)
  by_cases l : z ∈ S
  · have t : Q.eval z = 0 := by
      rw [q,← W.mul_prod_erase _ (T.mem_toFinset.mpr l),sub_self,
        zero_pow (poleSigned (K z l)).1.ne',zero_mul]
    rw [ratio,if_pos t]
    exact l
  rw [ratio,if_neg (N z l),← Y,e z l]
  unfold g
  rw [mul_div_cancel_left₀ _ (N z l)]
  unfold planeValue
  cases C : F (finPt z) using OnePoint.rec with
  | infty => exact (l C).elim
  | coe x => rfl
abbrev RationalSphereMaps := @exercise_5_2_27

private lemma finiteLftGerm (M : LFT) (g : ℂ → ℂ) (a : AnalyticAt ℂ g 0)
    (h : M • finPt (g 0) ≠ ∞) :
    ∃ f : ℂ → ℂ, AnalyticAt ℂ f 0 ∧ ∀ᶠ z in 𝓝 0, M • finPt (g z) = finPt (f z) := by
  let D := fun z => M 1 0*g z + M 1 1
  have u : AnalyticAt ℂ D 0 := (analyticAt_const.mul a).add analyticAt_const
  have n : D 0 ≠ 0 := by
    intro k
    exact h (by rw [p021_l20,ratio,if_pos k])
  refine ⟨fun z => (M 0 0*g z + M 0 1)/D z,
    ((analyticAt_const.mul a).add analyticAt_const).div u n,?_⟩
  filter_upwards [u.continuousAt.eventually (isOpen_ne.mem_nhds n)] with z hz
  rw [p021_l20,ratio,if_neg hz]

private lemma lftChart (M : LFT) (p) : ∃ A : LFT, ∀ z, M • sourceChart p z = A • finPt z := by
  cases p using OnePoint.rec with
  | infty => exact ⟨M*Inversion,fun z => by rw [mul_smul,p022_l18]; rfl⟩
  | coe c =>
    refine ⟨M*Translation c,fun z => ?_⟩
    rw [mul_smul,translateFin,add_comm]
    rfl

theorem p131_l07 (M : LFT) (p) : SphereHolomorphicAt (fun z => M • z) p := by
  classical
  obtain ⟨A,e⟩ := lftChart M p
  have E : A • finPt 0 = M • p := by rw [← e,chartZero]
  by_cases n : M • p = ∞
  · obtain ⟨g,a,b⟩ := finiteLftGerm (Inversion*A) id analyticAt_id (by
      rw [id_eq,mul_smul,E,n,p022_l18,recipInf]; exact OnePoint.coe_ne_infty _)
    refine ⟨g,a,?_⟩
    filter_upwards [b] with z hz
    change (if M • p = ∞ then Reciprocal else id) (M • sourceChart p z) = _
    rw [if_pos n,e,← p022_l18,← mul_smul]
    exact hz
  obtain ⟨g,a,b⟩ := finiteLftGerm A id analyticAt_id (by rwa [id_eq,E])
  refine ⟨g,a,?_⟩
  filter_upwards [b] with z hz
  change (if M • p = ∞ then Reciprocal else id) (M • sourceChart p z) = _
  rw [if_neg n,id_eq,e]
  exact hz
abbrev FractionalSphereHolomorphy := p131_l07

private lemma finiteNormalized (h : SphereHolomorphicAt F p) (M : LFT)
    (n : M • F p ≠ ∞) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g 0 ∧ ∀ᶠ z in 𝓝 0, M • F (sourceChart p z) = finPt (g z) := by
  classical
  obtain ⟨f,a,b⟩ := h
  by_cases k : F p = ∞
  · have B : ∀ᶠ z in 𝓝 0, F (sourceChart p z) = Inversion • finPt (f z) := by
      filter_upwards [b] with z hz
      rw [p022_l18,← hz,if_pos k,recipTwice _]; rfl
    obtain ⟨g,u,l⟩ := finiteLftGerm (M*Inversion) f a (by
      rw [mul_smul,← B.self_of_nhds,chartZero]; exact n)
    refine ⟨g,u,?_⟩
    filter_upwards [B,l] with z hz v
    rw [hz,← mul_smul,v]
  have B : ∀ᶠ z in 𝓝 0, F (sourceChart p z) = finPt (f z) := by
    simpa only [if_neg k,id_eq] using! b
  obtain ⟨g,u,l⟩ := finiteLftGerm M f a (by rw [← B.self_of_nhds,chartZero]; exact n)
  refine ⟨g,u,?_⟩
  filter_upwards [B,l] with z hz v
  rw [hz,v]

theorem exercise_5_2_28 (h : ∀ p, SphereHolomorphicAt F p) (i : Function.Injective F) :
    ∃ M : LFT, ∀ z, F z = M • z := by
  obtain ⟨M,b⟩ : ∃ M : LFT, M • F ∞ = ∞ := by
    cases F ∞ using OnePoint.rec with
    | infty => exact ⟨1,one_smul _ _⟩
    | coe c => exact ⟨Inversion*Translation (-c),by rw [mul_smul,translateFin,
        add_neg_cancel,p022_l18,recipZero]⟩
  have s := (exercise_5_2_26 h).resolve_left (by
    rintro ⟨w,e⟩
    exact OnePoint.coe_ne_infty (0:ℂ) (i ((e _).trans (e _).symm)))
  let H := fun z => M • F z
  have j : Function.Injective H := fun _ _ e =>
    i (by simpa [H] using congrArg (fun z : RiemannSphere => M⁻¹ • z) e)
  have N (z) : H (finPt z) ≠ ∞ :=
    fun e => OnePoint.coe_ne_infty z (j (e.trans b.symm))
  choose g E using (show ∀ z, ∃ w, H (finPt z) = finPt w from by
    intro z
    cases a : H (finPt z) using OnePoint.rec with
    | infty => exact (N z a).elim
    | coe w => exact ⟨w,rfl⟩)
  have d : Holomorphic g univ := by
    intro z _
    obtain ⟨f,a,e⟩ := finiteNormalized (h (finPt z)) M (N z)
    refine ((a.comp_of_eq (show AnalyticAt ℂ (fun x => x-z) z from
      analyticAt_id.sub analyticAt_const) (sub_self _)).congr ?_).differentiableAt
    have T : Tendsto (fun x => x-z) (𝓝 z) (𝓝 0) := by
      simpa using (show Continuous (fun x : ℂ => x-z) from continuous_id'.sub continuous_const).tendsto z
    filter_upwards [T.eventually e] with x hx
    change H (finPt (z+(x-z))) = finPt (f (x-z)) at hx
    rw [show z+(x-z) = x by ring,E] at hx
    exact OnePoint.coe_injective hx.symm
  have u : InjOn g univ := fun x _ y _ t =>
    OnePoint.coe_injective (j ((E x).trans ((congrArg finPt t).trans (E y).symm)))
  have v : g '' univ = univ := by
    apply eq_univ_of_forall
    intro w
    obtain ⟨p,hp⟩ := s (M⁻¹ • finPt w)
    have k : H p = finPt w := by simp [H,hp]
    cases p using OnePoint.rec with
    | infty => exact (OnePoint.coe_ne_infty w (k.symm.trans b)).elim
    | coe z => exact ⟨z,trivial,OnePoint.coe_injective ((E z).symm.trans k)⟩
  have A := (theorem_5_6_3 isOpen_univ d u).2.2
  rw [v] at A
  obtain ⟨a,c,n,l⟩ := exercise_5_2_19 A
  refine ⟨M⁻¹*(Translation c * Dilation a n),fun p => ?_⟩
  have R : M • F p = (Translation c * Dilation a n) • p := by
    rw [mul_smul]
    cases p using OnePoint.rec with
    | infty => simpa using b
    | coe z => rw [dilateFin,translateFin,← l]; exact E z
  rw [mul_smul,← R,inv_smul_smul]
abbrev InjectiveSphereClassification := @exercise_5_2_28

end Lebl.GuideToCultivatingComplexAnalysis.Chapter05
