import Lebl.TastyBitsOfSeveralComplexVariables.Chapter02.HolomorphicHull
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Topology.Compactness.SigmaCompact
import Mathlib.Data.Nat.Pairing

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter02
open Chapter01 Set Filter Complex
open scoped Topology
variable {n : ℕ} {U K : Set (Space n)}

private def Supported (U : Set (Space n)) (u : Space n → ℝ) :=
  ContinuousOn u U ∧ ∀ p ∈ U, ∃ F : Space n → ℂ, DifferentiableOn ℂ F U ∧
    (F p).re = u p ∧ ∀ z ∈ U, (F z).re ≤ u z

private lemma supported_one : Supported U (fun _ => 1) :=
  ⟨continuousOn_const,fun _ _ => ⟨fun _ => 1,differentiableOn_const _,one_re,fun _ _ => one_re.le⟩⟩

private lemma Supported.max {u v : Space n → ℝ} (a : Supported U u) (b : Supported U v) :
    Supported U (fun x => max (u x) (v x)) := by
  refine ⟨a.1.sup b.1,fun p hp => ?_⟩
  rcases le_total (u p) (v p) with h|h
  · obtain ⟨F,d,e,k⟩ := b.2 p hp
    exact ⟨F,d,e.trans (max_eq_right h).symm,fun z hz => (k z hz).trans (le_max_right _ _)⟩
  · obtain ⟨F,d,e,k⟩ := a.2 p hp
    exact ⟨F,d,e.trans (max_eq_left h).symm,fun z hz => (k z hz).trans (le_max_left _ _)⟩

private lemma shell_support (o : IsOpen U) {A : Set (Space n)} (c : IsCompact A)
    (s : A ⊆ U \ definition_2_6_1 U K) (M : ℝ) :
    ∃ u, Supported U u ∧ (∀ z ∈ K, u z ≤ 1) ∧ ∀ z ∈ A, M < u z := by
  refine IsCompact.induction_on c ⟨_,supported_one,fun _ _ => le_rfl,by simp⟩ ?_ ?_ ?_
  · rintro B C h ⟨u,b,l,r⟩
    exact ⟨u,b,l,fun _ hz => r _ (h hz)⟩
  · rintro B C ⟨u,b,l,r⟩ ⟨v,b',l',r'⟩
    refine ⟨_,b.max b',fun z hz => max_le (l z hz) (l' z hz),?_⟩
    rintro z (h|h)
    · exact (r _ h).trans_le (le_max_left _ _)
    · exact (r' _ h).trans_le (le_max_right _ _)
  · intro p hp
    obtain ⟨F,d,l,b⟩ := exercise_2_6_14 (s hp).1 (s hp).2 one_pos (M+1)
    obtain ⟨c,hc,e⟩ := Complex.exists_norm_eq_mul_self (F p)
    let g (z) := c * F z
    have dg : DifferentiableOn ℂ g U := (differentiableOn_const _).mul d
    have k : Supported U (fun z => (g z).re) :=
      ⟨Complex.continuous_re.comp_continuousOn dg.continuousOn,fun _ _ => ⟨g,dg,rfl,fun _ _ => le_rfl⟩⟩
    have a : M < (g p).re := by
      unfold g; rw [← e,ofReal_re]; linarith
    refine ⟨{z | M < (g z).re},mem_nhdsWithin_of_mem_nhds
      ((k.1.continuousAt (o.mem_nhds (s hp).1)).eventually (lt_mem_nhds a)),_,k,?_,fun _ h => h⟩
    intro z hz
    apply (Complex.re_le_norm _).trans
    simpa only [g,norm_mul,hc,one_mul] using (show ‖c * F z‖ ≤ 1 by
      rw [norm_mul,hc,one_mul]; exact l z hz)

-- Each new compact contains the preceding hull in its interior. The
-- integer bound on the index makes the subsequence cofinal.
private lemma nested_hulls (h : p098_l96 U) :
    ∃ L : ℕ → Set (Space n), Monotone L ∧ (∀ i, p090_l48 (L i) U) ∧
      (∀ i, IsCompact (L i)) ∧ (∀ i, definition_2_6_1 U (L i) ⊆ interior (L (i+1))) ∧
      ∀ x ∈ U, ∃ i, L i ∈ 𝓝 x := by
  haveI : LocallyCompactSpace U := h.1.1.locallyCompactSpace
  let C := CompactExhaustion.choice U
  let K (j : ℕ) := (Subtype.val : U → Space n) '' C j
  have c (j) : IsCompact (K j) := (C.isCompact j).image continuous_subtype_val
  have s (j) : p090_l48 (K j) U := by
    rw [p090_l48,(c j).isClosed.closure_eq]
    exact ⟨c j,by rintro _ ⟨x,_,rfl⟩; exact x.property⟩
  have m : Monotone K := fun _ _ e => image_mono (C.subset e)
  have cover : U ⊆ ⋃ j, interior (K j) := by
    intro x hx
    obtain ⟨j,hj⟩ := C.exists_mem_nhds ⟨x,hx⟩
    exact mem_iUnion.mpr ⟨j,interior_maximal (image_mono interior_subset)
      (h.1.1.isOpenMap_subtype_val _ isOpen_interior)
      ⟨⟨x,hx⟩,mem_interior_iff_mem_nhds.mpr hj,rfl⟩⟩
  have step (i : ℕ) : ∃ j > i, definition_2_6_1 U (K i) ⊆ interior (K j) := by
    have q := h.2 _ (s i)
    obtain ⟨j,b⟩ := q.1.elim_directed_cover (fun j => interior (K j))
      (fun _ => isOpen_interior) (q.2.trans cover)
      (fun a b => ⟨max a b,interior_mono (m (le_max_left _ _)),interior_mono (m (le_max_right _ _))⟩)
    exact ⟨max (i+1) j,Nat.lt_of_succ_le (le_max_left _ _),
      subset_closure.trans (b.trans (interior_mono (m (le_max_right _ _))))⟩
  choose nextIndex inc incK using step
  let J : ℕ → ℕ := Nat.rec 0 (fun _ k => nextIndex k)
  have strict : StrictMono J := strictMono_nat_of_lt_succ fun i => inc (J i)
  refine ⟨K ∘ J,m.comp strict.monotone,fun i => s _,fun i => c _,fun i => incK _,fun x hx => ?_⟩
  obtain ⟨j,hj⟩ := mem_iUnion.mp (cover hx)
  exact ⟨j,mem_of_superset (mem_interior_iff_mem_nhds.mp hj) (m (strict.id_le j))⟩

theorem exercise_2_6_1 (h : p098_l96 U) : p092_l09 U := by
  classical
  obtain ⟨L,m,s,c,hull,cover⟩ := nested_hulls h
  have shell (i : ℕ) := shell_support (K := L i) h.1.1
    ((c (i+2)).diff (isOpen_interior (s := L (i+1))))
    (fun _ hx => ⟨(s _).subset hx.1,fun he => hx.2 (hull i he)⟩) i
  choose u hu low high using shell
  let v : ℕ → Space n → ℝ := Nat.rec (fun _ => 1) (fun i w z => max (w z) (u i z))
  have hv (i) : Supported U (v i) := by
    induction i with
    | zero => exact supported_one
    | succ i ih => exact ih.max (hu i)
  have mono (z) : Monotone (fun i => v i z) :=
    monotone_nat_of_le_succ (fun _ => le_max_left _ _)
  let f (z) := limUnder atTop (fun i => v i z)
  have stable (i) (z) (hz : z ∈ L i) : ∀ j ≥ i, v j z = v i z := by
    intro j e
    induction j, e using Nat.le_induction with
    | base => rfl
    | succ j e ih =>
      have b : 1 ≤ v j z := mono z (Nat.zero_le j)
      exact (max_eq_left ((low j z (m e hz)).trans b)).trans ih
  have eq (i) (z) (hz : z ∈ L i) : f z = v i z :=
    (tendsto_const_nhds.congr' ((eventually_ge_atTop i).mono fun j hj =>
      (stable i z hz j hj).symm)).limUnder_eq
  have le (i) (z) (hz : z ∈ U) : v i z ≤ f z := by
    obtain ⟨j,hj⟩ := cover z hz
    rw [eq (max i j) z (m (le_max_right _ _) (mem_of_mem_nhds hj))]
    exact mono z (le_max_left _ _)
  have cf : ContinuousOn f U := by
    intro z hz
    obtain ⟨j,hj⟩ := cover z hz
    exact (((hv j).1.continuousAt (h.1.1.mem_nhds hz)).congr
      ((show ∀ᶠ x in 𝓝 z, x ∈ L j from hj).mono fun x hx => (eq j x hx).symm)).continuousWithinAt
  refine ⟨h.1,f,cf,support_psh h.1.1 cf ?_,?_⟩
  · intro z hz
    obtain ⟨j,hj⟩ := cover z hz
    obtain ⟨g,d,e,b⟩ := (hv j).2 z hz
    exact ⟨g,d,e.trans (eq j z (mem_of_mem_nhds hj)).symm,
      fun x hx => (b x hx).trans (le j x hx)⟩
  · intro r
    obtain ⟨N,hN⟩ := exists_nat_gt r
    apply (s (N+1)).mono
    intro z hz
    by_contra bad
    obtain ⟨j,hj⟩ := cover z hz.1
    have e : ∃ i, z ∈ L i := ⟨j,mem_of_mem_nhds hj⟩
    let k := Nat.find e
    have zk : z ∈ L k := Nat.find_spec e
    have B : N+1 < k := lt_of_not_ge fun t => bad (m t zk)
    have ne : z ∉ interior (L (k-2+1)) :=
      fun h => Nat.find_min e (by change k-2+1 < k; omega) (interior_subset h)
    have g := high (k-2) z ⟨by rwa [show k-2+2 = k by omega],ne⟩
    have l : (N : ℝ) ≤ ↑(k-2) := by exact_mod_cast (show N ≤ k-2 by omega)
    exact hz.2.not_ge ((hN.le.trans l).trans (g.le.trans
      ((le_max_right (v (k-2) z) _).trans (le (k-2+1) z hz.1))))
abbrev OkaExhaustion := @exercise_2_6_1

-- The requested sets are indexed independently of the subsequence
-- of hulls, so that passing to a subsequence cannot omit a request.
private lemma prescribed_shells (h : p098_l96 U) (A : ℕ → Set (Space n))
    (a : ∀ i, A i ⊆ U) (escape : ∀ i, ¬ closure (A i) ⊆ U) :
    ∃ (K : ℕ → Set (Space n)) (x : ℕ → Space n),
      Monotone K ∧ (∀ i, IsCompact (K i) ∧ K i ⊆ U ∧ definition_2_6_1 U (K i) = K i) ∧
      (∀ z ∈ U, ∃ i, K i ∈ 𝓝 z) ∧
      ∀ i, x i ∈ A i ∧ x i ∈ K (i+1) ∧ x i ∉ K i := by
  classical
  obtain ⟨L,m,s,c,hull,cover⟩ := nested_hulls h
  let B (i) := closure (definition_2_6_1 U (L i))
  have k (i) := h.2 _ (s i)
  have inc (i) : L i ⊆ B i := fun z hz => subset_closure
    ⟨(s i).subset hz,fun _ _ _ d => d z hz⟩
  have mono : Monotone B := by
    intro i j ij
    apply closure_mono
    exact fun z hz => ⟨hz.1,fun f df M d => hz.2 f df M (fun y hy => d y (m ij hy))⟩
  have fixed (i) : definition_2_6_1 U (B i) = B i := by
    refine Subset.antisymm (fun z hz => subset_closure
      ⟨hz.1,fun f df M d => hz.2 f df M (fun y hy => by
        have t : ContinuousWithinAt (fun z => ‖f z‖) (definition_2_6_1 U (L i)) y :=
          (df.continuousOn.norm.continuousAt (h.1.1.mem_nhds ((k i).2 hy))).continuousWithinAt
        haveI := mem_closure_iff_nhdsWithin_neBot.mp hy
        exact le_of_tendsto t.tendsto (eventually_mem_nhdsWithin.mono fun w hw => hw.2 f df M d))⟩) ?_
    intro z hz
    exact ⟨(k i).2 hz,fun _ _ _ d => d z hz⟩
  have hit (i j : ℕ) : ∃ z ∈ A i, z ∉ B j := not_subset.mp fun sub =>
    escape i ((closure_minimal sub isClosed_closure).trans (k j).2)
  choose y hy avoid using hit
  choose N hN using fun i j => cover _ (a i (hy i j))
  let J : ℕ → ℕ := Nat.rec 0 (fun i j => max (j+1) (N i j))
  have j : StrictMono J := strictMono_nat_of_lt_succ fun i =>
    Nat.lt_of_succ_le (le_max_left _ _)
  refine ⟨B ∘ J,fun i => y i (J i),mono.comp j.monotone,fun i => ⟨(k _).1,(k _).2,fixed _⟩,?_,
    fun i => ⟨hy _ _,?_,avoid _ _⟩⟩
  · intro z hz
    obtain ⟨i,hi⟩ := cover z hz
    exact ⟨i,mem_of_superset hi ((inc i).trans (mono (j.id_le i)))⟩
  · exact mono (show N i (J i) ≤ J (i+1) from le_max_right _ _)
      (inc _ (mem_of_mem_nhds (hN _ _)))

theorem p101_l12 (h : p098_l96 U) {A : Set (Space n)} (a : A ⊆ U)
    {p : Space n} (hp : p ∈ closure A) (out : p ∉ U) :
    ∃ (K : ℕ → Set (Space n)) (x : ℕ → Space n),
      Monotone K ∧ (∀ i, IsCompact (K i) ∧ K i ⊆ U ∧ definition_2_6_1 U (K i) = K i) ∧
      (∀ z ∈ U, ∃ i, K i ∈ 𝓝 z) ∧
      (∀ i, x i ∈ A ∧ x i ∈ K (i+1) ∧ x i ∉ K i) ∧ Tendsto x atTop (𝓝 p) := by
  let S (i : ℕ) := A ∩ Metric.ball p (1 / (i + 1 : ℝ))
  have e (i) : ¬ closure (S i) ⊆ U := by
    intro sub
    apply out
    apply sub
    apply mem_closure_iff_nhds.mpr
    intro V hv
    obtain ⟨z,⟨t,l⟩,hz⟩ := mem_closure_iff_nhds.mp hp _
      (inter_mem hv (Metric.ball_mem_nhds p (show 0 < 1 / (i + 1 : ℝ) by positivity)))
    exact ⟨z,t,hz,l⟩
  obtain ⟨K,x,m,k,c,s⟩ := prescribed_shells h S (fun _ => inter_subset_left.trans a) e
  exact ⟨K,x,m,k,c,fun i => ⟨(s i).1.1,(s i).2⟩,tendsto_iff_dist_tendsto_zero.mpr
    (squeeze_zero (fun _ => dist_nonneg) (fun i => (Metric.mem_ball.mp (s i).1.2).le)
      tendsto_one_div_add_atTop_nhds_zero_nat)⟩
abbrev EscapingHullShells := @p101_l12

theorem p101_l36 (o : IsOpen U) {K : ℕ → Set (Space n)} {x : ℕ → Space n}
    (m : Monotone K) (cover : ∀ z ∈ U, ∃ i, K i ∈ 𝓝 z)
    (shell : ∀ i, x i ∈ U ∧ x i ∈ K (i+1) ∧ x i ∉ definition_2_6_1 U (K i)) :
    ∃ F : Space n → ℂ, DifferentiableOn ℂ F U ∧ Tendsto (fun i => ‖F (x i)‖) atTop atTop := by
  classical
  have step (i : ℕ) (S : Space n → ℂ) :=
    exercise_2_6_14 (shell i).1 (shell i).2.2 (show 0 < (1 / 2 : ℝ)^i by positivity)
      (i + 2 + ‖S (x i)‖)
  choose g dg small large using step
  let S : ℕ → Space n → ℂ := Nat.rec 0 (fun i s => s + g i s)
  let f (i : ℕ) := g i (S i)
  let F (z) := ∑' i, f i z
  have partialSum (i) (z) : ∑ j ∈ Finset.range i, f j z = S i z := by
    induction i with
    | zero => simp [S]
    | succ i ih => rw [Finset.sum_range_succ,ih]; rfl
  have normal : TendstoLocallyUniformlyOn (fun N z => ∑ i ∈ Finset.range N, f i z)
      F atTop U := by
    rw [tendstoLocallyUniformlyOn_iff_forall_isCompact o]
    intro C sub c
    have hit : C ⊆ ⋃ i, interior (K i) := by
      intro z hz
      obtain ⟨i,hi⟩ := cover z (sub hz)
      exact mem_iUnion.mpr ⟨i,mem_interior_iff_mem_nhds.mpr hi⟩
    obtain ⟨i,t⟩ := c.elim_directed_cover (fun i => interior (K i))
      (fun _ => isOpen_interior) hit (fun i j => ⟨max i j,interior_mono (m (le_max_left _ _)),
        interior_mono (m (le_max_right _ _))⟩)
    apply tendstoUniformlyOn_tsum_nat_eventually summable_geometric_two
    filter_upwards [eventually_ge_atTop i] with j hj
    exact fun z hz => small j _ z (m hj (interior_subset (t hz)))
  refine ⟨F,joint o (holo_limit o normal fun N => of_joint o ?_),?_⟩
  · exact DifferentiableOn.fun_sum fun i _ => dg i (S i)
  have lower (i : ℕ) : (i : ℝ) ≤ ‖F (x i)‖ := by
    let u (j : ℕ) := f j (x i)
    have bd (j) (hj : i+1 ≤ j) : ‖u j‖ ≤ (1/2:ℝ)^j :=
      small j (S j) _ (m hj (shell i).2.1)
    have su : Summable u := Summable.of_norm_bounded_eventually_nat summable_geometric_two
      ((eventually_ge_atTop (i+1)).mono bd)
    let tail (j : ℕ) := u (j + (i+1))
    have b (j) : ‖tail j‖ ≤ (1/2:ℝ)^j := by
      refine (bd _ (Nat.le_add_left _ _)).trans ?_
      rw [pow_add]
      exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))
    have st : Summable tail := Summable.of_norm_bounded summable_geometric_two b
    have bt : ‖∑' j, tail j‖ ≤ 2 :=
      (norm_tsum_le_tsum_norm st.norm).trans
        ((st.norm.tsum_le_tsum b summable_geometric_two).trans_eq tsum_geometric_two)
    have eq : S i (x i) + f i (x i) + ∑' j, tail j = F (x i) := by
      rw [← partialSum i (x i),← Finset.sum_range_succ]
      exact su.sum_add_tsum_nat_add (i+1)
    have a : (i:ℝ) + 2 + ‖S i (x i)‖ ≤ ‖f i (x i)‖ := large i (S i)
    have rev : f i (x i) = F (x i) - ∑' j, tail j - S i (x i) := by rw [← eq]; abel
    have t := norm_sub_le (F (x i) - ∑' j, tail j) (S i (x i))
    rw [← rev] at t
    linarith [norm_sub_le (F (x i)) (∑' j, tail j)]
  exact tendsto_atTop_mono lower tendsto_natCast_atTop_atTop
abbrev HolomorphicEscapeSeries := @p101_l36

theorem p101_l83 {A W : Set (Space n)} {p : Space n} {x : ℕ → Space n} {f : Space n → ℂ}
    (inA : ∀ i, x i ∈ A) (lim : Tendsto x atTop (𝓝 p))
    (bad : Tendsto (fun i => ‖f (x i)‖) atTop atTop) (w : W ∈ 𝓝 p) :
    ¬ ∃ F, DifferentiableOn ℂ F W ∧ EqOn F f A := by
  rintro ⟨F,d,e⟩
  have close := ((d.differentiableAt w).continuousAt.norm.tendsto.comp lim).eventually
    (gt_mem_nhds (lt_add_one ‖F p‖))
  obtain ⟨i,lo,hi⟩ := (close.and (bad.eventually (eventually_ge_atTop (‖F p‖ + 1)))).exists
  exact (show ‖F (x i)‖ < ‖F p‖ + 1 from lo).not_ge (by rwa [e (inA i)])
abbrev BlowupForbidsExtension := @p101_l83

theorem theorem_2_6_3_iii_i (h : p098_l96 U) : definition_2_1_1 U := by
  refine ⟨h.1,fun W V patch => ?_⟩
  obtain ⟨o,⟨z,hz⟩,s,d,ext⟩ := patch
  let A := connectedComponentIn (U ∩ W) z
  have a : A ⊆ U ∩ W := connectedComponentIn_subset _ _
  have za : z ∈ A := mem_connectedComponentIn (s hz)
  have oa : IsOpen A := (h.1.1.inter d.1).connectedComponentIn
  have c : IsPreconnected A := isPreconnected_connectedComponentIn
  suffices W ⊆ A from this.trans (a.trans inter_subset_left)
  apply d.2.isPreconnected.subset_of_closure_inter_subset oa ⟨z,(s hz).2,za⟩
  rintro p ⟨hp,pw⟩
  by_cases u : p ∈ U
  · have b := c.subset_closure (subset_insert p A) (insert_subset hp subset_closure)
    exact b.subset_connectedComponentIn (mem_insert_of_mem _ za)
      (insert_subset (show p ∈ U ∩ W from ⟨u,pw⟩) a) (mem_insert _ _)
  obtain ⟨K,x,m,k,cover,t,lim⟩ := p101_l12 h (a.trans inter_subset_left) hp u
  obtain ⟨f,df,blow⟩ := p101_l36 (x := x) h.1.1 m cover fun i =>
    ⟨(a (t i).1).1,(t i).2.1,by rw [(k i).2.2]; exact (t i).2.2⟩
  obtain ⟨F,dF,e⟩ := ext f df
  have eq := p025_l23 ⟨oa,⟨⟨z,za⟩,c⟩⟩ (of_joint oa (dF.mono (a.trans inter_subset_right)))
    (of_joint oa (df.mono (a.trans inter_subset_left))) za
    ((eventually_mem_set.mpr (o.mem_nhds hz)).mono fun _ hy => e hy)
  exact (p101_l83 (fun i => (t i).1) lim blow (d.1.mem_nhds pw) ⟨F,dF,eq⟩).elim
abbrev HullCompactnessForbidsContinuation := @theorem_2_6_3_iii_i

private lemma component_escape {W B : Set (Space n)} {z : Space n} (o : IsOpen U)
    (b : IsOpen B) (w : IsPreconnected W) (s : W ⊆ B) (hz : z ∈ U ∩ W)
    (outside : ¬ W ⊆ U) : ¬ closure (connectedComponentIn (U ∩ B) z) ⊆ U := by
  intro t
  let A := connectedComponentIn (U ∩ B) z
  have a : A ⊆ U ∩ B := connectedComponentIn_subset _ _
  have m : z ∈ A := mem_connectedComponentIn ⟨hz.1,s hz.2⟩
  apply outside
  suffices W ⊆ A from this.trans (a.trans inter_subset_left)
  apply w.subset_of_closure_inter_subset (o.inter b).connectedComponentIn ⟨z,hz.2,m⟩
  rintro x ⟨hx,xw⟩
  have c : IsPreconnected A := isPreconnected_connectedComponentIn
  exact (c.subset_closure (subset_insert x A) (insert_subset hx subset_closure)
    ).subset_connectedComponentIn (mem_insert_of_mem _ m)
      (insert_subset (show x ∈ U ∩ B from ⟨t hx,s xw⟩) a) (mem_insert _ _)

-- A single sequence visits every escaping component infinitely often.
-- Enumerating just boundary points would not control the germ of agreement.
theorem exercise_2_6_15 (h : p098_l96 U) :
    ∃ f : Space n → ℂ, DifferentiableOn ℂ f U ∧
      ∀ W, Chapter00.p006_l08 W → ∀ z ∈ U ∩ W, ∀ F, DifferentiableOn ℂ F W →
        F =ᶠ[𝓝 z] f → W ⊆ U := by
  classical
  by_cases full : U = univ
  · subst U
    exact ⟨fun _ => 0,differentiableOn_const _,fun _ _ _ _ _ _ _ => subset_univ _⟩
  obtain ⟨u,hu⟩ := h.1.2.nonempty
  obtain ⟨p,hp,_⟩ := exists_mem_frontier_infDist_compl_eq_dist hu full
  have esc : ¬ closure U ⊆ U := fun s => hp.2 (by rw [h.1.1.interior_eq]; exact s hp.1)
  obtain ⟨B,b⟩ := TopologicalSpace.exists_seq_basis (Space n)
  let y := TopologicalSpace.denseSeq (Space n)
  let C (i j) := connectedComponentIn (U ∩ B i) (y j)
  let S (k : ℕ) :=
    let t := Nat.unpair (Nat.unpair k).1
    if closure (C t.1 t.2) ⊆ U then U else C t.1 t.2
  have a (k) : S k ⊆ U := by
    dsimp [S]; split
    · exact Subset.rfl
    · exact (connectedComponentIn_subset _ _).trans inter_subset_left
  have e (k) : ¬ closure (S k) ⊆ U := by
    dsimp [S]; split
    · exact esc
    · assumption
  obtain ⟨K,x,m,k,cover,t⟩ := prescribed_shells h S a e
  obtain ⟨f,df,blow⟩ := p101_l36 (x := x) h.1.1 m cover fun i =>
    ⟨a i (t i).1,(t i).2.1,by rw [(k i).2.2]; exact (t i).2.2⟩
  refine ⟨f,df,fun W d z hz F dF eq => ?_⟩
  by_contra outside
  let A := connectedComponentIn (U ∩ W) z
  have s : A ⊆ U ∩ W := connectedComponentIn_subset _ _
  have o : IsOpen A := (h.1.1.inter d.1).connectedComponentIn
  have agree := p025_l23 ⟨o,isConnected_connectedComponentIn_iff.mpr hz⟩
    (of_joint o (dF.mono (s.trans inter_subset_right)))
    (of_joint o (df.mono (s.trans inter_subset_left))) (mem_connectedComponentIn hz) eq
  obtain ⟨q',ha,qw⟩ : ∃ q ∈ closure A, q ∈ W ∧ q ∉ U := by
    by_contra! bad
    apply outside
    suffices W ⊆ A from this.trans (s.trans inter_subset_left)
    apply d.2.isPreconnected.subset_of_closure_inter_subset o ⟨z,hz.2,mem_connectedComponentIn hz⟩
    rintro r ⟨hr,rw'⟩
    have c : IsPreconnected A := isPreconnected_connectedComponentIn
    exact (c.subset_closure (subset_insert r A) (insert_subset hr subset_closure)
      ).subset_connectedComponentIn (mem_insert_of_mem _ (mem_connectedComponentIn hz))
        (insert_subset (show r ∈ U ∩ W from ⟨bad r hr rw',rw'⟩) s) (mem_insert _ _)
  let M := ‖F q'‖ + 1
  have loc : W ∩ {w | ‖F w‖ < M} ∈ 𝓝 q' := inter_mem (d.1.mem_nhds qw.1)
    ((dF.differentiableAt (d.1.mem_nhds qw.1)).continuousAt.norm.eventually
      (gt_mem_nhds (lt_add_one _)))
  obtain ⟨_,⟨i,rfl⟩,qi,small⟩ := b.mem_nhds_iff.mp loc
  have ob := b.isOpen (mem_range_self i)
  let D := connectedComponentIn (B i) q'
  have od : IsOpen D := ob.connectedComponentIn
  have qd : q' ∈ D := mem_connectedComponentIn qi
  obtain ⟨j,aj,dj⟩ := (TopologicalSpace.denseRange_denseSeq (Space n)).exists_mem_open
    (o.inter od) (by rw [inter_comm]; exact mem_closure_iff.mp ha D od qd)
  have ce : ¬ closure (C i j) ⊆ U :=
    component_escape h.1.1 ob isPreconnected_connectedComponentIn (connectedComponentIn_subset _ _)
      ⟨(s aj).1,dj⟩ (fun t => qw.2 (t qd))
  have sub : C i j ⊆ A := by
    rw [show A = connectedComponentIn (U ∩ W) (y j) from connectedComponentIn_eq aj]
    exact connectedComponentIn_mono _ (inter_subset_inter_right _ (small.trans inter_subset_left))
  obtain ⟨N,hN⟩ := eventually_atTop.1 (blow.eventually (eventually_ge_atTop M))
  let l := Nat.pair (Nat.pair i j) N
  have hit : x l ∈ C i j := by simpa [S,l,ce] using (t l).1
  have low := hN l (Nat.right_le_pair _ _)
  rw [← agree (sub hit)] at low
  exact (show ‖F (x l)‖ < M from (small ((connectedComponentIn_subset _ _ hit).2)).2).not_ge low
abbrev SingleNonextendibleFunction := @exercise_2_6_15

end Lebl.TastyBitsOfSeveralComplexVariables.Chapter02
