import Lebl.TastyBitsOfSeveralComplexVariables.Chapter02.Hulls

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter02
open Chapter01 Metric Set Filter InnerProductSpace
open scoped Topology

section Tube
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

private lemma usc_shift {X : Type*} [TopologicalSpace X] {K : Set X}
    {f : X → EReal} {g : X → ℝ} (c : UpperSemicontinuousOn f K) (d : ContinuousOn g K) :
    UpperSemicontinuousOn (fun z => f z + ↑(g z)) K :=
  c.add' (continuous_coe_real_ereal.comp_continuousOn d).upperSemicontinuousOn
    fun z _ => EReal.continuousAt_add (.inr (EReal.coe_ne_bot _)) (.inr (EReal.coe_ne_top _))

-- Penalize displacement from the graph. The part of the boundary in a
-- high superlevel set is compact and misses the zero section.
private lemma penalize {K : Set (ℂ × E)} (k : IsCompact K)
    {f : ℂ × E → EReal} (c : UpperSemicontinuousOn f K) (nt : ∀ q ∈ K, f q ≠ ⊤)
    {b : ℝ} {x : ℂ} (hx : (x,0) ∈ K) (high : (b : EReal) < f (x,0))
    (edge : ∀ q ∈ K, q.2 = 0 → (b : EReal) ≤ f q → q ∈ interior K) :
    ∃ M : ℝ, 0 < M ∧ ∃ q ∈ interior K, (b : EReal) < f q + ↑(-M * ‖q.2‖^2) ∧
      IsMaxOn (fun p => f p + ↑(-M * ‖p.2‖^2)) K q := by
  obtain ⟨w,hw,m⟩ := c.exists_isMaxOn ⟨_,hx⟩ k
  have eq := EReal.coe_toReal (nt w hw) (high.trans_le (m hx)).ne_bot
  let A := (K ∩ f ⁻¹' Ici (b : EReal)) \ interior K
  have compact : IsCompact A := by
    obtain ⟨v,hv,e⟩ := upperSemicontinuousOn_iff_preimage_Ici.mp c b
    rw [show A = (K ∩ v) \ interior K by unfold A; rw [e]]
    exact (k.inter_right hv).diff isOpen_interior
  have barrier : ∃ M > 0, ∀ p ∈ A, (f w).toReal - M * ‖p.2‖^2 ≤ b := by
    by_cases h : A.Nonempty
    · obtain ⟨p,hp,t⟩ := compact.exists_isMinOn h
        (show ContinuousOn (fun v : ℂ × E => ‖v.2‖^2) A by fun_prop)
      have nz : p.2 ≠ 0 := fun a => hp.2 (edge p hp.1.1 a hp.1.2)
      have l : b < (f w).toReal := EReal.coe_lt_coe_iff.mp (by rw [eq]; exact high.trans_le (m hx))
      let M := ((f w).toReal - b) / ‖p.2‖^2
      have pos : 0 < M := div_pos (sub_pos.mpr l) (by positivity)
      refine ⟨M,pos,fun q hq => ?_⟩
      have ep : M * ‖p.2‖^2 = (f w).toReal - b := div_mul_cancel₀ _ (by positivity)
      linarith [mul_le_mul_of_nonneg_left (show ‖p.2‖^2 ≤ ‖q.2‖^2 from t hq) pos.le]
    · exact ⟨1,one_pos,fun p hp => (h ⟨p,hp⟩).elim⟩
  obtain ⟨M,pos,l⟩ := barrier
  obtain ⟨q,hq,t⟩ := (usc_shift c (show ContinuousOn (fun v => -M * ‖v.2‖^2) K by
    fun_prop)).exists_isMaxOn ⟨_,hx⟩ k
  have big : (b : EReal) < f q + ↑(-M * ‖q.2‖^2) :=
    high.trans_le (by simpa using t hx)
  refine ⟨M,pos,q,?_,big,t⟩
  by_contra miss
  have low : (b : EReal) ≤ f q := big.le.trans (add_le_of_nonpos_right
    (by exact_mod_cast (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr pos.le) (sq_nonneg ‖q.2‖))))
  have s := l q ⟨⟨hq,low⟩,miss⟩
  apply big.not_ge
  apply (add_le_add (m hq) le_rfl).trans
  rw [← eq,← EReal.coe_add,EReal.coe_le_coe_iff,neg_mul,← sub_eq_add_neg]
  exact s

private lemma tangent_comparison {U : Set E} {u : E → EReal} (o : IsOpen U)
    (h : p084_l03 U u) {a x : ℂ} {r ε M : ℝ} {v : E}
    (hx : x ∈ ball a r) (he : 0 < ε) (hm : 0 < M) {φ : ℂ → E}
    (d : DifferentiableOn ℂ φ (ball a r)) {g : ℂ → ℝ} (hg : HarmonicOnNhd g (ball a r))
    (inside : φ x + v ∈ U) (fin : u (φ x + v) ≠ ⊥)
    (mx : ∀ᶠ q : ℂ × E in 𝓝 (x,v),
      u (φ q.1 + q.2) + ↑(ε * ‖q.1-a‖^2 - g q.1 - M * ‖q.2‖^2) ≤
        u (φ x + v) + ↑(ε * ‖x-a‖^2 - g x - M * ‖v‖^2)) : False := by
  let b := deriv φ x
  let R (z : ℂ) := φ x + (z-x) • b - φ z
  let L := line (φ x + v - x • b) b
  have el (z : ℂ) : L z = φ z + (v + R z) := by
    unfold L line R; rw [sub_smul]; abel
  have rx : R x = 0 := by simp [R]
  have lx : L x = φ x + v := by rw [el,rx,add_zero]
  have dr : DifferentiableOn ℂ R (ball a r) := by
    unfold R; exact DifferentiableOn.sub (by fun_prop) d
  let P (z : ℂ) := ε * (‖x-a‖^2 + 2 * (innerSL ℂ (x-a) (z-x)).re) -
    g z - M * (‖v‖^2 + 2 * (innerSL ℂ v (R z)).re)
  have ph : HarmonicOnNhd P (ball a r) := by
    have f := (Chapter00.p010_l16 isOpen_ball
      (show DifferentiableOn ℂ (fun z => innerSL ℂ (x-a) (z-x)) (ball a r) by fun_prop)).1
    have j := (Chapter00.p010_l16 isOpen_ball
      (show DifferentiableOn ℂ (fun z => innerSL ℂ v (R z)) (ball a r) from
        (innerSL ℂ v).differentiable.comp_differentiableOn dr)).1
    exact ((((harmonicOnNhd_const _).add (f.const_smul (c := 2))).const_smul
      (c := ε)).sub hg).sub (((harmonicOnNhd_const _).add (j.const_smul (c := 2))).const_smul
        (c := M))
  have q (z : ℂ) : ε * ‖z-a‖^2 - g z - M * ‖v + R z‖^2 =
      P z + ε * ‖z-x‖^2 - M * ‖R z‖^2 := by
    rw [show z-a = (x-a) + (z-x) by abel,norm_add_sq (𝕜 := ℂ),norm_add_sq (𝕜 := ℂ)]
    unfold P
    simp only [innerSL_apply_apply,RCLike.re_eq_complex_re] <;> ring
  have der := (d.differentiableAt (isOpen_ball.mem_nhds hx)).hasDerivAt
  let δ := Real.sqrt (ε / (2*M))
  have pδ : 0 < δ := by unfold δ; positivity
  have small : ∀ᶠ z in 𝓝 x, M * ‖R z‖^2 ≤ ε/2 * ‖z-x‖^2 := by
    filter_upwards [der.isLittleO.def pδ] with z hz
    have l : ‖R z‖ ≤ δ * ‖z-x‖ := by
      rw [show R z = -(φ z - φ x - (z-x) • b) by unfold R; abel,norm_neg]
      exact hz
    have t := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) l 2) hm.le
    rw [mul_pow,← mul_assoc,show M * δ^2 = ε/2 by
      unfold δ; rw [Real.sq_sqrt (by positivity)]; field_simp] at t
    exact t
  let A := (u (φ x + v)).toReal + P x
  have eq : u (φ x + v) + ↑(ε * ‖x-a‖^2 - g x - M * ‖v‖^2) = (A : EReal) := by
    simp [A,P,rx,EReal.coe_toReal (h.1 _ inside) fin]
  have push : Tendsto (fun z => (z,v + R z)) (𝓝 x) (𝓝 (x,v)) := by
    have j : ContinuousAt (fun z => (z,v + R z)) x :=
      continuousAt_id.prodMk (continuousAt_const.add
        (dr.continuousOn.continuousAt (isOpen_ball.mem_nhds hx)))
    simpa only [rx,add_zero] using j.tendsto
  have lu : L ⁻¹' U ∈ 𝓝 x := (line_diff _ _).continuous.continuousAt.preimage_mem_nhds
    (o.mem_nhds (show L x ∈ U by rw [lx]; exact inside))
  obtain ⟨s,hs,t⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (inter_mem (isOpen_ball.mem_nhds hx) (inter_mem lu ((push.eventually mx).and small)))
  have sub : closedBall x s ⊆ ball a r := t.trans inter_subset_left
  let H (z : ℂ) := (A - ε/2*s^2) - P z
  have test : HarmonicOnNhd H (ball a r) := (harmonicOnNhd_const _).sub ph
  have edge (z) (hz : z ∈ sphere x s) : u (L z) ≤ H z := by
    obtain ⟨_,_,l,small'⟩ := t (sphere_subset_closedBall hz)
    change u (φ z + (v + R z)) + ↑(ε * ‖z-a‖^2 - g z - M * ‖v + R z‖^2) ≤ _ at l
    rw [eq,← el,q,← EReal.le_sub_iff_add_le (.inl (EReal.coe_ne_bot _))
      (.inl (EReal.coe_ne_top _)),← EReal.coe_sub] at l
    apply l.trans
    apply EReal.coe_le_coe
    unfold H
    rw [← mem_sphere.mp hz,dist_eq_norm]
    linarith
  have bad : u (L x) ≤ H x := (h.2.2 (φ x + v - x • b) b).2.2 x s hs
    (fun _ hz => (t hz).2.1) H (test.continuousOn.mono sub)
    (test.mono (ball_subset_closedBall.trans sub)) edge x (mem_ball_self hs)
  rw [lx,← EReal.coe_toReal (h.1 _ inside) fin,EReal.coe_le_coe_iff] at bad
  unfold H A at bad
  linarith [mul_pos (half_pos he) (sq_pos_of_pos hs)]

private lemma disc_compare [FiniteDimensional ℂ E] {U : Set E} {u : E → EReal}
    (o : IsOpen U) (h : p084_l03 U u) {a : ℂ} {r : ℝ} (hr : 0 < r)
    {φ : ℂ → E} (d : DifferentiableOn ℂ φ (ball a r)) (c : ContinuousOn φ (closedBall a r))
    (s : MapsTo φ (closedBall a r) U) {g : ℂ → ℝ}
    (cg : ContinuousOn g (closedBall a r)) (hg : HarmonicOnNhd g (ball a r))
    (edge : ∀ z ∈ sphere a r, u (φ z) ≤ g z) : ∀ x ∈ ball a r, u (φ x) ≤ g x := by
  intro x hx
  by_contra! bad
  obtain ⟨t,lt,gt⟩ := EReal.exists_between_coe_real bad
  have l := EReal.coe_lt_coe_iff.mp lt
  let b := (t - g x)/2
  have hb : 0 < b := half_pos (sub_pos.mpr l)
  let ε := b / (2*r^2)
  have he : 0 < ε := by unfold ε; positivity
  have small : ε*r^2 < b := by
    rw [show ε*r^2 = b/2 by unfold ε; field_simp]
    exact half_lt_self hb
  obtain ⟨δ,pos,tube⟩ := ((isCompact_closedBall _ _).image_of_continuousOn c
    ).exists_cthickening_subset_open o (image_subset_iff.mpr s)
  let K := closedBall a r ×ˢ closedBall (0:E) δ
  let T (q : ℂ × E) := φ q.1 + q.2
  have m : MapsTo T K U := by
    intro q hq
    apply tube
    apply closedBall_subset_cthickening (mem_image_of_mem _ hq.1) δ
    simpa only [T,mem_closedBall,dist_eq_norm,add_sub_cancel_left,sub_zero] using hq.2
  have ct : ContinuousOn T K :=
    (c.comp continuous_fst.continuousOn (fun _ hq => hq.1)).add continuous_snd.continuousOn
  let F (q : ℂ × E) := u (T q) + ↑(ε * ‖q.1-a‖^2 - g q.1)
  have cf : UpperSemicontinuousOn F K := usc_shift (h.2.1.comp ct m)
    (ContinuousOn.sub (by fun_prop) (cg.comp continuous_fst.continuousOn (fun _ hq => hq.1)))
  have nt (q) (hq : q ∈ K) : F q ≠ ⊤ := EReal.add_ne_top (h.1 _ (m hq)) (EReal.coe_ne_top _)
  have high : (b : EReal) < F (x,0) := by
    simp only [F,T,add_zero]
    apply lt_of_le_of_lt _ (EReal.add_lt_add_right_coe gt _)
    rw [← EReal.coe_add,EReal.coe_le_coe_iff]
    unfold b; linarith [mul_nonneg he.le (sq_nonneg ‖x-a‖)]
  have boundary (q) (hq : q ∈ K) (z : q.2 = 0) (large : (b : EReal) ≤ F q) :
      q ∈ interior K := by
    have i : q.1 ∈ ball a r := by
      by_contra miss
      have y := (mem_closedBall.mp hq.1).eq_or_lt.resolve_right (fun p => miss p)
      have p := edge q.1 (mem_sphere.mpr y)
      simp only [F,T,z,add_zero] at large
      have ge := large.trans (add_le_add p le_rfl)
      rw [← EReal.coe_add,EReal.coe_le_coe_iff,← dist_eq_norm,y] at ge
      linarith
    exact interior_maximal (Set.prod_mono ball_subset_closedBall ball_subset_closedBall)
      (isOpen_ball.prod isOpen_ball) ⟨i,by rw [z]; exact mem_ball_self pos⟩
  obtain ⟨M,hm,⟨y,v⟩,hv,big,max⟩ := penalize
    (show IsCompact K from (isCompact_closedBall _ _).prod (isCompact_closedBall _ _))
    cf nt ⟨ball_subset_closedBall hx,mem_closedBall_self pos.le⟩ high boundary
  have hy : y ∈ ball a r := by
    have q := (interior_subset hv).1
    by_contra miss
    have mem : (y,v) ∈ ball a r ×ˢ interior (closedBall (0:E) δ) := by
      simpa only [K,interior_prod_eq,interior_closedBall _ hr.ne'] using hv
    exact miss mem.1
  have fin : u (φ y + v) ≠ ⊥ := by
    intro e
    simp [F,T,e] at big
  refine tangent_comparison o h hy he hm d hg (m (interior_subset hv)) fin ?_
  filter_upwards [mem_interior_iff_mem_nhds.mp hv] with q hq
  simpa only [F,T,add_assoc,← EReal.coe_add,neg_mul,sub_eq_add_neg,add_assoc] using! max hq

end Tube

variable {n m : ℕ} {U : Set (Space n)} {V : Set (Space m)} {u : Space n → EReal}

lemma compare_curve (o : IsOpen U) (h : p084_l03 U u)
    {a : ℂ} {r : ℝ} (hr : 0 < r) {φ : ℂ → Space n} (d : DifferentiableOn ℂ φ (ball a r))
    (c : ContinuousOn φ (closedBall a r)) (s : MapsTo φ (closedBall a r) U) {g : ℂ → ℝ}
    (cg : ContinuousOn g (closedBall a r)) (hg : HarmonicOnNhd g (ball a r))
    (e : ∀ z ∈ sphere a r, u (φ z) ≤ g z) : ∀ z ∈ ball a r, u (φ z) ≤ g z := by
  let Q := euclid n
  have k := h.linear Q.symm.toContinuousLinearMap
    (show MapsTo Q.symm (Q.symm ⁻¹' U) U from fun _ hz => hz)
  have sub : MapsTo (Q ∘ φ) (closedBall a r) (Q.symm ⁻¹' U) := by
    intro z hz; simpa using s hz
  simpa using disc_compare (o.preimage Q.symm.continuous) k hr
    (Q.differentiable.comp_differentiableOn d) (Q.continuous.comp_continuousOn c)
    sub cg hg (by simpa using e)

theorem corollary_2_4_11 (o : IsOpen U) (h : p084_l03 U u) {F : Space m → Space n}
    (d : DifferentiableOn ℂ F V) (s : MapsTo F V U) : p084_l03 V (u ∘ F) := by
  have c := h.2.1.comp d.continuousOn s
  refine ⟨fun _ hz => h.1 _ (s hz),c,fun a b => ⟨fun _ hz => h.1 _ (s hz),
    c.comp (line_diff a b).continuous.continuousOn (fun _ hz => hz),?_⟩⟩
  intro z r hr sub g cg hg e
  have fit : MapsTo (line a b) (closedBall z r) V := fun _ ht => sub ht
  exact compare_curve o h hr (d.comp (line_diff a b).differentiableOn
    (fit.mono_left ball_subset_closedBall)) (d.continuousOn.comp
      (line_diff a b).continuous.continuousOn fit) (s.comp fit) cg hg e
abbrev HolomorphicPshPullback := @corollary_2_4_11

theorem p090_l06 (o : IsOpen U) (h : p084_l03 U u) {φ : ℂ → Space n}
    (d : p034_l04 φ) (s : MapsTo φ (closure Chapter00.UnitDisc) U)
    (z : ℂ) (hz : z ∈ closure Chapter00.UnitDisc) :
    u (φ z) ≤ sSup (u '' (φ '' frontier Chapter00.UnitDisc)) := by
  have circle (w) (hw : w ∈ frontier Chapter00.UnitDisc) :
      u (φ w) ≤ sSup (u '' (φ '' frontier Chapter00.UnitDisc)) :=
    le_sSup (mem_image_of_mem _ (mem_image_of_mem _ hw))
  by_cases inside : z ∈ Chapter00.UnitDisc
  swap
  · exact circle z ⟨hz,fun t => inside (interior_subset t)⟩
  by_contra! large
  obtain ⟨b,lo,hi⟩ := EReal.exists_between_coe_real large
  have eq : closure Chapter00.UnitDisc = closedBall 0 1 := closure_ball _ one_ne_zero
  have c := d.2
  rw [eq] at s c
  exact hi.not_ge (compare_curve o h one_pos d.1.1 c s continuousOn_const
    (harmonicOnNhd_const b) (fun w hw => (circle w (by
      rw [Chapter00.p009_l21.2]; simpa [mem_sphere] using hw)).trans lo.le) z inside)
abbrev MaximumOnAnalyticDisc := @p090_l06

def discProperty (U : Set (Space n)) :=
  ∀ {ι : Type} (φ : ι → ℂ → Space n), (∀ i, p034_l04 (φ i)) →
    (∀ i, MapsTo (φ i) (closure Chapter00.UnitDisc) U) →
    p090_l48 (⋃ i, φ i '' frontier Chapter00.UnitDisc) U →
    p090_l48 (⋃ i, φ i '' closure Chapter00.UnitDisc) U

theorem theorem_2_5_2 (h : p090_l22 U {f | p084_l03 U f}) : discProperty U := by
  intro ι φ d s r
  apply (h.2 _ r).mono
  apply iUnion_subset
  rintro i _ ⟨z,hz,rfl⟩
  refine ⟨s i hz,fun f hf => (p090_l06 h.1 hf (d i) (s i) _ hz).trans ?_⟩
  exact sSup_le_sSup (image_mono (subset_iUnion (fun j => φ j '' frontier Chapter00.UnitDisc) i))
abbrev CompactRimsControlDiscs := @theorem_2_5_2

abbrev theorem_2_5_6_iii_iv := @theorem_2_5_2
abbrev HullToDiscProperty := @theorem_2_5_6_iii_iv

theorem p091_l16 {ι : Type} {φ : ι → ℂ → Space n} (d : ∀ i, p034_l04 (φ i))
    (s : ∀ i, MapsTo (φ i) (closure Chapter00.UnitDisc) U)
    (r : p090_l48 (⋃ i, φ i '' frontier Chapter00.UnitDisc) U)
    {p : Space n} (hp : p ∈ closure (⋃ i, φ i '' closure Chapter00.UnitDisc))
    (out : p ∉ U) : ¬ p090_l22 U {f | p084_l03 U f} :=
  fun h => out ((theorem_2_5_2 h φ d s r).2 hp)
abbrev DiscEscapeObstruction := @p091_l16

private lemma transport_exhaustion (a : Chapter00.p006_l08 V) (h : p092_l09 U)
    {F : Space m → Space n} {G : Space n → Space m}
    (df : DifferentiableOn ℂ F V) (dg : DifferentiableOn ℂ G U)
    (f : MapsTo F V U) (g : MapsTo G U V) (l : LeftInvOn G F V) : p092_l09 V := by
  obtain ⟨b,u,c,k,t⟩ := h
  exact ⟨a,u ∘ F,c.comp df.continuousOn f,corollary_2_4_11 b.1 k df f,fun r =>
    ((t r).image dg.continuousOn g).mono fun z hz => ⟨F z,⟨f hz.1,hz.2⟩,l hz.1⟩⟩

theorem exercise_2_5_12 {W : Set (Space n)} (d : p032_l27 U W) :
    p092_l09 U ↔ p092_l09 W := by
  obtain ⟨a,b,F,G,u,v,f,g,l,r⟩ := d
  have df := (map_iff a.1).mp u
  have dg := (map_iff b.1).mp v
  exact ⟨fun h => transport_exhaustion b h dg df g f r,
    fun h => transport_exhaustion a h df dg f g l⟩
abbrev BiholomorphicHartogs := @exercise_2_5_12

end Lebl.TastyBitsOfSeveralComplexVariables.Chapter02
