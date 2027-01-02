import Kinsey.TopologyOfSurfaces.Chapter11.Coasts

/-! The gradient at an isolated critical point where the function is least has
index one. A small sphere is carried down into an arbitrarily small ball by
repeated short descents; no point meets its starting position on the way. -/

namespace Kinsey.TopologyOfSurfaces.Chapter11
open Chapter02 Chapter07 Chapter08 Chapter10 Octahedra Counting Metric Set
open scoped Topology Gradient
noncomputable section

variable {m : ℕ} {h : Space m → ℝ} {x : Space m}

lemma slope_least (k : IsLocalMin h x) : ∇ h x = 0 := slope_zero.mpr k.fderiv_eq_zero

/-- A least value at an isolated critical point is taken only there. -/
lemma strict_least (k : IsLocalMin h x) (alone : ∀ᶠ y in 𝓝 x, ∇ h y = 0 → y = x) :
    ∀ᶠ y in 𝓝 x, y ≠ x → h x < h y := by
  have k' : ∀ᶠ y in 𝓝 x, ∀ᶠ z in 𝓝 y, h x ≤ h z := Filter.Eventually.eventually_nhds k
  filter_upwards [k',alone] with y a b ne
  refine a.self_of_nhds.lt_of_ne fun e => ne (b (slope_least ?_))
  filter_upwards [a] with z hz
  rwa [← e]

lemma lowest {X : Type*} [TopologicalSpace X] {f : X → ℝ} (hf : Continuous f) {K : Set X}
    (hK : IsCompact K) {a : ℝ} (pos : ∀ y ∈ K, a < f y) : ∃ b, a < b ∧ ∀ y ∈ K, b ≤ f y := by
  rcases K.eq_empty_or_nonempty with rfl | ne
  · exact ⟨a+1,lt_add_one a,fun _ => False.elim⟩
  · obtain ⟨y,hy,low⟩ := hK.exists_isMinOn ne hf.continuousOn
    exact ⟨f y,pos y hy,fun z hz => low hz⟩

/-- A map of a compact set into itself along which a function falls, except
where it is already small, winds a sphere as its center does. -/
theorem falling {f : Space m → Space m} (hh : Continuous h) (hf : Continuous f)
    {W : Set (Space m)} (hW : IsCompact W) (maps : MapsTo f W W) {low γ ρ : ℝ} (lg : low < γ)
    (falls : ∀ y ∈ W, low < h y → ∀ t : ℝ, 0 < t → t ≤ 1 → h (y + t • (f y - y)) < h y)
    (rests : ∀ y ∈ W, h y ≤ low → f y = y)
    (near : ∀ y ∈ W, h y < γ → dist y x < ρ)
    {p : Rim m → Space m} (hp : Continuous p) (pW : ∀ a, p a ∈ W) (far : ∀ a, ρ ≤ dist (p a) x) :
    spin (fun a => f (p a) - p a) = spin fun a => x - p a := by
  have down {y} (hy : y ∈ W) : h (f y) ≤ h y := by
    rcases le_or_gt (h y) low with k | k
    · rw [rests y hy k]
    · have := falls y hy k 1 one_pos le_rfl
      rw [one_smul,add_sub_cancel] at this
      exact this.le
  have high (a) : γ ≤ h (p a) := by
    by_contra k
    exact (near _ (pW a) (not_le.mp k)).not_ge (far a)
  have start (a) : h (f (p a)) < h (p a) := by
    have := falls _ (pW a) (lg.trans_le (high a)) 1 one_pos le_rfl
    rwa [one_smul,add_sub_cancel] at this
  have inW (k : ℕ) (a) : f^[k] (p a) ∈ W := maps.iterate k (pW a)
  have cont (k : ℕ) : Continuous fun a => f^[k] (p a) := (hf.iterate k).comp hp
  have below (k : ℕ) (a) : h (f^[k+1] (p a)) < h (p a) := by
    induction k with
    | zero => exact start a
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact (down (inW _ a)).trans_lt ih
  have same (k : ℕ) : spin (fun a => f^[k+1] (p a) - p a) = spin fun a => f (p a) - p a := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [← ih]
      refine (spin_line ((cont _).sub hp) ((cont _).sub hp) fun a t t0 t1 e => ?_).symm
      let z := f^[k+1] (p a)
      have e' : p a = z + t • (f z - z) := by
        have : f^[k+1+1] (p a) = f z := Function.iterate_succ_apply' f (k+1) (p a)
        change (1-t) • (z - p a) + t • (f^[k+1+1] (p a) - p a) = 0 at e
        rw [this] at e
        refine (sub_eq_zero.mp (Eq.trans ?_ e)).symm
        module
      have hz := below k a
      have : h (p a) ≤ h z := by
        rcases t0.eq_or_lt with r | r
        · rw [e',← r,zero_smul,add_zero]
        · rcases le_or_gt (h z) low with l | l
          · rw [e',rests z (inW _ a) l,sub_self,smul_zero,add_zero]
          · rw [e']; exact (falls z (inW _ a) l t r t1).le
      exact hz.not_ge this
  have hK : IsCompact (W ∩ {y | γ ≤ h y}) := hW.inter_right (isClosed_le continuous_const hh)
  obtain ⟨η,η0,drop⟩ := lowest (f := fun y => h y - h (f y)) (hh.sub (hh.comp hf)) hK (a := 0)
    fun y hy => by
      have := falls y hy.1 (lg.trans_le hy.2) 1 one_pos le_rfl
      rw [one_smul,add_sub_cancel] at this
      exact sub_pos.mpr this
  obtain ⟨M,hM⟩ := (hW.image hh).bddAbove
  obtain ⟨N,hN⟩ := exists_nat_gt ((M-γ)/η)
  have count (k : ℕ) (a) : h (f^[k] (p a)) < γ ∨ h (f^[k] (p a)) ≤ M - k*η := by
    induction k with
    | zero => right; simpa using hM ⟨_,pW a,rfl⟩
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      rcases lt_or_ge (h (f^[k] (p a))) γ with l | l
      · exact .inl ((down (inW k a)).trans_lt l)
      · right
        have b := drop _ ⟨inW k a,l⟩
        have c := ih.resolve_left l.not_gt
        push_cast
        linarith
  have last (a) : h (f^[N+1] (p a)) < γ := by
    rcases count (N+1) a with k | k
    · exact k
    · rw [div_lt_iff₀ η0] at hN
      push_cast at k
      linarith
  rw [← same N]
  refine spin_line ((cont _).sub hp) (continuous_const.sub hp) fun a t t0 t1 e => ?_
  have e' : p a - x = (1-t) • (f^[N+1] (p a) - x) := by
    refine (sub_eq_zero.mp (Eq.trans ?_ e)).symm
    module
  have k := congrArg norm e'
  rw [norm_smul,Real.norm_of_nonneg (sub_nonneg.mpr t1),← dist_eq_norm,← dist_eq_norm] at k
  have b := near _ (inW _ a) (last a)
  have c := far a
  nlinarith [dist_nonneg (x := f^[N+1] (p a)) (y := x)]

/-- Around an isolated critical point with a least value, the field opposite
to the gradient winds as the field pointing to the centre. -/
theorem least_round (hh : ContDiff ℝ 1 h) (k : IsLocalMin h x) {R : ℝ} (hR : 0 < R)
    (alone : Alone (∇ h) x R) :
    ∃ r, 0 < r ∧ r ≤ R ∧ round (fun y => -∇ h y) x r = inward m := by
  have near := (strict_least k (Filter.mem_of_superset (closedBall_mem_nhds x hR) alone)).and
    (closedBall_mem_nhds x hR)
  obtain ⟨r,hr,sub⟩ := nhds_basis_closedBall.mem_iff.mp near
  have low {y} (hy : y ∈ closedBall x r) : y ≠ x → h x < h y := (sub hy).1
  have hc := hh.continuous
  obtain ⟨μ,hμ,wall⟩ := lowest hc (isCompact_sphere x r) (a := h x) fun y hy =>
    low (sphere_subset_closedBall hy) fun e => by
      rw [e,mem_sphere,dist_self] at hy; exact hr.ne hy
  obtain ⟨c,hc1,hc2⟩ := exists_between hμ
  obtain ⟨q,hq,sub'⟩ := nhds_basis_closedBall.mem_iff.mp
    (hc.continuousAt.eventually_lt_const hc1 : ∀ᶠ y in 𝓝 x, h y < c)
  let s := min q (min r R)
  have s0 : 0 < s := lt_min hq (lt_min hr hR)
  have sr : s ≤ r := (min_le_right _ _).trans (min_le_left _ _)
  let W := closedBall x r ∩ {y | h y ≤ c}
  have hW : IsCompact W := (isCompact_closedBall x r).inter_right (isClosed_le hc continuous_const)
  have inside {y} (hy : y ∈ W) : y ∈ ball x r := by
    refine mem_ball.mpr (lt_of_le_of_ne (mem_closedBall.mp hy.1) fun e => ?_)
    exact (hc2.trans_le (wall y e)).not_ge hy.2
  obtain ⟨γ,hγ,up⟩ := lowest hc ((isCompact_closedBall x r).inter_right
      (isClosed_le continuous_const (continuous_id.dist continuous_const) :
        IsClosed {y : Space m | s/2 ≤ dist y x})) (a := h x) fun y hy =>
    low hy.1 fun e => by
      have := hy.2
      rw [mem_setOf_eq,e,dist_self] at this
      linarith
  obtain ⟨l,hl,lg⟩ := exists_between hγ
  let K := W ∩ {y | l ≤ h y}
  have hK : IsCompact K := hW.inter_right (isClosed_le continuous_const hc)
  haveI := isCompact_iff_compactSpace.mp hK
  haveI := isCompact_iff_compactSpace.mp hW
  have reg (y : Space m) (hy : y ∈ closedBall x r) (ne : y ≠ x) : ∇ h y ≠ 0 :=
    fun e => ne (alone y (sub hy).2 e)
  have Kne {y} (hy : y ∈ K) : y ≠ x := fun e => by
    have := hy.2
    rw [e] at this
    exact hl.not_ge this
  obtain ⟨ε,hε,mono⟩ := climbs (X := K) hh.neg continuous_subtype_val
    ((slope_cont hh.neg).comp continuous_subtype_val) fun y =>
      slope_up ((slope_neg h y).trans_ne (neg_ne_zero.mpr (reg y y.2.1.1 (Kne y.2))))
  have sc := slope_cont hh
  obtain ⟨δ,hδ,near'⟩ := soon (X := W) (F := fun z : ℝ × W => z.2.val - z.1 • ∇ h z.2.val)
    (by fun_prop) (isOpen_ball (x := x) (ε := r)) fun y => by
      change y.val - (0:ℝ) • _ ∈ _
      rw [zero_smul,sub_zero]; exact inside y.2
  let a := min ε δ
  have a0 : 0 < a := lt_min hε hδ
  let lam (y : Space m) : ℝ := min 1 (max (h y - l) 0)
  have lc : Continuous lam := by unfold lam; fun_prop
  have l0 (y) : 0 ≤ lam y := le_min zero_le_one (le_max_right _ _)
  have l1 (y) : lam y ≤ 1 := min_le_left _ _
  have lpos {y} (hy : l < h y) : 0 < lam y :=
    lt_min one_pos (lt_max_of_lt_left (sub_pos.mpr hy))
  let f (y : Space m) : Space m := y - (a * lam y) • ∇ h y
  have hf : Continuous f := by unfold f; fun_prop
  have falls : ∀ y ∈ W, l < h y → ∀ t : ℝ, 0 < t → t ≤ 1 → h (y + t • (f y - y)) < h y := by
    intro y hy ly t t0 t1
    have pos : 0 < t * (a * lam y) := mul_pos t0 (mul_pos a0 (lpos ly))
    have le : t * (a * lam y) ≤ ε := by
      have : a * lam y ≤ a := mul_le_of_le_one_right a0.le (l1 y)
      have : t * (a * lam y) ≤ a * lam y :=
        mul_le_of_le_one_left (mul_nonneg a0.le (l0 y)) t1
      have : a ≤ ε := min_le_left _ _
      linarith
    have k := mono ⟨y,hy,ly.le⟩ ⟨le_rfl,hε.le⟩ ⟨pos.le,le⟩ pos
    have e : y + t • (f y - y) = y + (t * (a * lam y)) • ∇ (-h) y := by
      rw [slope_neg]; simp only [f]; module
    rw [e]
    simp only [zero_smul,add_zero] at k
    exact neg_lt_neg_iff.mp k
  have rests : ∀ y ∈ W, h y ≤ l → f y = y := by
    intro y _ ly
    have : lam y = 0 := by
      simp only [lam]
      rw [max_eq_right (sub_nonpos.mpr ly),min_eq_right zero_le_one]
    simp only [f,this,mul_zero,zero_smul,sub_zero]
  have maps : MapsTo f W W := by
    intro y hy
    refine ⟨ball_subset_closedBall (near' (a * lam y) (mul_nonneg a0.le (l0 y)) ?_ ⟨y,hy⟩),?_⟩
    · exact (mul_le_of_le_one_right a0.le (l1 y)).trans (min_le_right _ _)
    · rcases le_or_gt (h y) l with k | k
      · rw [rests y hy k]; exact hy.2
      · have := falls y hy k 1 one_pos le_rfl
        rw [one_smul,add_sub_cancel] at this
        exact this.le.trans hy.2
  have dp (z : Rim m) : dist (x + s • z.val) x = s := by
    rw [dist_eq_norm,add_sub_cancel_left,Counting.size z s0.le]
  have pc : Continuous fun z : Rim m => x + s • z.val := by fun_prop
  have pr (z : Rim m) : x + s • z.val ∈ closedBall x r := (dp z).le.trans sr
  have pW (z : Rim m) : x + s • z.val ∈ W :=
    ⟨pr z,(show h _ < c from sub' ((dp z).le.trans (min_le_left _ _))).le⟩
  have main := falling (x := x) (ρ := s/2) hc hf hW maps lg falls rests
    (fun y hy k => by
      by_contra b
      exact (up y ⟨hy.1,not_lt.mp b⟩).not_gt k) pc pW fun z => by rw [dp]; linarith
  refine ⟨s,s0,(min_le_right _ _).trans (min_le_right _ _),?_⟩
  have pne (z : Rim m) : x + s • z.val ≠ x := fun e => by
    have := dp z
    rw [e,dist_self] at this
    exact s0.ne this
  have hl' (z : Rim m) : l < h (x + s • z.val) :=
    lg.trans_le (up _ ⟨pr z,by rw [mem_setOf_eq,dp]; linarith⟩)
  have A : spin (fun z : Rim m => f (x + s • z.val) - (x + s • z.val)) =
      round (fun y => -∇ h y) x s := by
    refine Eq.trans (congrArg spin (funext fun z => ?_)) (spin_scale
      (u := fun z : Rim m => -∇ h (x + s • z.val)) (c := fun z => a * lam (x + s • z.val))
      (by fun_prop) (fun z => neg_ne_zero.mpr (reg _ (pr z) (pne z))) (by fun_prop)
      fun z => mul_pos a0 (lpos (hl' z)))
    simp only [f]; module
  have B : spin (fun z : Rim m => x - (x + s • z.val)) = inward m := by
    refine Eq.trans (congrArg spin (funext fun z => ?_)) (spin_scale
      (u := fun z : Rim m => -z.val) (c := fun _ => s) continuous_subtype_val.neg
      (fun z => neg_ne_zero.mpr (sphere_ne z)) continuous_const fun _ => s0)
    module
  rw [← A,main,B]

/-- In the plane, the gradient has index one at an isolated critical point
where the function is least. -/
theorem least_index {h : Space 0 → ℝ} {x : Space 0} (hh : ContDiff ℝ 1 h) (k : IsLocalMin h x)
    {R : ℝ} (hR : 0 < R) (alone : Alone (∇ h) x R) : index (∇ h) x = 1 := by
  obtain ⟨r,r0,rR,e⟩ := least_round hh k hR alone
  have sc := slope_cont hh
  rw [index_eq sc r0 (alone.mono rR),← inward_one,← e]
  refine (spin_neg (u := fun z : Rim 0 => ∇ h (x + r • z.val)) (by fun_prop) fun z e => ?_).symm
  have d : dist (x + r • z.val) x = r := by
    rw [dist_eq_norm,add_sub_cancel_left,Counting.size z r0.le]
  have := alone _ (d.le.trans rR) e
  rw [this,dist_self] at d
  exact r0.ne d

theorem most_index {h : Space 0 → ℝ} {x : Space 0} (hh : ContDiff ℝ 1 h) (k : IsLocalMax h x)
    {R : ℝ} (hR : 0 < R) (alone : Alone (∇ h) x R) : index (∇ h) x = 1 := by
  have e : ∇ (-h) = fun y => -∇ h y := funext (slope_neg h)
  have alone' : Alone (∇ (-h)) x R := fun z hz k => alone z hz (neg_eq_zero.mp ((slope_neg h z).symm.trans k))
  have a := least_index hh.neg k.neg hR alone'
  have sc := slope_cont hh
  have a' : index (∇ (-h)) x = 1 := a
  have nc : Continuous (∇ (-h)) := slope_cont hh.neg
  rw [index_eq nc hR alone',e] at a'
  rw [index_eq sc hR alone,← a']
  refine (spin_neg (u := fun z : Rim 0 => ∇ h (x + R • z.val)) (by fun_prop) fun z e => ?_).symm
  have d : dist (x + R • z.val) x = R := by
    rw [dist_eq_norm,add_sub_cancel_left,Counting.size z hR.le]
  have := alone _ d.le e
  rw [this,dist_self] at d
  exact hR.ne d

end
end Kinsey.TopologyOfSurfaces.Chapter11
