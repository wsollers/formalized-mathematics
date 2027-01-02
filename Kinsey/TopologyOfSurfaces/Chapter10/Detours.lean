import Kinsey.TopologyOfSurfaces.Chapter10.ParallelPolygons

/-! The detours in the proof of the Jordan curve theorem for polygons: a segment between two points
on one side is led past the polygon along a parallel polygon on that side. -/

namespace Kinsey.TopologyOfSurfaces.Chapter10
open Set Metric Complex Topology Filter Rays
noncomputable section
namespace Parallels

variable {n : ℕ} {v : Fin n → ℂ}

lemma trace_joined (pos : 0 < n) (w : Fin n → ℂ) {x y : ℂ} (hx : x ∈ trace w) (hy : y ∈ trace w) :
    JoinedIn (trace w) x y := by
  obtain ⟨m,rfl⟩ : ∃ m, n = m+1 := ⟨n-1,by omega⟩
  have inside_ (i) {a b : ℂ} (ha : a ∈ side w i) (hb : b ∈ side w i) : JoinedIn (trace w) a b :=
    (JoinedIn.of_segment_subset ((convex_segment _ _).segment_subset ha hb)).mono
      (subset_iUnion (fun i => side w i) i)
  have corner : ∀ k (hk : k < m+1), JoinedIn (trace w) (w 0) (w ⟨k,hk⟩) := by
    intro k
    induction k with
    | zero => intro hk; exact inside_ 0 (left_mem_segment ℝ _ _) (left_mem_segment ℝ _ _)
    | succ k ih =>
      intro hk
      refine (ih (by omega)).trans (inside_ ⟨k,by omega⟩ (left_mem_segment ℝ _ _) ?_)
      have e : finRotate (m+1) ⟨k,by omega⟩ = ⟨k+1,hk⟩ := finRotate_of_lt (by omega)
      rw [side,e]; exact right_mem_segment ℝ _ _
  have all {x : ℂ} (hx : x ∈ trace w) : JoinedIn (trace w) (w 0) x := by
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    exact (corner i i.isLt).trans (inside_ i (left_mem_segment ℝ _ _) hi)
  exact (all hx).symm.trans (all hy)

/-- The two sides of the polygon, in either order. -/
structure Halves (v : Fin n → ℂ) (S S' : Set ℂ) : Prop where
  left : IsOpen S
  right : IsOpen S'
  apart : Disjoint S S'
  cover : S ∪ S' = (trace v)ᶜ
  rim : frontier S = trace v
  rim' : frontier S' = trace v

lemma Halves.symm {S S' : Set ℂ} (h : Halves v S S') : Halves v S' S :=
  ⟨h.right,h.left,h.apart.symm,by rw [union_comm,h.cover],h.rim',h.rim⟩

lemma halves (h : SimplePolygon v) : Halves v (Outside v) (Inside v) := by
  have s := theorem_10_14_polygon h
  have f := jordan_boundary h.circle s
  exact ⟨(open_parity h).1,(open_parity h).2,s.2.1,s.1.symm,f.1,f.2⟩

lemma Halves.pick {S S' K : Set ℂ} (h : Halves v S S') (hK : IsPreconnected K)
    (off : Disjoint K (trace v)) {x : ℂ} (hx : x ∈ K) (xS : x ∈ S) : K ⊆ S := by
  refine (hK.subset_or_subset h.left h.right h.apart (h.cover ▸ off.subset_compl_right)).resolve_right
    fun k => disjoint_left.mp h.apart xS (k hx)

/-- Points near the inside of a side lie on the moved sides. -/
lemma near_mid (h : SimplePolygon v) {i} {c : ℂ} (c0 : cross (heading v i) (c-v i) = 0)
    (c1 : 0 < dot (heading v i) (c-v i)) (c2 : dot (heading v i) (c-v i) < len v i) :
    ∀ᶠ z in 𝓝 c, z ∈ trace (shift v (cross (heading v i) (z-v i))) := by
  have f : Continuous fun z => cross (heading v i) (z-v i) := by unfold cross; fun_prop
  have g : Continuous fun z => dot (heading v i) (z-v i) := by unfold dot; fun_prop
  have t : Tendsto (fun z => cross (heading v i) (z-v i)) (𝓝 c) (𝓝 0) := by
    have := f.tendsto c; rwa [c0] at this
  have a : ∀ᶠ z in 𝓝 c, cross (heading v i) (z-v i)*dot (heading v i) (drift v i) <
      dot (heading v i) (z-v i) :=
    (f.mul continuous_const).continuousAt.eventually_lt g.continuousAt (by simpa [c0] using c1)
  have b : ∀ᶠ z in 𝓝 c, dot (heading v i) (z-v i) <
      len v i+cross (heading v i) (z-v i)*dot (heading v i) (drift v (finRotate n i)) :=
    g.continuousAt.eventually_lt (continuous_const.add (f.mul continuous_const)).continuousAt
      (by simpa [c0] using c2)
  filter_upwards [a,b,t.eventually (reach_pos h)] with z ha hb hr
  exact mem_iUnion.mpr ⟨i,(on_side h (hr i)).mpr ⟨rfl,ha.le,hb.le⟩⟩

lemma side_sign (h : SimplePolygon v) {S S' : Set ℂ} (hS : Halves v S S') :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ᶠ δ in 𝓝 (0:ℝ), (0 < σ*δ → trace (shift v δ) ⊆ S) ∧
      (σ*δ < 0 → trace (shift v δ) ⊆ S') := by
  have pos : 0 < n := by have := h.sides; omega
  let i : Fin n := ⟨0,pos⟩
  obtain ⟨ε,e0,he⟩ := Metric.eventually_nhds_iff.mp (misses h)
  have he (δ : ℝ) (k : |δ| < ε) (n0 : δ ≠ 0) : Disjoint (trace (shift v δ)) (trace v) :=
    he (by simpa [Real.dist_eq] using k) n0
  have conn (w : Fin n → ℂ) : IsPreconnected (trace w) := by
    refine isPreconnected_of_forall (w i) fun y hy => ?_
    obtain ⟨γ,hγ⟩ := trace_joined pos w (corner_on w i) hy
    exact ⟨range γ,by rintro _ ⟨t,rfl⟩; exact hγ t,⟨0,γ.source⟩,⟨1,γ.target⟩,isPreconnected_range γ.continuous⟩
  have whole {R R' : Set ℂ} (hR : Halves v R R') (J : Set ℝ) (cJ : IsPreconnected J)
      (small : ∀ δ ∈ J, |δ| < ε ∧ δ ≠ 0) : (∀ δ ∈ J, trace (shift v δ) ⊆ R) ∨
      (∀ δ ∈ J, trace (shift v δ) ⊆ R') := by
    have cg : Continuous fun δ => shift v δ i := by unfold shift; fun_prop
    have cI := cJ.image _ cg.continuousOn
    have off : (fun δ => shift v δ i) '' J ⊆ R ∪ R' := by
      rw [hR.cover]; rintro _ ⟨δ,hδ,rfl⟩
      exact disjoint_left.mp (he δ (small δ hδ).1 (small δ hδ).2) (corner_on _ i)
    rcases cI.subset_or_subset hR.left hR.right hR.apart off with k|k
    · exact .inl fun δ hδ => hR.pick (conn _) (he δ (small δ hδ).1 (small δ hδ).2) (corner_on _ i)
        (k ⟨δ,hδ,rfl⟩)
    · exact .inr fun δ hδ => hR.symm.pick (conn _) (he δ (small δ hδ).1 (small δ hδ).2) (corner_on _ i)
        (k ⟨δ,hδ,rfl⟩)
  have both {R R' : Set ℂ} (hR : Halves v R R') (a : ∀ δ ∈ Ioo 0 ε, trace (shift v δ) ⊆ R)
      (b : ∀ δ ∈ Ioo (-ε) 0, trace (shift v δ) ⊆ R) : False := by
    let c : ℂ := v i+(len v i/2) • heading v i
    have lp := len_pos h i
    have e : c-v i = (len v i/2) • heading v i := by simp [c]
    have c0 : cross (heading v i) (c-v i) = 0 := by rw [e,cross_smul,cross_self,mul_zero]
    have c1 : dot (heading v i) (c-v i) = len v i/2 := by rw [e,dot_smul,heading_unit h,mul_one]
    have cT : c ∈ trace v := mem_iUnion.mpr ⟨i,base_side h (by linarith) (by linarith)⟩
    have cl : c ∈ closure R' := by rw [← hR.rim'] at cT; exact frontier_subset_closure cT
    have f : Continuous fun z => cross (heading v i) (z-v i) := by unfold cross; fun_prop
    have sm : ∀ᶠ z in 𝓝 c, |cross (heading v i) (z-v i)| < ε :=
      f.abs.continuousAt.eventually_lt_const (by change |cross (heading v i) (c-v i)| < ε; rw [c0]; simpa using e0)
    obtain ⟨z,zR,hz,sz⟩ := ((mem_closure_iff_frequently.mp cl).and_eventually
      ((near_mid h c0 (by rw [c1]; linarith) (by rw [c1]; linarith)).and sm)).exists
    have sz := abs_lt.mp sz
    rcases lt_trichotomy (cross (heading v i) (z-v i)) 0 with k|k|k
    · exact disjoint_left.mp hR.apart (b _ ⟨sz.1,k⟩ hz) zR
    · rw [k,shift_zero] at hz
      have : z ∈ (trace v)ᶜ := hR.cover ▸ .inr zR
      exact this hz
    · exact disjoint_left.mp hR.apart (a _ ⟨k,sz.2⟩ hz) zR
  have near : ∀ᶠ δ in 𝓝 (0:ℝ), |δ| < ε :=
    continuous_abs.continuousAt.eventually_lt_const (by simpa using e0)
  have P := whole hS (Ioo 0 ε) isPreconnected_Ioo fun δ k => ⟨by rw [abs_of_pos k.1]; exact k.2,k.1.ne'⟩
  have N := whole hS (Ioo (-ε) 0) isPreconnected_Ioo fun δ k =>
    ⟨by rw [abs_of_neg k.2]; linarith [k.1],k.2.ne⟩
  rcases P with P|P <;> rcases N with N|N
  · exact (both hS P N).elim
  · refine ⟨1,.inl rfl,?_⟩
    filter_upwards [near] with δ hδ
    have := abs_lt.mp hδ
    exact ⟨fun k => P δ ⟨by linarith,this.2⟩,fun k => N δ ⟨this.1,by linarith⟩⟩
  · refine ⟨-1,.inr rfl,?_⟩
    filter_upwards [near] with δ hδ
    have := abs_lt.mp hδ
    exact ⟨fun k => N δ ⟨this.1,by linarith⟩,fun k => P δ ⟨by linarith,this.2⟩⟩
  · exact (both hS.symm P N).elim

/-- A ray which leaves the polygon meets the polygons parallel to it on the side it enters. -/
lemma entry (h : SimplePolygon v) {c u : ℂ} (hc : c ∈ trace v)
    (off : ∀ᶠ s in 𝓝[>] (0:ℝ), c+s • u ∉ trace v) :
    ∃ κ : ℝ, κ ≠ 0 ∧ ∀ᶠ δ in 𝓝 (0:ℝ), 0 < δ/κ → c+(δ/κ) • u ∈ trace (shift v δ) := by
  have stay (i) (k0 : cross (heading v i) (c-v i) = 0) (k1 : cross (heading v i) u = 0)
      (k2 : ∀ᶠ s in 𝓝[>] (0:ℝ), 0 ≤ dot (heading v i) (c-v i)+s*dot (heading v i) u ∧
        dot (heading v i) (c-v i)+s*dot (heading v i) u ≤ len v i) : False := by
    obtain ⟨s,a,b⟩ := (off.and k2).exists
    refine a (mem_iUnion.mpr ⟨i,(on_base h).mpr ?_⟩)
    have e : c+s • u-v i = (c-v i)+s • u := by abel
    rw [e,cross_add,cross_smul,dot_add,dot_smul,k0,k1]
    exact ⟨by ring,b⟩
  have quot {κ : ℝ} (a b : ℝ) (ab : a < b) (r m : ℝ) : ∀ᶠ δ in 𝓝 (0:ℝ), a+δ/κ*r < b+δ*m := by
    refine ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) ?_
    simpa using ab
  have move {a b : ℝ} (m : ℝ) (ab : a < b) : ∀ᶠ s in 𝓝[>] (0:ℝ), a+s*m < b := by
    refine Filter.Eventually.filter_mono nhdsWithin_le_nhds (ContinuousAt.eventually_lt (f := fun s : ℝ => a+s*m) (g := fun _ => b) (by fun_prop) (by fun_prop) ?_)
    simpa using ab
  have rise {a b : ℝ} (m : ℝ) (ab : a < b) : ∀ᶠ s in 𝓝[>] (0:ℝ), a < b+s*m := by
    refine Filter.Eventually.filter_mono nhdsWithin_le_nhds (ContinuousAt.eventually_lt (f := fun _ : ℝ => a) (g := fun s => b+s*m) (by fun_prop) (by fun_prop) ?_)
    simpa using ab
  obtain ⟨j,hj⟩ := mem_iUnion.mp hc
  by_cases corner : ∃ k, c = v k
  · obtain ⟨k,rfl⟩ := corner
    obtain ⟨i,rfl⟩ := (finRotate n).surjective k
    have uA := heading_unit h i
    have uB := heading_unit h (finRotate n i)
    have lA := len_pos h i
    have lB := len_pos h (finRotate n i)
    have eA : v (finRotate n i)-v i = len v i • heading v i := by rw [next_corner h i]; abel
    have dA : dot (heading v i) (v (finRotate n i)-v i) = len v i := by rw [eA,dot_smul,uA,mul_one]
    have cA : cross (heading v i) (v (finRotate n i)-v i) = 0 := by rw [eA,cross_smul,cross_self,mul_zero]
    have nA : ¬ (cross (heading v i) u = 0 ∧ dot (heading v i) u ≤ 0) := by
      rintro ⟨a,b⟩
      refine stay i cA a ?_
      rw [dA]
      filter_upwards [rise (dot (heading v i) u) lA,self_mem_nhdsWithin] with s k (pos : 0 < s)
      exact ⟨k.le,by nlinarith⟩
    have nB : ¬ (cross (heading v (finRotate n i)) u = 0 ∧ 0 ≤ dot (heading v (finRotate n i)) u) := by
      rintro ⟨a,b⟩
      refine stay (finRotate n i) (by rw [sub_self]; simp [cross]) a ?_
      rw [sub_self,show dot (heading v (finRotate n i)) 0 = 0 by simp [dot]]
      filter_upwards [move (dot (heading v (finRotate n i)) u) lB,self_mem_nhdsWithin] with s k (pos : 0 < s)
      exact ⟨by positivity,k.le⟩
    rcases corner_entry uA uB (not_back h i) (drift_left h i) (drift_right h _) nA nB with ⟨n0,k⟩|⟨n0,k⟩
    · refine ⟨_,n0,?_⟩
      filter_upwards [reach_pos h,quot (κ := cross (heading v i) u) 0 (len v i) lA
        (-dot (heading v i) u) (-dot (heading v i) (drift v i))] with δ rp lo pos
      refine mem_iUnion.mpr ⟨i,(on_side h (rp i)).mpr ?_⟩
      have e : v (finRotate n i)+(δ/cross (heading v i) u) • u-v i =
          (v (finRotate n i)-v i)+(δ/cross (heading v i) u) • u := by abel
      have := k δ pos
      rw [dot_smul] at this
      rw [e,cross_add,cross_smul,dot_add,dot_smul,cA,dA,div_mul_cancel₀ _ n0]
      exact ⟨by ring,by linarith,by linarith⟩
    · refine ⟨_,n0,?_⟩
      filter_upwards [reach_pos h,quot (κ := cross (heading v (finRotate n i)) u) 0 _ lB
        (dot (heading v (finRotate n i)) u)
        (dot (heading v (finRotate n i)) (drift v (finRotate n (finRotate n i))))] with δ rp lo pos
      refine mem_iUnion.mpr ⟨finRotate n i,(on_side h (rp _)).mpr ?_⟩
      have := k δ pos
      rw [dot_smul] at this
      rw [add_sub_cancel_left,cross_smul,dot_smul,div_mul_cancel₀ _ n0]
      exact ⟨rfl,by linarith,by linarith⟩
  · push Not at corner
    have uA := heading_unit h j
    obtain ⟨j0,j1,j2⟩ := (on_base h).mp hj
    have e := along_unit uA j0
    have j1 : 0 < dot (heading v j) (c-v j) := j1.lt_of_ne fun k => corner j (by
      rw [← k,zero_smul] at e; exact sub_eq_zero.mp e)
    have j2 : dot (heading v j) (c-v j) < len v j := j2.lt_of_ne fun k => corner (finRotate n j) (by
      rw [k] at e; rw [next_corner h j,← e]; abel)
    have n0 : cross (heading v j) u ≠ 0 := fun k => stay j j0 k (by
      filter_upwards [rise (dot (heading v j) u) j1,move (dot (heading v j) u) j2] with s a b
      exact ⟨a.le,b.le⟩)
    refine ⟨_,n0,?_⟩
    have t : Tendsto (fun δ : ℝ => c+(δ/cross (heading v j) u) • u) (𝓝 0) (𝓝 c) := by
      have : Continuous fun δ : ℝ => c+(δ/cross (heading v j) u) • u := by fun_prop
      simpa using this.tendsto 0
    filter_upwards [t.eventually (near_mid h j0 j1 j2)] with δ hδ _
    have e : c+(δ/cross (heading v j) u) • u-v j = (c-v j)+(δ/cross (heading v j) u) • u := by abel
    rwa [e,cross_add,cross_smul,j0,zero_add,div_mul_cancel₀ _ n0] at hδ

/-- Small distances of a given sign. -/
lemma pick_small {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {P : ℝ → Prop} (h : ∀ᶠ δ in 𝓝 (0:ℝ), P δ) :
    ∃ δ, 0 < σ*δ ∧ P δ := by
  have t : Tendsto (fun r : ℝ => σ*r) (𝓝[>] 0) (𝓝 0) := by
    have : Continuous fun r : ℝ => σ*r := by fun_prop
    have := this.tendsto 0
    rw [mul_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  obtain ⟨r,a,b⟩ := ((t.eventually h).and self_mem_nhdsWithin).exists
  have b : 0 < r := b
  refine ⟨_,?_,a⟩
  rcases hσ with rfl|rfl <;> linarith

lemma step (h : SimplePolygon v) {S S' : Set ℂ} (hS : Halves v S S') {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (sgn : ∀ᶠ δ in 𝓝 (0:ℝ), (0 < σ*δ → trace (shift v δ) ⊆ S) ∧ (σ*δ < 0 → trace (shift v δ) ⊆ S'))
    {c u : ℂ} (hc : c ∈ trace v) (hu : ∀ᶠ s in 𝓝[>] (0:ℝ), c+s • u ∈ S) {ε : ℝ} (e0 : 0 < ε) :
    ∀ᶠ δ in 𝓝 (0:ℝ), 0 < σ*δ → ∃ s, 0 < s ∧ s < ε ∧ c+s • u ∈ trace (shift v δ) ∧
      ∀ r ∈ Ioc 0 s, c+r • u ∈ S := by
  obtain ⟨κ,k0,hk⟩ := entry h hc (hu.mono fun s hs => by
    have : c+s • u ∈ (trace v)ᶜ := hS.cover ▸ .inl hs
    exact this)
  obtain ⟨η,η0,hη⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hu
  have η0 : 0 < η := η0
  have t : Tendsto (fun δ : ℝ => δ/κ) (𝓝 0) (𝓝 0) := by
    have : Continuous fun δ : ℝ => δ/κ := by fun_prop
    simpa using this.tendsto 0
  have small := t.eventually (gt_mem_nhds (lt_min e0 η0))
  have good : 0 < σ*κ := by
    by_contra bad
    have bad : σ*κ < 0 := lt_of_le_of_ne (not_lt.mp bad) (mul_ne_zero (by rcases hσ with rfl|rfl <;> norm_num) k0)
    have hσ' : -σ = 1 ∨ -σ = -1 := by rcases hσ with rfl|rfl <;> norm_num
    obtain ⟨δ,d0,⟨d1,d2⟩,d3⟩ := pick_small hσ' ((sgn.and hk).and small)
    have q : 0 < δ/κ := by
      have : 0 < (-σ*δ)*(-(σ*κ)) := mul_pos d0 (by linarith)
      have s2 : σ*σ = 1 := by rcases hσ with rfl|rfl <;> norm_num
      have : 0 < δ*κ := by nlinarith
      have := div_pos this (by positivity : 0 < κ^2)
      have e : δ*κ/κ^2 = δ/κ := by field_simp
      rwa [e] at this
    exact disjoint_left.mp hS.apart (hη ⟨q,d3.trans_le (min_le_right _ _)⟩) (d1.2 (by linarith) (d2 q))
  filter_upwards [hk,small] with δ a b pos
  have q : 0 < δ/κ := by
    have s2 : σ*σ = 1 := by rcases hσ with rfl|rfl <;> norm_num
    have : 0 < (σ*δ)*(σ*κ) := mul_pos pos good
    have : 0 < δ*κ := by nlinarith
    have := div_pos this (by positivity : 0 < κ^2)
    have e : δ*κ/κ^2 = δ/κ := by field_simp
    rwa [e] at this
  exact ⟨_,q,b.trans_le (min_le_left _ _),a q,fun r hr =>
    hη ⟨hr.1,hr.2.trans_lt (b.trans_le (min_le_right _ _))⟩⟩

end Parallels

/-- The point of the line through `p` and `q` at time `t`. -/
def along (p q : ℂ) (t : ℝ) : ℂ := p+t • (q-p)

/-- The two sides of a polygon, named in either order. -/
def OppositeSides (v : Fin n → ℂ) (S S' : Set ℂ) : Prop :=
  (S = Outside v ∧ S' = Inside v) ∨ (S = Inside v ∧ S' = Outside v)

/-- Each side of `w` is parallel to the same side of `v`, with the same sense, and each corner is
within `ε` of the same corner. -/
structure ParallelCopy (v w : Fin n → ℂ) (ε : ℝ) : Prop where
  parallel : ∀ i, ∃ r : ℝ, 0 < r ∧ w (finRotate n i)-w i = r • (v (finRotate n i)-v i)
  near : ∀ i, dist (w i) (v i) < ε

/-- The part of the segment from `a` to `b` can be replaced by a path along the polygon `w`: leave
the segment shortly before `a` and come back to it shortly after `b`, staying in `S`. -/
def Detour (S : Set ℂ) (w : Fin n → ℂ) (p q : ℂ) (ε a b : ℝ) : Prop :=
  ∃ a' b', 0 < a' ∧ a-ε < a' ∧ a' < a ∧ b < b' ∧ b' < b+ε ∧ b' < 1 ∧
    (∀ t ∈ Ico a' a ∪ Ioc b b', along p q t ∈ S) ∧
    trace w ⊆ S ∧ JoinedIn (trace w) (along p q a') (along p q b')

namespace Parallels
variable {n : ℕ} {v : Fin n → ℂ}

lemma OppositeSides.halves (h : SimplePolygon v) {S S' : Set ℂ} (s : OppositeSides v S S') :
    Halves v S S' := by
  rcases s with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  exacts [Parallels.halves h,(Parallels.halves h).symm]

lemma along_cont (p q : ℂ) : Continuous (along p q) := by unfold along; fun_prop

lemma copies (h : SimplePolygon v) {ε : ℝ} (e0 : 0 < ε) :
    ∀ᶠ δ in 𝓝 (0:ℝ), ParallelCopy v (shift v δ) ε := by
  have near : ∀ᶠ δ in 𝓝 (0:ℝ), ∀ i, dist (shift v δ i) (v i) < ε := eventually_all.mpr fun i => by
    have c : Continuous fun δ => dist (shift v δ i) (v i) := by unfold shift; fun_prop
    exact c.continuousAt.eventually_lt_const (by simpa [shift] using e0)
  filter_upwards [near,reach_pos h] with δ a b
  refine ⟨fun i => ⟨reachOf v δ i/len v i,div_pos (b i) (len_pos h i),?_⟩,a⟩
  rw [shift_next h,add_sub_cancel_left,heading,smul_smul,div_eq_mul_inv]

lemma free {S S' : Set ℂ} (hS : Halves v S S') {p q : ℂ} {J : Set ℝ} (cJ : IsPreconnected J)
    (off : ∀ t ∈ J, along p q t ∉ trace v) {r : ℝ} (hr : r ∈ J) (rS : along p q r ∈ S) :
    ∀ t ∈ J, along p q t ∈ S := fun t ht =>
  hS.pick (cJ.image _ (along_cont p q).continuousOn)
    (disjoint_left.mpr (by rintro _ ⟨t,ht,rfl⟩; exact off t ht)) ⟨r,hr,rfl⟩ rS ⟨t,ht,rfl⟩

lemma detour (h : SimplePolygon v) {S S' : Set ℂ} (hS : Halves v S S') {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (sgn : ∀ᶠ δ in 𝓝 (0:ℝ), (0 < σ*δ → trace (shift v δ) ⊆ S) ∧ (σ*δ < 0 → trace (shift v δ) ⊆ S'))
    {p q : ℂ} {a b : ℝ} (a0 : 0 < a) (b1 : b < 1) (ha : along p q a ∈ trace v) (hb : along p q b ∈ trace v)
    (before : ∀ᶠ s in 𝓝[>] (0:ℝ), along p q (a-s) ∈ S)
    (after : ∀ᶠ s in 𝓝[>] (0:ℝ), along p q (b+s) ∈ S) {ε : ℝ} (e0 : 0 < ε) :
    ∀ᶠ δ in 𝓝 (0:ℝ), 0 < σ*δ → Detour S (shift v δ) p q ε a b := by
  have pos : 0 < n := by have := h.sides; omega
  have eA (s : ℝ) : along p q a+s • -(q-p) = along p q (a-s) := by unfold along; module
  have eB (s : ℝ) : along p q b+s • (q-p) = along p q (b+s) := by unfold along; module
  have A := step h hS hσ sgn ha (u := -(q-p)) (by simpa only [eA] using before) (lt_min e0 a0)
  have B := step h hS hσ sgn hb (u := q-p) (by simpa only [eB] using after) (lt_min e0 (sub_pos.mpr b1))
  filter_upwards [A,B,sgn] with δ A B g d
  obtain ⟨s,s0,s1,s2,s3⟩ := A d
  obtain ⟨t,t0,t1,t2,t3⟩ := B d
  simp only [eA] at s2 s3
  simp only [eB] at t2 t3
  obtain ⟨s4,s5⟩ := lt_min_iff.mp s1
  obtain ⟨t4,t5⟩ := lt_min_iff.mp t1
  refine ⟨a-s,b+t,by linarith,by linarith,by linarith,by linarith,by linarith,by linarith,?_,
    g.1 d,trace_joined pos _ s2 t2⟩
  rintro r (hr|hr)
  · have := s3 (a-r) ⟨by linarith [hr.2],by linarith [hr.1]⟩
    rwa [sub_sub_cancel] at this
  · have := t3 (r-b) ⟨by linarith [hr.1],by linarith [hr.2]⟩
    rwa [add_sub_cancel] at this

lemma part_joined {S : Set ℂ} {p q : ℂ} {a b : ℝ} (a0 : 0 ≤ a) (ab : a ≤ b) (b1 : b ≤ 1)
    (hS : ∀ t ∈ Icc a b, along p q t ∈ S) :
    JoinedIn (segment ℝ p q ∩ S) (along p q a) (along p q b) := by
  refine JoinedIn.of_segment_subset fun z hz => ?_
  rw [segment_eq_image'] at hz
  obtain ⟨t,ht,rfl⟩ := hz
  have e : along p q a+t • (along p q b-along p q a) = along p q (a+t*(b-a)) := by unfold along; module
  have m : a+t*(b-a) ∈ Icc a b := ⟨by nlinarith [ht.1],by nlinarith [ht.2]⟩
  refine ⟨?_,?_⟩
  · rw [segment_eq_image']
    exact ⟨a+t*(b-a),⟨a0.trans m.1,m.2.trans b1⟩,e.symm⟩
  · change along p q a+t • (along p q b-along p q a) ∈ S
    rw [e]; exact hS _ m

/-- One side after another: the times at which the line leaves or enters are finite in number. -/
lemma starts_finite (v : Fin n → ℂ) {S : Set ℂ} (off : Disjoint S (trace v)) (p q : ℂ) :
    {a | along p q a ∈ trace v ∧ ∀ᶠ s in 𝓝[>] (0:ℝ), along p q (a-s) ∈ S}.Finite ∧
    {a | along p q a ∈ trace v ∧ ∀ᶠ s in 𝓝[>] (0:ℝ), along p q (a+s) ∈ S}.Finite := by
  have low {i} {a b : ℝ} (ab : a < b) (ha : along p q a ∈ side v i) (hb : along p q b ∈ side v i)
      {t : ℝ} (ht : t ∈ Icc a b) : along p q t ∈ trace v := by
    refine mem_iUnion.mpr ⟨i,(convex_segment _ _).segment_subset ha hb ?_⟩
    rw [segment_eq_image']
    have d : 0 < b-a := by linarith
    refine ⟨(t-a)/(b-a),⟨div_nonneg (by linarith [ht.1]) d.le,(div_le_one d).mpr (by linarith [ht.2])⟩,?_⟩
    have e : t = a+(t-a)/(b-a)*(b-a) := by rw [div_mul_cancel₀ _ d.ne']; ring
    nth_rw 2 [e]
    unfold along; module
  have small {c : ℝ} (c0 : 0 < c) : ∀ᶠ s in 𝓝[>] (0:ℝ), s ∈ Ioo 0 c := Ioo_mem_nhdsGT c0
  constructor
  · refine (finite_iUnion (f := fun i => {a | along p q a ∈ side v i ∧
      ∀ᶠ s in 𝓝[>] (0:ℝ), along p q (a-s) ∈ S}) fun i => Set.Subsingleton.finite ?_).subset ?_
    · have no {a b : ℝ} (ab : a < b) (ha : along p q a ∈ side v i) (hb : along p q b ∈ side v i)
          (k : ∀ᶠ s in 𝓝[>] (0:ℝ), along p q (b-s) ∈ S) : False := by
        obtain ⟨s,k,s0,s1⟩ := (k.and (small (sub_pos.mpr ab))).exists
        exact disjoint_left.mp off k (low ab ha hb ⟨by linarith,by linarith⟩)
      rintro a ⟨ha,ka⟩ b ⟨hb,kb⟩
      rcases lt_trichotomy a b with k|k|k
      exacts [(no k ha hb kb).elim,k,(no k hb ha ka).elim]
    · rintro a ⟨ha,ka⟩
      obtain ⟨i,hi⟩ := mem_iUnion.mp ha
      exact mem_iUnion.mpr ⟨i,hi,ka⟩
  · refine (finite_iUnion (f := fun i => {a | along p q a ∈ side v i ∧
      ∀ᶠ s in 𝓝[>] (0:ℝ), along p q (a+s) ∈ S}) fun i => Set.Subsingleton.finite ?_).subset ?_
    · have no {a b : ℝ} (ab : a < b) (ha : along p q a ∈ side v i) (hb : along p q b ∈ side v i)
          (k : ∀ᶠ s in 𝓝[>] (0:ℝ), along p q (a+s) ∈ S) : False := by
        obtain ⟨s,k,s0,s1⟩ := (k.and (small (sub_pos.mpr ab))).exists
        exact disjoint_left.mp off k (low ab ha hb ⟨by linarith,by linarith⟩)
      rintro a ⟨ha,ka⟩ b ⟨hb,kb⟩
      rcases lt_trichotomy a b with k|k|k
      exacts [(no k ha hb ka).elim,k,(no k hb ha kb).elim]
    · rintro a ⟨ha,ka⟩
      obtain ⟨i,hi⟩ := mem_iUnion.mp ha
      exact mem_iUnion.mpr ⟨i,hi,ka⟩

lemma Halves.off {S S' : Set ℂ} (h : Halves v S S') : Disjoint S (trace v) :=
  disjoint_left.mpr fun z hz => by
    have : z ∈ (trace v)ᶜ := h.cover ▸ .inl hz
    exact this

lemma trace_closed (v : Fin n → ℂ) : IsClosed (trace v) :=
  isClosed_iUnion_of_finite fun i => (side_compact v i).isClosed

end Parallels

open Parallels in
/-- A segment whose ends lie on one side of a polygon may touch the polygon, cross it, pass through
corners or run along edges. Let `a ≤ b` be times such that the segment is on that side just before
`a` and just after `b`: a corner (`a = b`), a whole edge, or a longer piece. A single polygon
parallel to the given one, on the same side and as near as desired, carries a detour around every
such piece at once, and with such detours the ends are joined on that side. -/
theorem figure_10_11 {n : ℕ} {v : Fin n → ℂ} (h : SimplePolygon v) {S S' : Set ℂ}
    (sides : OppositeSides v S S') {p q : ℂ} (hp : p ∈ S) (hq : q ∈ S) {ε : ℝ} (e0 : 0 < ε) :
    ∃ w : Fin n → ℂ, ParallelCopy v w ε ∧ trace w ⊆ S ∧
      (∀ a b, 0 < a → a ≤ b → b < 1 → along p q a ∈ trace v → along p q b ∈ trace v →
        (∀ᶠ s in 𝓝[>] (0:ℝ), along p q (a-s) ∈ S) → (∀ᶠ s in 𝓝[>] (0:ℝ), along p q (b+s) ∈ S) →
        Detour S w p q ε a b) ∧
      JoinedIn (segment ℝ p q ∩ S ∪ trace w) p q := by
  have hS := OppositeSides.halves h sides
  obtain ⟨σ,hσ,sgn⟩ := side_sign h hS
  obtain ⟨fA,fB⟩ := starts_finite v hS.off p q
  have every : ∀ᶠ δ in 𝓝 (0:ℝ), ∀ a ∈ {a | along p q a ∈ trace v ∧ ∀ᶠ s in 𝓝[>] (0:ℝ), along p q (a-s) ∈ S},
      ∀ b ∈ {b | along p q b ∈ trace v ∧ ∀ᶠ s in 𝓝[>] (0:ℝ), along p q (b+s) ∈ S},
      0 < a → b < 1 → 0 < σ*δ → Detour S (shift v δ) p q ε a b := by
    refine (eventually_all_finite fA).mpr fun a ha => (eventually_all_finite fB).mpr fun b hb => ?_
    by_cases a0 : 0 < a
    · by_cases b1 : b < 1
      · filter_upwards [detour h hS hσ sgn a0 b1 ha.1 hb.1 ha.2 hb.2 e0] with δ k _ _ using k
      · exact .of_forall fun _ _ k => (b1 k).elim
    · exact .of_forall fun _ k => (a0 k).elim
  obtain ⟨δ,d0,⟨cp,sg⟩,ev⟩ := pick_small hσ (((copies h e0).and sgn).and every)
  have dets := fun a b (a0 : 0 < a) (_ : a ≤ b) (b1 : b < 1) ha hb ka kb =>
    ev a ⟨ha,ka⟩ b ⟨hb,kb⟩ a0 b1 d0
  refine ⟨_,cp,sg.1 d0,dets,?_⟩
  have z0 : along p q 0 = p := by simp [along]
  have z1 : along p q 1 = q := by simp [along]
  let T : Set ℝ := Icc 0 1 ∩ along p q ⁻¹' trace v
  have cT : IsCompact T := isCompact_Icc.inter_right ((trace_closed v).preimage (along_cont p q))
  have sub : segment ℝ p q ∩ S ⊆ segment ℝ p q ∩ S ∪ trace (shift v δ) := subset_union_left
  rcases T.eq_empty_or_nonempty with e|ne
  · have k := free hS isPreconnected_Icc (J := Icc 0 1) (p := p) (q := q) (fun t ht m => by
      have : t ∈ T := ⟨ht,m⟩
      rw [e] at this; exact this) (r := 0) (by simp) (by rwa [z0])
    have := (part_joined le_rfl zero_le_one le_rfl k).mono sub
    rwa [z0,z1] at this
  obtain ⟨a,⟨⟨a0,a1⟩,ha⟩,la⟩ := cT.exists_isLeast ne
  obtain ⟨b,⟨⟨b0,b1⟩,hb⟩,lb⟩ := cT.exists_isGreatest ne
  have pn : p ∉ trace v := disjoint_left.mp hS.off hp
  have qn : q ∉ trace v := disjoint_left.mp hS.off hq
  have a0 : 0 < a := a0.lt_of_ne fun k => pn (by rw [← k] at ha; rwa [mem_preimage,z0] at ha)
  have b1 : b < 1 := b1.lt_of_ne fun k => qn (by rw [k] at hb; rwa [mem_preimage,z1] at hb)
  have ab : a ≤ b := la ⟨⟨b0,b1.le⟩,hb⟩
  have before := free hS isPreconnected_Ico (J := Ico 0 a) (p := p) (q := q) (fun t ht m =>
    absurd (la ⟨⟨ht.1,by linarith [ht.2]⟩,m⟩) (not_le.mpr ht.2)) (r := 0) ⟨le_rfl,a0⟩ (by rwa [z0])
  have after := free hS isPreconnected_Ioc (J := Ioc b 1) (p := p) (q := q) (fun t ht m =>
    absurd (lb ⟨⟨by linarith [ht.1],ht.2⟩,m⟩) (not_le.mpr ht.1)) (r := 1) ⟨b1,le_rfl⟩ (by rwa [z1])
  obtain ⟨a',b',a2,-,a3,b2,-,b3,-,-,J⟩ := dets a b a0 ab b1 ha hb
    (by filter_upwards [Ioo_mem_nhdsGT a0] with s hs using before _ ⟨by linarith [hs.2],by linarith [hs.1]⟩)
    (by filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr b1)] with s hs using
      after _ ⟨by linarith [hs.1],by linarith [hs.2]⟩)
  have X := (part_joined (S := S) (p := p) (q := q) le_rfl a2.le (by linarith)
    fun t ht => before t ⟨ht.1,ht.2.trans_lt a3⟩).mono sub
  have Y := (part_joined (S := S) (p := p) (q := q) (by linarith) b3.le le_rfl
    fun t ht => after t ⟨b2.trans_le ht.1,ht.2⟩).mono sub
  rw [z0] at X
  rw [z1] at Y
  exact (X.trans (J.mono subset_union_right)).trans Y
abbrev DetoursAroundCornersAndEdges := @figure_10_11

namespace Parallels
variable {n : ℕ} {v : Fin n → ℂ}

lemma along_sub (p q : ℂ) (t : ℝ) : along p q t-p = (t:ℂ)*(q-p) := by simp [along]

lemma hits_finite {p q : ℂ} (gen : Generic v p (q-p)) : {t | along p q t ∈ trace v}.Finite := by
  have e (t : ℝ) : along p q t = p+(t:ℂ)*(q-p) := by simp [along]
  refine (finite_iUnion (f := fun i => {t | along p q t ∈ side v i}) fun i =>
    Set.Subsingleton.finite fun s hs t ht => ?_).subset fun t ht => by
      obtain ⟨i,hi⟩ := mem_iUnion.mp (show along p q t ∈ trace v from ht)
      exact mem_iUnion.mpr ⟨i,hi⟩
  refine hit_once (gen i) (gen (finRotate n i)) (shifted.mpr ?_) (shifted.mpr ?_)
  · rw [← e]; exact hs
  · rw [← e]; exact ht

/-- A transverse crossing leads from one side to the other. -/
lemma switch (h : SimplePolygon v) {S S' : Set ℂ} (hS : Halves v S S') {p q : ℂ}
    (gen : Generic v p (q-p)) {t : ℝ} (ht : along p q t ∈ trace v) :
    (∀ᶠ s in 𝓝[>] (0:ℝ), along p q (t-s) ∈ S ∧ along p q (t+s) ∈ S') ∨
    (∀ᶠ s in 𝓝[>] (0:ℝ), along p q (t-s) ∈ S' ∧ along p q (t+s) ∈ S) := by
  obtain ⟨i,hi⟩ := mem_iUnion.mp ht
  obtain ⟨σ,hσ,sgn⟩ := side_sign h hS
  have u := heading_unit h i
  obtain ⟨c0,c1,c2⟩ := (on_base h).mp hi
  have line : cross (q-p) (along p q t-p) = 0 := by
    rw [show along p q t-p = t • (q-p) by simp [along],cross_smul,cross_self,mul_zero]
  have none (k) (e : along p q t = v k) : False := gen k (by rw [← e,line])
  have e := along_unit u c0
  have c1 : 0 < dot (heading v i) (along p q t-v i) := c1.lt_of_ne fun k => none i (by
    rw [← k,zero_smul] at e; exact sub_eq_zero.mp e)
  have c2 : dot (heading v i) (along p q t-v i) < len v i := c2.lt_of_ne fun k => none (finRotate n i) (by
    rw [k] at e; rw [next_corner h i,← e]; abel)
  have n0 : cross (heading v i) (q-p) ≠ 0 := fun k => gen i (by
    have e1 : v i-p = (along p q t-p)-(along p q t-v i) := by abel
    rw [e1,cross_sub,line,e,cross_smul,cross_swap (heading v i) (q-p),k]; ring)
  have near := near_mid h c0 c1 c2
  have flow (m : ℝ) : ∀ᶠ s in 𝓝[>] (0:ℝ), along p q (t+m*s) ∈
      trace (shift v (m*s*cross (heading v i) (q-p))) := by
    have tn : Tendsto (fun s : ℝ => along p q (t+m*s)) (𝓝[>] 0) (𝓝 (along p q t)) := by
      have c : Continuous fun s : ℝ => along p q (t+m*s) := by unfold along; fun_prop
      have := c.tendsto 0
      rw [mul_zero,add_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    filter_upwards [tn.eventually near] with s hs
    have e : along p q (t+m*s)-v i = (along p q t-v i)+(m*s) • (q-p) := by unfold along; module
    rwa [e,cross_add,cross_smul,c0,zero_add] at hs
  have sg (m : ℝ) : ∀ᶠ s in 𝓝[>] (0:ℝ), (0 < σ*(m*s*cross (heading v i) (q-p)) →
      along p q (t+m*s) ∈ S) ∧ (σ*(m*s*cross (heading v i) (q-p)) < 0 → along p q (t+m*s) ∈ S') := by
    have tn : Tendsto (fun s : ℝ => m*s*cross (heading v i) (q-p)) (𝓝[>] 0) (𝓝 0) := by
      have c : Continuous fun s : ℝ => m*s*cross (heading v i) (q-p) := by fun_prop
      have := c.tendsto 0
      rw [mul_zero,zero_mul] at this
      exact this.mono_left nhdsWithin_le_nhds
    filter_upwards [tn.eventually sgn,flow m] with s a b
    exact ⟨fun k => a.1 k b,fun k => a.2 k b⟩
  have all := (sg 1).and ((sg (-1)).and self_mem_nhdsWithin)
  have n1 : σ*cross (heading v i) (q-p) ≠ 0 := mul_ne_zero (by rcases hσ with rfl|rfl <;> norm_num) n0
  rcases n1.lt_or_gt with k|k
  · left
    filter_upwards [all] with s ⟨a,b,(s0 : 0 < s)⟩
    have := mul_neg_of_pos_of_neg s0 k
    refine ⟨?_,?_⟩
    · have := b.1 (by linarith); rwa [show t+-1*s = t-s by ring] at this
    · have := a.2 (by linarith); rwa [one_mul] at this
  · right
    filter_upwards [all] with s ⟨a,b,(s0 : 0 < s)⟩
    have := mul_pos s0 k
    refine ⟨?_,?_⟩
    · have := b.2 (by linarith); rwa [show t+-1*s = t-s by ring] at this
    · have := a.1 (by linarith); rwa [one_mul] at this

lemma even_hits (h : SimplePolygon v) {S S' : Set ℂ} (sides : OppositeSides v S S') {p q : ℂ}
    (hp : p ∈ S) (hq : q ∈ S) (gen : Generic v p (q-p)) :
    Even {t ∈ Ioo (0:ℝ) 1 | along p q t ∈ trace v}.ncard := by
  have pos : 0 < n := by have := h.sides; omega
  have d0 : q-p ≠ 0 := fun k => gen ⟨0,pos⟩ (by rw [k]; simp [cross])
  have gq : Generic v q (q-p) := fun i k => gen i (by
    have e : v i-p = (v i-q)+(q-p) := by abel
    rw [e,cross_add,k,cross_self,add_zero])
  have inj : Function.Injective (along p q) := fun s t e => by
    unfold along at e
    exact smul_left_injective ℝ d0 (add_left_cancel e)
  have fin := hits_finite gen
  let A : Set ℝ := {t ∈ Ioo (0:ℝ) 1 | along p q t ∈ trace v}
  let B : Set ℝ := {t | 1 < t ∧ along p q t ∈ trace v}
  have qn : q ∉ trace v := by rcases sides with ⟨rfl,-⟩|⟨rfl,-⟩ <;> exact hq.1
  have cB : crossings v q (q-p) = B.ncard := by
    rw [crossings,← ncard_image_of_injective B inj]
    congr 1
    ext z
    constructor
    · rintro ⟨hz,s,s0,rfl⟩
      have e : along p q (1+s) = q+(s:ℂ)*(q-p) := by simp [along]; ring
      exact ⟨1+s,⟨by linarith,by rwa [e]⟩,e⟩
    · rintro ⟨t,⟨t1,ht⟩,rfl⟩
      exact ⟨ht,t-1,by linarith,by simp [along]; ring⟩
  have cA : crossings v p (q-p) = A.ncard+B.ncard := by
    rw [← ncard_union_eq (disjoint_left.mpr fun t a b => by linarith [a.1.2,b.1])
      (fin.subset fun t a => a.2) (fin.subset fun t a => a.2),crossings,
      ← ncard_image_of_injective (A ∪ B) inj]
    congr 1
    ext z
    constructor
    · rintro ⟨hz,s,s0,rfl⟩
      have e : along p q s = p+(s:ℂ)*(q-p) := by simp [along]
      rw [← e] at hz
      refine ⟨s,?_,e⟩
      rcases lt_trichotomy s 1 with k|rfl|k
      · exact .inl ⟨⟨s0,k⟩,hz⟩
      · exact (qn (by simpa [along] using hz)).elim
      · exact .inr ⟨k,hz⟩
    · rintro ⟨t,(⟨⟨t0,t1⟩,ht⟩|⟨t1,ht⟩),rfl⟩
      · exact ⟨ht,t,t0,by simp [along]⟩
      · exact ⟨ht,t,by linarith,by simp [along]⟩
  have same {z : ℂ} {d e : ℂ} (hz : z ∉ trace v) (a : Generic v z d) (b : Generic v z e) :=
    (p215_l10_plane h hz).2.1 d e a b
  change Even A.ncard
  rcases sides with ⟨rfl,-⟩|⟨rfl,-⟩
  · obtain ⟨o,d,hd,k⟩ := hp
    obtain ⟨o',e,he,k'⟩ := hq
    have k := (same o hd gen).mp k
    have k' := (same o' he gq).mp k'
    rw [cA,Nat.even_add] at k; rw [cB] at k'
    exact k.mpr k'
  · obtain ⟨o,d,hd,k⟩ := hp
    obtain ⟨o',e,he,k'⟩ := hq
    have k := (not_congr (same o hd gen)).mp (Nat.not_even_iff_odd.mpr k)
    have k' := (not_congr (same o' he gq)).mp (Nat.not_even_iff_odd.mpr k')
    rw [cA,Nat.even_add] at k; rw [cB] at k'
    tauto

end Parallels

open Parallels in
/-- Two points on one side of a polygon, with the line through them missing every corner. The
segment crosses the polygon an even number of times and changes sides at each crossing. Every
section on the other side lies between two successive crossings. All these sections are replaced by
paths along one polygon which is parallel to the given one and lies on the side of the two points. -/
theorem figure_10_10 {n : ℕ} {v : Fin n → ℂ} (h : SimplePolygon v) {S S' : Set ℂ}
    (sides : OppositeSides v S S') {p q : ℂ} (hp : p ∈ S) (hq : q ∈ S)
    (gen : Generic v p (q-p)) :
    let T := {t ∈ Ioo (0:ℝ) 1 | along p q t ∈ trace v}
    T.Finite ∧ Even T.ncard ∧
    (∀ t ∈ T, (∀ᶠ s in 𝓝[>] (0:ℝ), along p q (t-s) ∈ S ∧ along p q (t+s) ∈ S') ∨
      (∀ᶠ s in 𝓝[>] (0:ℝ), along p q (t-s) ∈ S' ∧ along p q (t+s) ∈ S)) ∧
    (∀ t ∈ Ioo (0:ℝ) 1, along p q t ∈ S' →
      ∃ a ∈ T, ∃ b ∈ T, t ∈ Ioo a b ∧ ∀ r ∈ Ioo a b, along p q r ∈ S') ∧
    ∀ ε > 0, ∃ w : Fin n → ℂ, ParallelCopy v w ε ∧ trace w ⊆ S ∧
      (∀ a ∈ T, ∀ b ∈ T, a < b → (∀ r ∈ Ioo a b, along p q r ∈ S') → Detour S w p q ε a b) ∧
      JoinedIn (segment ℝ p q ∩ S ∪ trace w) p q := by
  intro T
  have hS := OppositeSides.halves h sides
  have fT : T.Finite := (hits_finite gen).subset fun t a => a.2
  have sw := fun t (ht : t ∈ T) => switch h hS gen ht.2
  have z0 : along p q 0 = p := by simp [along]
  have z1 : along p q 1 = q := by simp [along]
  have pn : p ∉ trace v := disjoint_left.mp hS.off hp
  have qn : q ∉ trace v := disjoint_left.mp hS.off hq
  refine ⟨fT,even_hits h sides hp hq gen,sw,fun t ht tS => ?_,fun ε e0 => ?_⟩
  · have tn := disjoint_left.mp hS.symm.off tS
    have nL : (T ∩ Iio t).Nonempty := by
      by_contra e
      have k := free hS isPreconnected_Icc (J := Icc 0 t) (p := p) (q := q) (fun r hr m => by
        rcases hr.1.eq_or_lt with rfl|r0
        · exact pn (by rwa [z0] at m)
        rcases hr.2.eq_or_lt with rfl|r1
        · exact tn m
        exact e ⟨r,⟨⟨r0,r1.trans ht.2⟩,m⟩,r1⟩) (r := 0) ⟨le_rfl,ht.1.le⟩ (by rwa [z0])
      exact disjoint_left.mp hS.apart (k t ⟨ht.1.le,le_rfl⟩) tS
    have nR : (T ∩ Ioi t).Nonempty := by
      by_contra e
      have k := free hS isPreconnected_Icc (J := Icc t 1) (p := p) (q := q) (fun r hr m => by
        rcases hr.1.eq_or_lt with rfl|r0
        · exact tn m
        rcases hr.2.eq_or_lt with rfl|r1
        · exact qn (by rwa [z1] at m)
        exact e ⟨r,⟨⟨ht.1.trans r0,r1⟩,m⟩,r0⟩) (r := 1) ⟨ht.2.le,le_rfl⟩ (by rwa [z1])
      exact disjoint_left.mp hS.apart (k t ⟨le_rfl,ht.2.le⟩) tS
    obtain ⟨a,⟨aT,ha⟩,la⟩ := (fT.inter_of_left _).isCompact.exists_isGreatest nL
    obtain ⟨b,⟨bT,hb⟩,lb⟩ := (fT.inter_of_left _).isCompact.exists_isLeast nR
    refine ⟨a,aT,b,bT,⟨ha,hb⟩,free hS.symm isPreconnected_Ioo (fun r hr m => ?_) ⟨ha,hb⟩ tS⟩
    have rT : r ∈ T := ⟨⟨aT.1.1.trans hr.1,hr.2.trans bT.1.2⟩,m⟩
    rcases lt_trichotomy r t with k|rfl|k
    · exact absurd (la ⟨rT,k⟩) (not_le.mpr hr.1)
    · exact tn m
    · exact absurd (lb ⟨rT,k⟩) (not_le.mpr hr.2)
  · obtain ⟨w,c,wS,det,J⟩ := figure_10_11 h sides hp hq e0
    refine ⟨w,c,wS,fun a aT b bT ab mid => det a b aT.1.1 ab.le bT.1.2 aT.2 bT.2 ?_ ?_,J⟩
    · rcases sw a aT with k|k
      · exact k.mono fun s k => k.1
      · obtain ⟨s,k,s0,s1⟩ := (k.and (Ioo_mem_nhdsGT (sub_pos.mpr ab))).exists
        exact (disjoint_left.mp hS.apart k.2 (mid _ ⟨by linarith,by linarith⟩)).elim
    · rcases sw b bT with k|k
      · obtain ⟨s,k,s0,s1⟩ := (k.and (Ioo_mem_nhdsGT (sub_pos.mpr ab))).exists
        exact (disjoint_left.mp hS.apart k.1 (mid _ ⟨by linarith,by linarith⟩)).elim
      · exact k.mono fun s k => k.2
abbrev CrossingsRemovedInPairs := @figure_10_10

end
end Kinsey.TopologyOfSurfaces.Chapter10
