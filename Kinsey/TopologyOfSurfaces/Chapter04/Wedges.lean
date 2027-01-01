import Kinsey.TopologyOfSurfaces.Chapter04.HalfDiscs

/-!
The star of a boundary vertex. Its triangles are `v, x 0, x 1`, then `v, x 1, x 2`,
up to `v, x (K-1), x K`, and the two outer edges `v, x 0` and `v, x K` are exposed.
The star is a half-disc, its boundary points are those on the two exposed edges,
and every other point near the vertex is an inner point.
-/

namespace Kinsey.TopologyOfSurfaces.Chapter04
open Set Function Topology
noncomputable section

structure Wedge {I V : Type*} [DecidableEq V] (L : I → Finset V) (v : V) (K : ℕ) (x : ℕ → V) : Prop where
  pos : 0 < K
  inj : ∀ i ≤ K, ∀ j ≤ K, x i = x j → i = j
  away : ∀ i ≤ K, x i ≠ v
  here : ∀ i < K, ∃ j, L j = {v,x i,x (i+1)}
  all : ∀ j, v ∈ L j → ∃ i < K, L j = {v,x i,x (i+1)}
  rims : ∀ e : Finset V, v ∈ e → (BoundaryEdge L e ↔ e = {v,x 0} ∨ e = {v,x K})

/-- The point lies on an exposed edge. -/
def OnRim {I V X : Type*} [DecidableEq V] [TopologicalSpace X] (T : Triangulation I V X) (y : X) : Prop :=
  ∃ e, BoundaryEdge T.labels e ∧ ∀ w, w ∉ e → coordinate T y w = 0

variable {I V X : Type*} [DecidableEq V] {v : V} {K : ℕ} {x : ℕ → V}

/-- The weight of `w` at place `s` of the broken line `x 0, x 1, …, x K`. -/
def bump (K : ℕ) (x : ℕ → V) (w : V) (s : ℝ) : ℝ :=
  ∑ i ∈ Finset.range (K+1), if x i = w then max 0 (1-|s-i|) else 0

lemma bump_cont (w : V) : Continuous (bump K x w) := by
  refine continuous_finsetSum _ fun i _ => ?_
  split_ifs <;> fun_prop

lemma bump_at (inj : ∀ i ≤ K, ∀ j ≤ K, x i = x j → i = j) {j : ℕ} (hj : j ≤ K) (s : ℝ) :
    bump K x (x j) s = max 0 (1-|s-j|) := by
  unfold bump
  rw [Finset.sum_eq_single j,if_pos rfl]
  · intro i hi ij
    exact if_neg fun e => ij (inj i (by have := Finset.mem_range.mp hi; omega) j hj e)
  · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h

lemma bump_off {w : V} (h : ∀ j ≤ K, x j ≠ w) (s : ℝ) : bump K x w s = 0 :=
  Finset.sum_eq_zero fun i hi => if_neg (h i (by have := Finset.mem_range.mp hi; omega))

lemma bump_mem (inj : ∀ i ≤ K, ∀ j ≤ K, x i = x j → i = j) (w : V) (s : ℝ) :
    0 ≤ bump K x w s ∧ bump K x w s ≤ 1 := by
  by_cases h : ∃ j ≤ K, x j = w
  · obtain ⟨j,hj,rfl⟩ := h
    rw [bump_at inj hj]
    exact ⟨le_max_left _ _,max_le zero_le_one (by linarith [abs_nonneg (s-j)])⟩
  · push Not at h
    rw [bump_off h]
    exact ⟨le_rfl,zero_le_one⟩

/-- Every place lies between two consecutive points. -/
lemma some_side (hK : 0 < K) {s : ℝ} (s0 : 0 ≤ s) (s1 : s ≤ K) :
    ∃ i < K, (i:ℝ) ≤ s ∧ s ≤ i+1 := by
  rcases s1.lt_or_eq with h | h
  · exact ⟨⌊s⌋₊,(Nat.floor_lt s0).mpr h,Nat.floor_le s0,(Nat.lt_floor_add_one s).le⟩
  · refine ⟨K-1,by omega,?_,?_⟩ <;> rw [h,Nat.cast_sub hK,Nat.cast_one] <;> linarith

lemma bump_low (inj : ∀ i ≤ K, ∀ j ≤ K, x i = x j → i = j) {i : ℕ} (hi : i < K) {s : ℝ}
    (a : (i:ℝ) ≤ s) (b : s ≤ i+1) :
    bump K x (x i) s = 1-(s-i) ∧ bump K x (x (i+1)) s = s-i ∧
      ∀ w, w ≠ x i → w ≠ x (i+1) → bump K x w s = 0 := by
  refine ⟨?_,?_,fun w h h' => ?_⟩
  · rw [bump_at inj hi.le,abs_of_nonneg (by linarith),max_eq_right (by linarith)]
  · rw [bump_at inj hi]
    push_cast
    rw [abs_of_nonpos (by linarith),max_eq_right (by linarith)]
    ring
  · by_cases q : ∃ j ≤ K, x j = w
    · obtain ⟨j,hj,rfl⟩ := q
      rw [bump_at inj hj,max_eq_left]
      have : j < i ∨ i+1 < j := by
        have : j ≠ i := fun q => h (q ▸ rfl)
        have : j ≠ i+1 := fun q => h' (q ▸ rfl)
        omega
      rcases this with l | l
      · have l : (j:ℝ)+1 ≤ i := by exact_mod_cast l
        linarith [le_abs_self (s-j)]
      · have l : (i:ℝ)+1+1 ≤ j := by exact_mod_cast l
        linarith [neg_abs_le (s-j)]
    · push Not at q
      exact bump_off q s

lemma bump_inj (hK : 0 < K) (inj : ∀ i ≤ K, ∀ j ≤ K, x i = x j → i = j) {s t : ℝ} (s0 : 0 ≤ s) (s1 : s ≤ K)
    (h : ∀ i ≤ K, bump K x (x i) s = bump K x (x i) t) : s = t := by
  obtain ⟨i,hi,a,b⟩ := some_side hK s0 s1
  obtain ⟨p,q,-⟩ := bump_low inj hi a b
  have h1 := h i hi.le
  have h2 := h (i+1) hi
  rw [p,bump_at inj hi.le] at h1
  rw [q,bump_at inj hi] at h2
  push_cast at h2
  simp only [max_def,abs] at h1 h2
  split_ifs at h1 h2 <;> linarith

/-- The weights of the point of the star that belongs to `z`. -/
def unroll (v : V) (K : ℕ) (x : ℕ → V) (z : ℂ) (w : V) : ℝ :=
  if w = v then 1-‖z‖ else ‖z‖*bump K x w (sweep K z)

lemma unroll_mid (z : ℂ) : unroll v K x z v = 1-‖z‖ := if_pos rfl

lemma unroll_side {w : V} (h : w ≠ v) (z : ℂ) :
    unroll v K x z w = ‖z‖*bump K x w (sweep K z) := if_neg h

lemma unroll_cont (inj : ∀ i ≤ K, ∀ j ≤ K, x i = x j → i = j) :
    Continuous fun (z : ℂ) w => unroll v K x z w := by
  refine continuous_pi fun w => ?_
  by_cases h : w = v
  · simp only [unroll,if_pos h]; fun_prop
  · simp only [unroll,if_neg h]
    exact sweep_cont K (bump_cont w) (fun s => (bump_mem inj w s).1) fun s => (bump_mem inj w s).2

variable {L : I → Finset V}

lemma Wedge.unroll_inj (h : Wedge L v K x) {z w : ℂ} (hz : 0 ≤ z.im) (hw : 0 ≤ w.im)
    (e : unroll v K x z = unroll v K x w) : z = w := by
  have n : ‖z‖ = ‖w‖ := by
    have := congrFun e v
    rw [unroll_mid,unroll_mid] at this
    linarith
  by_cases z0 : z = 0
  · rw [z0,norm_zero] at n
    rw [z0,norm_eq_zero.mp n.symm]
  refine sweep_inj h.pos hz hw n (bump_inj h.pos h.inj (sweep_mem K z).1 (sweep_mem K z).2
    fun i hi => mul_left_cancel₀ (norm_ne_zero_iff.mpr z0) ?_)
  have := congrFun e (x i)
  rwa [unroll_side (h.away i hi),unroll_side (h.away i hi),← n] at this

variable [TopologicalSpace X] (T : Triangulation I V X)

lemma Wedge.three_sum (h : Wedge L v K x) {i : ℕ} (hi : i < K) (f : V → ℝ) :
    ∑ w ∈ ({v,x i,x (i+1)} : Finset V), f w = f v + (f (x i) + f (x (i+1))) := by
  have ne : x i ≠ x (i+1) := fun q => by have := h.inj i hi.le (i+1) hi q; omega
  rw [Finset.sum_insert,Finset.sum_pair ne]
  simp [(h.away i hi.le).symm,(h.away (i+1) hi).symm]

lemma Wedge.fits (h : Wedge T.labels v K x) (z : HalfDisc) :
    ∃ i ∈ incident T.labels v, (∀ w, 0 ≤ unroll v K x z.val w) ∧ (∀ w, w ∉ T.labels i → unroll v K x z.val w = 0) ∧
      ∑ w ∈ T.labels i, unroll v K x z.val w = 1 := by
  obtain ⟨i,hi,a,b⟩ := some_side h.pos (sweep_mem K z.val).1 (sweep_mem K z.val).2
  obtain ⟨p,q,o⟩ := bump_low h.inj hi a b
  obtain ⟨j,hj⟩ := h.here i hi
  refine ⟨j,show v ∈ T.labels j by rw [hj]; simp,fun w => ?_,fun w hw => ?_,?_⟩
  · by_cases e : w = v
    · rw [e,unroll_mid]; exact sub_nonneg.mpr z.property.1
    · rw [unroll_side e]; exact mul_nonneg (norm_nonneg _) (bump_mem h.inj w _).1
  · rw [hj] at hw
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hw
    rw [unroll_side hw.1,o w hw.2.1 hw.2.2,mul_zero]
  · rw [hj,h.three_sum hi,unroll_mid,unroll_side (h.away i hi.le),unroll_side (h.away _ hi),p,q]
    ring

/-- A point whose weights are those of place `s` at distance `r`. -/
lemma Wedge.aimed (h : Wedge T.labels v K x) {y : X} {i : ℕ} (hi : i < K) {j : I}
    (hj : T.labels j = {v,x i,x (i+1)}) (hy : y ∈ tile T j) (r : 0 < 1-coordinate T y v) :
    unroll v K x (aim K (1-coordinate T y v) (i+coordinate T y (x (i+1))/(1-coordinate T y v)))
      = coordinate T y := by
  have tot := coordinate_total T hy
  rw [hj,h.three_sum hi] at tot
  have p1 := coordinate_nonneg T y (x i)
  have p2 := coordinate_nonneg T y (x (i+1))
  set r0 := 1-coordinate T y v with hr
  set t := coordinate T y (x (i+1))/r0 with ht
  have t0 : 0 ≤ t := div_nonneg p2 r.le
  have t1 : t ≤ 1 := (div_le_one r).mpr (by linarith)
  have mt : r0*t = coordinate T y (x (i+1)) := mul_div_cancel₀ _ r.ne'
  have iK : (i:ℝ)+1 ≤ K := by exact_mod_cast hi
  have sw := aim_sweep h.pos r (by positivity : 0 ≤ (i:ℝ)+t) (by linarith : (i:ℝ)+t ≤ K)
  obtain ⟨p,q,o⟩ := bump_low h.inj hi (by linarith : (i:ℝ) ≤ i+t) (by linarith)
  funext w
  by_cases e : w = v
  · rw [e,unroll_mid,aim_norm r.le]; linarith
  rw [unroll_side e,sw,aim_norm r.le]
  by_cases e1 : w = x i
  · rw [e1,p]; linear_combination -mt - tot + hr
  by_cases e2 : w = x (i+1)
  · rw [e2,q]; linear_combination mt
  rw [o w e1 e2,mul_zero]
  exact (coordinate_off T hy (by rw [hj]; simp [e,e1,e2])).symm

lemma Wedge.finite (h : Wedge T.labels v K x) : (incident T.labels v).Finite := by
  have : Nonempty I := ⟨(h.here 0 h.pos).choose⟩
  choose! j hj using h.here
  refine ((Finset.range K).finite_toSet.image j).subset fun i hi => ?_
  obtain ⟨k,hk,e⟩ := h.all i hi
  exact ⟨k,Finset.mem_coe.mpr (Finset.mem_range.mpr hk),T.unique ((hj k hk).trans e.symm)⟩

include T in
lemma hausdorff : T2Space X :=
  T2Space.of_injective_continuous (f := fun (y : X) w => coordinate T y w) (fun _ _ e => coordinate_inj T e)
    (continuous_pi fun w => coordinate_cont T w)

/-- The open star of a boundary vertex is a half-disc whose straight side is made of the points on
exposed edges. -/
theorem Wedge.disc (h : Wedge T.labels v K x) : ∃ g : HalfDisc → X, IsEmbedding g ∧
    g '' {z | ‖z.val‖ < 1} = {y | 0 < coordinate T y v} ∧
    ∀ z, ‖z.val‖ < 1 → (z.val.im = 0 ↔ OnRim T (g z)) := by
  obtain ⟨g,cont,hg⟩ := lift_weights T (h.finite T) (fun z : HalfDisc => unroll v K x z.val)
    ((unroll_cont h.inj).comp continuous_subtype_val) (h.fits T)
  have inj : Injective g := fun z w e => Subtype.ext
    (h.unroll_inj z.property.2 w.property.2 (by rw [← hg z,← hg w,e]))
  have mid (z) : coordinate T (g z) v = 1-‖z.val‖ := by rw [hg,unroll_mid]
  have := hausdorff T
  have emb := (cont.isClosedEmbedding inj).isEmbedding
  have lift {i : ℕ} (hi : i < K) {j : I} (hj : T.labels j = {v,x i,x (i+1)}) {y : X} (hy : y ∈ tile T j)
      (r : 0 < 1-coordinate T y v) : ∃ z, g z = y ∧
        z.val = aim K (1-coordinate T y v) (i+coordinate T y (x (i+1))/(1-coordinate T y v)) := by
    have tot := coordinate_total T hy
    rw [hj,h.three_sum hi] at tot
    have p1 := coordinate_nonneg T y (x i)
    have p2 := coordinate_nonneg T y (x (i+1))
    have t0 := div_nonneg p2 r.le
    have t1 : coordinate T y (x (i+1))/(1-coordinate T y v) ≤ 1 := (div_le_one r).mpr (by linarith)
    have iK : (i:ℝ)+1 ≤ K := by exact_mod_cast hi
    refine ⟨⟨aim K (1-coordinate T y v) (i+coordinate T y (x (i+1))/(1-coordinate T y v)),?_,
      aim_high h.pos r.le (by positivity) (by linarith)⟩,coordinate_inj T ?_,rfl⟩
    · rw [aim_norm r.le]; linarith [coordinate_nonneg T y v]
    · rw [hg]; exact h.aimed T hi hj hy r
  have tip {y : X} (e : coordinate T y v = 1) : g ⟨0,by simp⟩ = y := by
    obtain ⟨j,hj,hy⟩ := in_tile T (show 0 < coordinate T y v by rw [e]; exact one_pos)
    obtain ⟨i,hi,hl⟩ := h.all j hj
    have tot := coordinate_total T hy
    rw [hl,h.three_sum hi,e] at tot
    have p1 := coordinate_nonneg T y (x i)
    have p2 := coordinate_nonneg T y (x (i+1))
    apply coordinate_inj T
    funext w
    rw [hg]
    by_cases q : w = v
    · rw [q,unroll_mid,e,norm_zero,sub_zero]
    rw [unroll_side q]
    refine (mul_eq_zero_of_left norm_zero _).trans ?_
    by_cases q1 : w = x i
    · rw [q1]; linarith
    by_cases q2 : w = x (i+1)
    · rw [q2]; linarith
    exact (coordinate_off T hy (by rw [hl]; simp [q,q1,q2])).symm
  refine ⟨g,emb,?_,fun z hz => ⟨fun flat => ?_,fun ⟨e,he,off⟩ => ?_⟩⟩
  · apply Subset.antisymm
    · rintro _ ⟨z,hz,rfl⟩
      change 0 < coordinate T (g z) v
      rw [mid]; exact sub_pos.mpr hz
    · intro y hy
      have hy : 0 < coordinate T y v := hy
      obtain ⟨j,hj,ht⟩ := in_tile T hy
      obtain ⟨i,hi,hl⟩ := h.all j hj
      have le : coordinate T y v ≤ 1 := by
        have tot := coordinate_total T ht
        rw [hl,h.three_sum hi] at tot
        linarith [coordinate_nonneg T y (x i),coordinate_nonneg T y (x (i+1))]
      have : ∃ z, g z = y := by
        rcases le.lt_or_eq with lt | e
        · obtain ⟨z,hz,-⟩ := lift hi hl ht (by linarith)
          exact ⟨z,hz⟩
        · exact ⟨_,tip e⟩
      obtain ⟨z,rfl⟩ := this
      rw [mid] at hy
      exact ⟨z,sub_pos.mp hy,rfl⟩
  · rcases sweep_flat (K := K) flat with e | e | e
    · refine ⟨{v,x 0},(h.rims _ (by simp)).mpr (.inl rfl),fun w hw => ?_⟩
      simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hw
      rw [hg,unroll_side hw.1,e,norm_zero,zero_mul]
    · refine ⟨{v,x 0},(h.rims _ (by simp)).mpr (.inl rfl),fun w hw => ?_⟩
      simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hw
      obtain ⟨-,b,o⟩ := bump_low h.inj h.pos (s := 0) (by simp) (by simp)
      rw [hg,unroll_side hw.1,e]
      by_cases q : w = x (0+1)
      · rw [q,b]; simp
      · rw [o w hw.2 q,mul_zero]
    · refine ⟨{v,x K},(h.rims _ (by simp)).mpr (.inr rfl),fun w hw => ?_⟩
      simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hw
      obtain ⟨k,rfl⟩ : ∃ k, K = k+1 := ⟨K-1,by have := h.pos; omega⟩
      obtain ⟨b,-,o⟩ := bump_low h.inj (Nat.lt_succ_self k) (s := (k+1:ℕ)) (by push_cast; linarith)
        (by push_cast; linarith)
      rw [hg,unroll_side hw.1,e]
      by_cases q : w = x k
      · rw [q,b]; push_cast; ring
      · rw [o w q hw.2,mul_zero]
  · have cv : 0 < coordinate T (g z) v := by rw [mid]; exact sub_pos.mpr hz
    have hv : v ∈ e := by by_contra hv; exact cv.ne' (off v hv)
    by_cases z0 : z.val = 0
    · rw [z0]; rfl
    have r : 0 < 1-coordinate T (g z) v := by
      rw [mid,sub_sub_cancel]; exact norm_pos_iff.mpr z0
    rcases (h.rims e hv).mp he with rfl | rfl
    · obtain ⟨j,hj⟩ := h.here 0 h.pos
      have hy : g z ∈ tile T j := tile_of_support T fun w hw => off w fun q => hw (by
        rw [hj]; simp only [Finset.mem_insert,Finset.mem_singleton] at q ⊢; tauto)
      obtain ⟨z',ez,ev⟩ := lift h.pos hj hy r
      have c0 : coordinate T (g z) (x (0+1)) = 0 := off _ (by
        simp only [Finset.mem_insert,Finset.mem_singleton,not_or]
        exact ⟨h.away 1 h.pos,fun q => by have := h.inj 1 h.pos 0 (by omega) q; omega⟩)
      rw [← inj ez,ev,c0,zero_div,add_zero,Nat.cast_zero]
      exact (aim_flat h.pos _).1
    · obtain ⟨k,hk⟩ : ∃ k, K = k+1 := ⟨K-1,by have := h.pos; omega⟩
      have kK : k < K := by omega
      obtain ⟨j,hj⟩ := h.here k kK
      have hy : g z ∈ tile T j := tile_of_support T fun w hw => off w fun q => hw (by
        rw [hj,← hk]; simp only [Finset.mem_insert,Finset.mem_singleton] at q ⊢; tauto)
      obtain ⟨z',ez,ev⟩ := lift kK hj hy r
      have tot := coordinate_total T hy
      have c0 : coordinate T (g z) (x k) = 0 := off _ (by
        simp only [Finset.mem_insert,Finset.mem_singleton,not_or]
        exact ⟨h.away k kK.le,fun q => by have := h.inj k kK.le K le_rfl q; omega⟩)
      rw [hj,h.three_sum kK,c0,zero_add] at tot
      have c1 : coordinate T (g z) (x (k+1))/(1-coordinate T (g z) v) = 1 := by
        rw [div_eq_one_iff_eq r.ne']; linarith
      have cast : (k:ℝ)+1 = (K:ℕ) := by rw [hk]; push_cast; rfl
      rw [← inj ez,ev,c1,cast]
      exact (aim_flat h.pos _).2

end
end Kinsey.TopologyOfSurfaces.Chapter04
