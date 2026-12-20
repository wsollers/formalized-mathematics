import Lebl.GuideToCultivatingComplexAnalysis.Chapter04.Polygon

noncomputable section
namespace Lebl.GuideToCultivatingComplexAnalysis.Chapter04
open Complex Set Metric Filter Chapter03
open scoped Topology

variable {a b l m r ε : ℝ} {x y : ℂ} {γ η : ℝ → ℂ} {U : Set ℂ}

def RegularSlice (U : Set ℂ) (g : C(Icc a b,ℂ)) :=
  ∃ γ, ClosedPath γ a b ∧ MapsTo γ (Icc a b) U ∧ ∀ t : Icc a b, γ t = g t

private def band (x y : ℂ) (l r t : ℝ) :=
  Edge x y (max 0 (min 1 ((t-l)/(r-l))))

private lemma band_mem (x y : ℂ) (l r t : ℝ) : band x y l r t ∈ segment ℝ x y :=
  edgeMem ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩

private lemma band_left (x y : ℂ) (l r : ℝ) : band x y l r l = x := by
  simp [band,Edge,definition_3_1_12]

private lemma band_right (x y : ℂ) (l r : ℝ) (h : l = r → x = y) : band x y l r r = y := by
  by_cases e : l = r
  · subst r; rw [band_left]; exact h rfl
  simp [band,Edge,definition_3_1_12,sub_ne_zero.mpr (Ne.symm e)]

private lemma band_path (n : x ≠ y) (d : l < r) : RegularPath (band x y l r) l r := by
  let u := fun t : ℝ => (t-l)/(r-l)
  have v := sub_pos.mpr d
  have k : RegularPath (Edge x y ∘ u) l r :=
    .arc d (fun _ => (1/(r-l):ℝ) • (y-x))
      (by unfold Edge definition_3_1_12 u; fun_prop) continuousOn_const
      (fun t _ => (edgeD x y (u t)).scomp t (((hasDerivAt_id' t).sub_const l).div_const _))
      (fun _ _ _ => smul_ne_zero (one_div_ne_zero v.ne') (sub_ne_zero.mpr n.symm))
  apply Pieces.congr k
  intro t ht
  have g : 0 ≤ u t := div_nonneg (sub_nonneg.mpr ht.1) v.le
  have j : u t ≤ 1 := (div_le_one v).mpr (sub_le_sub_right ht.2 l)
  change Edge x y (u t) = Edge x y (max 0 (min 1 (u t)))
  rw [min_eq_right j,max_eq_right g]

private lemma band_cont {T : Type*} [TopologicalSpace T] {X Y : T → ℂ} {L R t : T → ℝ}
    (i : Continuous X) (j : Continuous Y) (u : Continuous L) (v : Continuous R)
    (c : Continuous t) (e : ∀ s, L s = R s → X s = Y s) :
    Continuous (fun s => band (X s) (Y s) (L s) (R s) (t s)) := by
  apply continuous_iff_continuousAt.mpr
  intro s
  by_cases h : L s = R s
  · rw [ContinuousAt,tendsto_iff_dist_tendsto_zero]
    have b : band (X s) (Y s) (L s) (R s) (t s) = X s := by
      rw [← e s h]
      unfold band Edge definition_3_1_12
      ring
    rw [b]
    have A : Tendsto (fun w => dist (Y w) (X w) + dist (X w) (X s)) (𝓝 s) (𝓝 0) := by
      simpa [e s h] using ((j.continuousAt (x := s)).dist i.continuousAt).add
        (i.continuousAt.dist (continuousAt_const (y := X s)))
    apply squeeze_zero (fun _ => dist_nonneg) _ A
    intro w
    have k := (convex_closedBall (X w) (dist (Y w) (X w))).segment_subset
      (mem_closedBall_self dist_nonneg) (mem_closedBall.mpr le_rfl)
      (band_mem (X w) (Y w) (L w) (R w) (t w))
    exact (dist_triangle _ (X w) _).trans (add_le_add (mem_closedBall.mp k) le_rfl)
  have q : ContinuousAt (fun w => (t w-L w)/(R w-L w)) s :=
    (c.continuousAt.sub u.continuousAt).div (v.continuousAt.sub u.continuousAt)
      (sub_ne_zero.mpr (Ne.symm h))
  unfold band Edge definition_3_1_12
  fun_prop

private def bend (x y : ℂ) (d : ℝ) := x + ((dist x y + d : ℝ) : ℂ)

private lemma bend_dist (x y : ℂ) {d : ℝ} (h : 0 ≤ d) :
    dist (bend x y d) x = dist x y + d := by
  rw [bend,dist_eq_norm,add_sub_cancel_left,norm_real,Real.norm_eq_abs,
    abs_of_nonneg (add_nonneg dist_nonneg h)]

-- Sweep a short two-segment bridge from left to right. Even when its two
-- ends coincide the bend keeps both velocities nonzero at interior times.
private def sweep (γ η : ℝ → ℂ) (l m r : ℝ) :=
  let w := bend (η l) (γ r) (m-l)
  splice η (splice (band (η l) w l m) (splice (band w (γ r) m r) γ r) m) l

private lemma sweep_regular (f : RegularPath γ a b) (g : RegularPath η a b)
    (u : a < l) (i : l < m) (j : m < r) (v : r < b) :
    RegularPath (sweep γ η l m r) a b := by
  let w := bend (η l) (γ r) (m-l)
  have t : dist (η l) (γ r) < dist w (η l) := by
    rw [show dist w (η l) = _ from bend_dist _ _ (sub_nonneg.mpr i.le)]
    linarith
  have h : η l ≠ w := by rintro e; rw [← e,dist_self] at t; exact dist_nonneg.not_gt t
  have k : w ≠ γ r := by rintro e; rw [e,dist_comm] at t; exact lt_irrefl _ t
  have D := (exercise_3_1_11 (band_path k j) (Pieces.sub f (u.trans (i.trans j)).le v le_rfl)
    (band_right _ _ _ _ (fun z => (j.ne z).elim))).1
  have E := (exercise_3_1_11 (band_path h i) D (by
    rw [band_right _ _ _ _ (fun z => (i.ne z).elim),splice,if_pos j.le,band_left])).1
  exact (exercise_3_1_11 (Pieces.sub g le_rfl u (i.trans (j.trans v)).le) E
    (by rw [splice,if_pos i.le,band_left])).1

private lemma sweep_inside (k : ∀ t ∈ Icc a b, closedBall (γ t) (5*ε) ⊆ U)
    (q : ∀ t ∈ Icc a b, dist (η t) (γ t) < ε)
    (u : l ∈ Icc a b) (i : l ≤ m) (j : m-l < ε) (v : dist (γ r) (γ l) < ε) :
    MapsTo (sweep γ η l m r) (Icc a b) U := by
  have h := q l u
  have d := dist_nonneg.trans_lt h
  let w := bend (η l) (γ r) (m-l)
  have W : w ∈ closedBall (γ l) (5*ε) := by
    rw [mem_closedBall]
    have e : dist w (η l) = _ := bend_dist _ _ (sub_nonneg.mpr i)
    linarith [dist_triangle w (η l) (γ l),dist_triangle_right (η l) (γ r) (γ l)]
  have X : η l ∈ closedBall (γ l) (5*ε) := mem_closedBall.mpr (by linarith)
  have Y : γ r ∈ closedBall (γ l) (5*ε) := mem_closedBall.mpr (by linarith)
  intro t ht
  simp only [sweep,splice]
  split
  · exact k _ ht (mem_closedBall.mpr (by linarith [q t ht]))
  split
  · exact k _ u ((convex_closedBall _ _).segment_subset X W (band_mem _ _ _ _ _))
  split
  · exact k _ u ((convex_closedBall _ _).segment_subset W Y (band_mem _ _ _ _ _))
  exact k _ ht (mem_closedBall_self (by linarith))

private lemma sweep_cont {L M R : unitInterval → ℝ}
    (f : ContinuousOn γ (Icc a b)) (g : ContinuousOn η (Icc a b))
    (u : Continuous L) (v : Continuous M) (w : Continuous R)
    (A : ∀ s, L s ∈ Icc a b) (B : ∀ s, R s ∈ Icc a b)
    (D : ∀ s, L s ≤ M s ∧ M s ≤ R s)
    (E : ∀ s, L s = M s ∨ M s = R s → L s = M s ∧ η (L s) = γ (R s)) :
    Continuous (fun x : unitInterval × Icc a b => sweep γ η (L x.1) (M x.1) (R x.1) x.2) := by
  let W := fun s => bend (η (L s)) (γ (R s)) (M s-L s)
  have X : Continuous (fun s => η (L s)) := g.comp_continuous u A
  have Y : Continuous (fun s => γ (R s)) := f.comp_continuous w B
  have Z : Continuous W := X.add (continuous_ofReal.comp ((X.dist Y).add (v.sub u)))
  have a₁ (s) (e : L s = M s) : η (L s) = W s := by
    simp [W,bend,← e,(E s (.inl e)).2]
  have a₂ (s) (e : M s = R s) : W s = γ (R s) := by
    obtain ⟨h,t⟩ := E s (.inr e)
    simp [W,bend,t,← h]
  have T := continuous_subtype_val.comp
    (continuous_snd : Continuous (Prod.snd : unitInterval × Icc a b → _))
  have C := band_cont (X.comp continuous_fst) (Z.comp continuous_fst)
    (u.comp continuous_fst) (v.comp continuous_fst) T (fun x => a₁ x.1)
  have F := band_cont (Z.comp continuous_fst) (Y.comp continuous_fst)
    (v.comp continuous_fst) (w.comp continuous_fst) T (fun x => a₂ x.1)
  have G := Continuous.if_le F (f.comp_continuous T fun x => x.2.property)
    T (w.comp continuous_fst) (fun x e => by
      change (x.2:ℝ) = R x.1 at e
      simpa only [Function.comp_apply,e] using band_right _ _ _ _ (a₂ x.1))
  have H := Continuous.if_le C G T (v.comp continuous_fst) (fun x e => by
    change (x.2:ℝ) = M x.1 at e
    simp only [Function.comp_apply,e,if_pos (D x.1).2,band_left]
    exact band_right _ _ _ _ (a₁ x.1))
  exact Continuous.if_le (g.comp_continuous T fun x => x.2.property) H T (u.comp continuous_fst)
    (fun x e => by
      change (x.2:ℝ) = L x.1 at e
      simp only [Function.comp_apply,e,if_pos (D x.1).1,band_left]
      rw [splice,if_pos (D x.1).1,band_left])

private lemma basedSweep (f : ClosedPath γ a b) (g : ClosedPath η a b)
    (k : ∀ t ∈ Icc a b, closedBall (γ t) (5*ε) ⊆ U)
    (q : ∀ t ∈ Icc a b, dist (η t) (γ t) < ε) (base : η a = γ a) :
    ContinuousMap.HomotopicWith (onInterval (p052_l28 f.1)) (onInterval (p052_l28 g.1))
      (RegularSlice U) := by
  have ab := Pieces.lt f.1
  have e := dist_nonneg.trans_lt (q a (left_mem_Icc.mpr ab.le))
  obtain ⟨δ,d,h⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous (p052_l28 f.1)) ε e
  obtain ⟨w,p,j⟩ := exists_between (lt_min (sub_pos.mpr ab) (lt_min e (half_pos d)))
  obtain ⟨A,B,C⟩ := (show w < b-a ∧ w < ε ∧ w < δ/2 by simpa [lt_min_iff] using j)
  let M := fun s : unitInterval => a + (s:ℝ)*(b-a)
  let D := fun s : unitInterval => w*(s:ℝ)*(1-(s:ℝ))
  let L := fun s => M s - D s
  let R := fun s => M s + D s
  have tri (s : unitInterval) : s = 0 ∨ s = 1 ∨
      (a < L s ∧ L s < M s ∧ M s < R s ∧ R s < b) := by
    rcases s.property.1.eq_or_lt with i|i
    · exact .inl (Subtype.ext i.symm)
    rcases s.property.2.eq_or_lt with v|v
    · exact .inr (.inl (Subtype.ext v))
    have t := sub_pos.mpr v
    have z : 0 < D s := mul_pos (mul_pos p i) t
    have y := mul_lt_mul_of_pos_right A i
    have x := mul_lt_mul_of_pos_right A t
    right; right
    refine ⟨?_,sub_lt_self _ z,lt_add_of_pos_right _ z,?_⟩
    · unfold L M D
      nlinarith [mul_nonneg (mul_pos p i).le i.le]
    · unfold R M D
      nlinarith [mul_nonneg (mul_pos p t).le t.le]
  have bounds (s) : a ≤ L s ∧ L s ≤ M s ∧ M s ≤ R s ∧ R s ≤ b := by
    rcases tri s with rfl|rfl|⟨i,v,j,l⟩
    · simp [L,R,D,M,ab.le]
    · simp [L,R,D,M,ab.le,show a+(b-a) = b by ring]
    exact ⟨i.le,v.le,j.le,l.le⟩
  have left (s) : L s ∈ Icc a b :=
    ⟨(bounds s).1,(bounds s).2.1.trans ((bounds s).2.2.1.trans (bounds s).2.2.2)⟩
  have right (s) : R s ∈ Icc a b :=
    ⟨(bounds s).1.trans ((bounds s).2.1.trans (bounds s).2.2.1),(bounds s).2.2.2⟩
  have finish : η b = γ b := g.2.symm.trans (base.trans f.2)
  have seam (s) (E : L s = M s ∨ M s = R s) : L s = M s ∧ η (L s) = γ (R s) := by
    rcases tri s with rfl|rfl|⟨_,i,v,_⟩
    · simp [L,R,D,M,base]
    · simp [L,R,D,M,finish,show a+(b-a) = b by ring]
    exact (E.elim i.ne v.ne).elim
  let F := fun s => sweep γ η (L s) (M s) (R s)
  have start (t : ℝ) (ht : t ∈ Icc a b) : F 0 t = γ t := by
    rcases ht.1.eq_or_lt with rfl|u
    · simp [F,sweep,splice,L,R,M,D,base]
    · simp [F,sweep,splice,L,R,M,D,u.not_ge]
  have stop (t : ℝ) (ht : t ∈ Icc a b) : F 1 t = η t := by
    simp [F,sweep,splice,L,R,M,D,ht.2,show a+(b-a) = b by ring]
  refine ⟨{ toFun := fun x => F x.1 x.2
            continuous_toFun := sweep_cont (p052_l28 f.1) (p052_l28 g.1)
              (by unfold L M D; fun_prop) (by unfold M; fun_prop) (by unfold R M D; fun_prop)
              left right (fun s => ⟨(bounds s).2.1,(bounds s).2.2.1⟩) seam
            map_zero_left := fun t => start _ t.property
            map_one_left := fun t => stop _ t.property
            prop' := ?_ }⟩
  intro s
  have ds : D s ≤ w := by
    have u := mul_le_of_le_one_right p.le s.property.2
    exact (mul_le_of_le_one_right (mul_nonneg p.le s.property.1)
      (sub_le_self 1 s.property.1)).trans u
  have small : dist (γ (R s)) (γ (L s)) < ε := by
    apply h _ (right s) _ (left s)
    rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr ((bounds s).2.1.trans (bounds s).2.2.1))]
    unfold R L; linarith
  refine ⟨F s,?_,sweep_inside k q (left s) (bounds s).2.1 (by unfold L; linarith) small,
    fun _ => rfl⟩
  rcases tri s with rfl|rfl|⟨i,v,t,z⟩
  · exact ⟨Pieces.congr f.1 (fun _ ht => (start _ ht).symm),by
      rw [start _ (left_mem_Icc.mpr ab.le),start _ (right_mem_Icc.mpr ab.le),f.2]⟩
  · exact ⟨Pieces.congr g.1 (fun _ ht => (stop _ ht).symm),by
      rw [stop _ (left_mem_Icc.mpr ab.le),stop _ (right_mem_Icc.mpr ab.le),g.2]⟩
  exact ⟨sweep_regular f.1 g.1 i v t z,by
    simp only [F,sweep,splice,if_pos i.le,if_neg (v.trans (t.trans z)).not_ge,
      if_neg (t.trans z).not_ge,if_neg z.not_ge,base,f.2]⟩

private lemma addOffset (h : Pieces true η a b) (c : ℂ) :
    Pieces true (fun t => η t + c) a b := by
  induction h with
  | arc l v u w D n =>
    exact .arc l v (u.add continuousOn_const) w (fun t ht => (D _ ht).add_const c) n
  | join _ _ x y => exact x.join y

lemma closeRegularLoops (f : ClosedPath γ a b) (g : ClosedPath η a b)
    (k : ∀ t ∈ Icc a b, closedBall (γ t) (10*ε) ⊆ U)
    (q : ∀ t ∈ Icc a b, dist (η t) (γ t) < ε) :
    ContinuousMap.HomotopicWith (onInterval (p052_l28 f.1)) (onInterval (p052_l28 g.1))
      (RegularSlice U) := by
  let c := γ a - η a
  have i : ‖c‖ < ε := by
    unfold c
    rw [← dist_eq_norm,dist_comm]
    exact q a (left_mem_Icc.mpr (Pieces.lt f.1).le)
  let P := fun (s : ℝ) (t : ℝ) => η t + s • c
  have G (s) : ClosedPath (P s) a b :=
    ⟨addOffset g.1 _,by simp only [P,g.2]⟩
  have h (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) (t) (ht : t ∈ Icc a b) :
      dist (P s t) (γ t) < 2*ε := by
    have e : dist (P s t) (η t) ≤ ‖c‖ := by
      unfold P; rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg hs.1]
      exact mul_le_of_le_one_left (norm_nonneg _) hs.2
    linarith [dist_triangle (P s t) (η t) (γ t),q t ht]
  have S := basedSweep f (G 1) (U := U) (ε := 2*ε)
    (fun t ht => by rw [show 5*(2*ε) = 10*ε by ring]; exact k t ht)
    (h 1 (right_mem_Icc.mpr zero_le_one)) (by simp [P,c])
  refine ContinuousMap.HomotopicWith.trans S (ContinuousMap.HomotopicWith.symm ⟨{
    toFun := fun x => P x.1 x.2
    continuous_toFun := ((onInterval (p052_l28 g.1)).continuous.comp continuous_snd).add
      ((continuous_subtype_val.comp continuous_fst).smul continuous_const)
    map_zero_left := fun t => by simp [P,onInterval]
    map_one_left := fun _ => rfl
    prop' := fun s => ⟨_,G s,fun t ht => k _ ht (mem_closedBall.mpr
      ((h _ s.property t ht).le.trans (by linarith [norm_nonneg c]))),fun _ => rfl⟩ }⟩)

end Lebl.GuideToCultivatingComplexAnalysis.Chapter04
