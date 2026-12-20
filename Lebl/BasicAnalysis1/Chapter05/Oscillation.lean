import Lebl.BasicAnalysis1.Chapter05.Symmetry

noncomputable section
namespace Lebl.BasicAnalysis1.Chapter05
open Real Set Filter
open scoped Topology
variable {f g : ℝ → ℝ} {a b c : ℝ}

theorem RI.sq (h : RI f a b) : RI (fun x => (f x)^2) a b := by
  let g := fun x => (f x)^2
  obtain ⟨M,m,t⟩ := absoluteBound h.2.1
  have k : Bd g a b := ⟨0,M^2,fun x hx => ⟨sq_nonneg _,by
    unfold g; nlinarith [sq_abs (f x),t x hx,abs_nonneg (f x)]⟩⟩
  refine integrableOfSmallGaps k fun ε i => ?_
  obtain ⟨δ,j,u⟩ := smallProduct (2*M) i
  obtain ⟨p,v,_⟩ := p197_l63 h h j
  have l : p.U g - p.L g ≤ 2*M*(p.U f-p.L f) := by
    rw [(p182_l03 p (f := g)).2,(p182_l03 p (f := f)).2]
    have z (p : Part a b) (w : ℝ → ℝ → ℝ) :
        2*M*p.sum w = p.sum (fun x y => 2*M*w x y) := by
      clear * - p M w
      induction p with
      | point => simp [Part.sum]
      | cell => simp [Part.sum,mul_assoc]
      | join p q l r => simp [Part.sum,mul_add,l,r]
    rw [z]
    apply Part.mono; apply Part.test
    intro x y l e r
    apply oscillation e.le (k.sub l r)
    intro s hs v hv
    have w := (h.2.1.sub l r).localBounds
    have q := Icc_subset_Icc l r
    have d : |f s-f v| ≤ hi f x y-lo f x y := by
      rw [abs_le]; constructor <;> linarith [(w s hs).1,(w s hs).2,(w v hv).1,(w v hv).2]
    unfold g
    rw [sq_sub_sq]
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul ((abs_add_le _ _).trans (by linarith [t _ (q hs),t _ (q hv)]))
      d (abs_nonneg _) (by positivity)
  exact ⟨p,l.trans_lt ((mul_lt_mul_of_pos_left (by linarith : p.U f-p.L f < δ)
    (by positivity : 0 < 2*M)).trans u)⟩

theorem RI.mul (h : RI f a b) (k : RI g a b) : RI (fun x => f x*g x) a b := by
  have t := ((((exercise_5_2_2 h k).1.sq.sub (h.sub k).1.sq).1).scale (1/4)).1
  exact (p188_l43 t (g := fun x => f x*g x) fun _ _ => by ring).1

def wave (n : ℕ) (x : ℝ) := sin (n*x)

theorem waveArea (n : ℕ) (i : 0 < n) (a b : ℝ) :
    area (wave n) a b = (-cos (n*b)+cos (n*a))/n := by
  have h : (n:ℝ) ≠ 0 := by positivity
  rw [everywhere (F := fun t => -cos (n*t)/(n:ℝ)) (by unfold wave; fun_prop) ?_]
  · ring
  intro t
  convert! (((hasDerivAt_id' t).const_mul (n:ℝ)).cos.neg.div_const n) using 1
  unfold wave; field_simp <;> ring

theorem waveEstimate (p : Part a b) (h : RI f a b) :
    ∃ C : ℝ, ∀ n : ℕ, 0 < n →
    |area (fun t => f t*wave n t) a b| ≤ p.U f - p.L f + C/n := by
  induction p with
  | point x => exact ⟨0,fun n _ => by simp [Part.L,Part.U,Part.sum,(point _ _).2]⟩
  | @cell x y e =>
    let m := lo f x y
    let M := hi f x y
    refine ⟨|m| * 2,fun n hn => ?_⟩
    have k := lemma_5_2_7 e.le (f := wave n) (by unfold wave; fun_prop)
    have u := (h.mul k).sub (k.scale m).1
    have j := p185_l74 u.1 (M := M-m) (by
      intro t ht
      rw [← sub_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr (h.2.1.localBounds t ht).1)]
      exact (mul_le_of_le_one_right (sub_nonneg.mpr (h.2.1.localBounds t ht).1)
        (abs_sin_le_one _)).trans (by exact sub_le_sub (h.2.1.localBounds t ht).2 le_rfl))
    rw [u.2] at j
    have r : |area (fun t => m*wave n t) x y| ≤ |m| * 2/n := by
      rw [(k.scale m).2,waveArea n hn,abs_mul,abs_div,Nat.abs_cast,← mul_div_assoc]
      have v : |-cos (n*y)+cos (n*x)| ≤ 2 := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_neg]; linarith [abs_cos_le_one (n*y),abs_cos_le_one (n*x)]
      gcongr
    change _ ≤ M*(y-x)-m*(y-x)+_
    rw [abs_le]
    constructor <;> linarith [(abs_le.mp j).1,(abs_le.mp j).2,(abs_le.mp r).1,(abs_le.mp r).2]
  | @join x y z p q l r =>
    obtain ⟨u,v⟩ := (proposition_5_2_2 p.le q.le).1.mp h
    obtain ⟨C,k⟩ := l u
    obtain ⟨D,m⟩ := r v
    refine ⟨C+D,fun n hn => ?_⟩
    rw [(proposition_5_2_2 p.le q.le).2 (h.mul (lemma_5_2_7 h.1 (by unfold wave; fun_prop)))]
    apply (abs_add_le _ _).trans
    simp only [Part.L,Part.U,Part.sum,add_div] at *
    linarith [k n hn,m n hn]

theorem exercise_5_2_18 (e : a ≤ b) (h : ContinuousOn f (Icc a b)) :
    Tendsto (fun n : ℕ => area (fun t => f t*sin (n*t)) a b) atTop (𝓝 0) := by
  have k := lemma_5_2_7 e h
  refine Metric.tendsto_nhds.mpr fun ε i => ?_
  obtain ⟨p,u,_⟩ := p197_l63 k k i
  obtain ⟨C,w⟩ := waveEstimate p k
  filter_upwards [eventually_gt_atTop (0:ℕ),
    (tendsto_const_div_atTop_nhds_zero_nat C).eventually (gt_mem_nhds (half_pos i))] with n hn j
  rw [Real.dist_eq,sub_zero]
  exact (w n hn).trans_lt (by linarith)
abbrev OscillatoryIntegralDecay := @exercise_5_2_18

theorem exercise_5_3_12_a (h : MonotoneOn f (Icc a b)) (i : c ∈ Ioo a b)
    (n : ¬ ContinuousWithinAt f (Icc a b) c) :
    ¬ DifferentiableWithinAt ℝ (area f a) (Icc a b) c := by
  intro k
  let d := derivWithin (area f a) (Icc a b) c
  have t := (Chapter04.definition_4_1_1.mp k.hasDerivWithinAt)
  have m := exercise_5_2_14_a (i.1.trans i.2).le h
  have c' := Ioo_subset_Icc_self i
  apply n
  refine Metric.continuousWithinAt_iff.mpr fun ε l => ?_
  obtain ⟨δ,u,j⟩ := Metric.mem_nhdsWithin_iff.mp (Metric.tendsto_nhds.mp t _
    (show 0 < ε/8 by positivity))
  obtain ⟨r,p,v⟩ := exists_between (show 0 < min δ (min (c-a) (b-c)) from
    lt_min u (lt_min (by linarith [i.1]) (by linarith [i.2])))
  obtain ⟨s,v'⟩ := lt_min_iff.mp v
  obtain ⟨y,z⟩ := lt_min_iff.mp v'
  have q {x : ℝ} (hx : x ∈ Icc a b) (w : x ≠ c) (t : |x-c| < δ) :
      |area f a x-area f a c-d*(x-c)| < ε/8 * |x-c| := by
    have g := j (show x ∈ Metric.ball c δ ∩ (Icc a b \ {c}) from
      ⟨by rwa [Metric.mem_ball,Real.dist_eq],hx,w⟩)
    change dist ((area f a x-area f a c)/(x-c)) d < ε/8 at g
    rw [Real.dist_eq,show (area f a x-area f a c)/(x-c)-d =
      (area f a x-area f a c-d*(x-c))/(x-c) by field_simp [sub_ne_zero.mpr w],abs_div,div_lt_iff₀
      (abs_pos.mpr (sub_ne_zero.mpr w))] at g
    exact g
  have l₁ : c-r ∈ Icc a b := ⟨by linarith,by linarith [i.2]⟩
  have l₂ : c-r/2 ∈ Icc a b := ⟨by linarith,by linarith [i.2]⟩
  have r₁ : c+r/2 ∈ Icc a b := ⟨by linarith [i.1],by linarith⟩
  have r₂ : c+r ∈ Icc a b := ⟨by linarith [i.1],by linarith⟩
  have q₁ := q l₁ (by linarith) (by rw [abs_lt]; constructor <;> linarith)
  have q₂ := q l₂ (by linarith) (by rw [abs_lt]; constructor <;> linarith)
  have q₃ := q r₁ (by linarith) (by rw [abs_lt]; constructor <;> linarith)
  have q₄ := q r₂ (by linarith) (by rw [abs_lt]; constructor <;> linarith)
  rw [abs_of_neg (show c-r-c < 0 by linarith),abs_lt] at q₁
  rw [abs_of_neg (show c-r/2-c < 0 by linarith),abs_lt] at q₂
  rw [abs_of_pos (show 0 < c+r/2-c by linarith),abs_lt] at q₃
  rw [abs_of_pos (show 0 < c+r-c by linarith),abs_lt] at q₄
  have near (x : ℝ) (hx : x ∈ Icc a b) (w : |x-c| < r/2) : |f x-d| < ε/2 := by
    have u := (proposition_5_1_10 (corollary_5_2_3 m l₁.1 (by linarith : c-r ≤ c-r/2) l₂.2)
      (m := f (c-r)) (M := f x) fun z hz =>
        ⟨h l₁ (Icc_subset_Icc l₁.1 l₂.2 hz) hz.1,
         h (Icc_subset_Icc l₁.1 l₂.2 hz) hx (by linarith [hz.2,(abs_lt.mp w).1])⟩).2
    have v := (proposition_5_1_10 (corollary_5_2_3 m r₁.1 (by linarith : c+r/2 ≤ c+r) r₂.2)
      (m := f x) (M := f (c+r)) fun z hz =>
        ⟨h hx (Icc_subset_Icc r₁.1 r₂.2 hz) (by linarith [hz.1,(abs_lt.mp w).2]),
         h (Icc_subset_Icc r₁.1 r₂.2 hz) r₂ hz.2⟩).1
    rw [m.diff l₁ l₂] at u
    rw [m.diff r₁ r₂] at v
    rw [abs_lt]
    constructor <;> apply lt_of_mul_lt_mul_right _ p.le <;>
      nlinarith [q₁.2,q₂.1,q₃.2,q₄.1,mul_pos l p]
  refine ⟨r/2,half_pos p,fun x hx w => ?_⟩
  rw [Real.dist_eq] at w ⊢
  have k := near c c' (by simpa using half_pos p)
  rw [abs_lt]
  constructor <;> linarith [(abs_lt.mp (near x hx w)).1,(abs_lt.mp (near x hx w)).2,
    (abs_lt.mp k).1,(abs_lt.mp k).2]
abbrev MonotoneJumpPreventsDerivative := @exercise_5_3_12_a

theorem exercise_5_3_12_b :
    ∃ F : ℝ → ℝ, ContinuousOn F (Icc 0 1) ∧
      ∀ x ∈ Icc (0:ℝ) 1, x ∈ Chapter03.rationals → ¬ DifferentiableWithinAt ℝ F (Icc 0 1) x := by
  obtain ⟨g,h,j,_⟩ := Chapter03.exercise_3_6_11
  have u := exercise_5_2_14_a zero_le_one h
  obtain ⟨K,k,w⟩ := p202_l16 u (left_mem_Icc.mpr zero_le_one)
  let r := fun x : ℝ => √(x*(1-x))
  let F := fun x => area g 0 x+r x
  refine ⟨F,((theorem_5_3_3 u).1.add (by unfold r; fun_prop)),fun x hx q d => ?_⟩
  by_cases i : x ∈ Ioo (0:ℝ) 1
  · have t : DifferentiableAt ℝ r x :=
      (differentiableAt_id.mul ((differentiableAt_const (1:ℝ)).sub differentiableAt_id)).sqrt
        (mul_pos i.1 (sub_pos.mpr i.2)).ne'
    apply exercise_5_3_12_a h i (j x hx q)
    simpa [F,Pi.sub_def] using! d.sub t.differentiableWithinAt
  have e : x = 0 ∨ x = 1 := by
    simp only [mem_Icc,mem_Ioo] at hx i; grind
  let D := derivWithin F (Icc 0 1) x
  let C := |D|+1+K
  have cp : 0 < C := by unfold C; positivity
  obtain ⟨δ,p,m⟩ := Metric.mem_nhdsWithin_iff.mp
    (Metric.tendsto_nhds.mp (Chapter04.definition_4_1_1.mp d.hasDerivWithinAt) _ one_pos)
  obtain ⟨s,l,b⟩ := exists_between (show 0 < min δ (1/(1+C^2)) from lt_min p (by positivity))
  have v := (lt_div_iff₀ (by positivity : 0 < 1+C^2)).mp (lt_min_iff.mp b).2
  have z : s < 1 := by nlinarith [mul_nonneg l.le (sq_nonneg C)]
  have t : ∃ y ∈ Icc (0:ℝ) 1, |y-x| = s ∧ y*(1-y) = s*(1-s) := by
    rcases e with rfl|rfl
    · exact ⟨s,⟨l.le,z.le⟩,by simp [abs_of_pos l],rfl⟩
    exact ⟨1-s,⟨by linarith,by linarith⟩,by rw [abs_of_neg (by linarith)]; ring,by ring⟩
  obtain ⟨y,hy,o,y'⟩ := t
  have ne : y ≠ x := by intro j; rw [j,sub_self,abs_zero] at o; linarith
  have a := m (show y ∈ Metric.ball x δ ∩ (Icc 0 1 \ {x}) from
    ⟨by rw [Metric.mem_ball,Real.dist_eq,o]; exact (lt_min_iff.mp b).1,hy,ne⟩)
  change dist ((F y-F x)/(y-x)) D < 1 at a
  rw [Real.dist_eq,abs_lt] at a
  have j' : |(F y-F x)/(y-x)| < |D|+1 := by
    rw [abs_lt]; constructor <;> linarith [a.1,a.2,le_abs_self D,neg_le_abs D]
  rw [abs_div,o,div_lt_iff₀ l] at j'
  have yb := w y hy x hx
  rw [o] at yb
  have rx : r x = 0 := by rcases e with rfl|rfl <;> simp [r]
  unfold F at j'
  rw [rx] at j'
  have s' : r y < C*s := by
    unfold C; linarith [(abs_lt.mp j').2,(abs_le.mp yb).1]
  have r' : r y ^ 2 = s*(1-s) := by unfold r; rw [y',sq_sqrt (by nlinarith)]
  nlinarith [mul_lt_mul_of_pos_left v l,show 0 ≤ r y from sqrt_nonneg _,
    mul_pos (sub_pos.mpr s') (show 0 < C*s+r y from add_pos_of_pos_of_nonneg
      (mul_pos cp l) (sqrt_nonneg _))]
abbrev DenseRationalCornersIncludingEndpoints := exercise_5_3_12_b

end Lebl.BasicAnalysis1.Chapter05
