import Kinsey.TopologyOfSurfaces.Chapter10.PolygonSides

/-!
The snowflake. One side is the limit of repeatedly replacing a unit edge by four
thirds. Each stage lies in a flat isosceles triangle over its edge; the four
smaller triangles meet only at consecutive corners, so the limit never crosses
itself.
-/
namespace Kinsey.TopologyOfSurfaces.Chapter10
open Set Metric Complex Topology Filter
open Chapter03 (Wrap)
noncomputable section
namespace Koch

def turn : ℂ := (1+Real.sqrt 3*Complex.I)/2

/-- Start of the `i`th third. -/
def start : Fin 4 → ℂ := ![0,1/3,1/3+turn/3,2/3]
/-- Direction of the `i`th third. -/
def step : Fin 4 → ℂ := ![1/3,turn/3,(1-turn)/3,1/3]

/-- Replace each edge of a path by four thirds. -/
def bend (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  1/3*f (4*x) + turn/3*f (4*x-1) + (1-turn)/3*f (4*x-2) + 1/3*f (4*x-3)

/-- A path from `0` to `1` which waits outside `[0,1]`. -/
def Ends (f : ℝ → ℂ) := (∀ x ≤ 0, f x = 0) ∧ ∀ x, 1 ≤ x → f x = 1

lemma bend_piece (x : ℝ) : ∃ i : Fin 4, (0 ≤ x → x ≤ 1 → 4*x-(i:ℕ) ∈ Icc (0:ℝ) 1) ∧
    ∀ f, Ends f → bend f x = start i + step i*f (4*x-(i:ℕ)) := by
  rcases le_total x (1/4) with a|a
  · refine ⟨0,fun _ _ => ⟨by simp; linarith,by simp; linarith⟩,fun f hf => ?_⟩
    rw [bend,hf.1 (4*x-1) (by linarith),hf.1 (4*x-2) (by linarith),hf.1 (4*x-3) (by linarith)]
    simp [start,step]
  rcases le_total x (1/2) with b|b
  · refine ⟨1,fun _ _ => ⟨by simp; linarith,by simp; linarith⟩,fun f hf => ?_⟩
    rw [bend,hf.2 (4*x) (by linarith),hf.1 (4*x-2) (by linarith),hf.1 (4*x-3) (by linarith)]
    simp [start,step]
  rcases le_total x (3/4) with c|c
  · refine ⟨2,fun _ _ => ⟨by simp; linarith,by simp; linarith⟩,fun f hf => ?_⟩
    rw [bend,hf.2 (4*x) (by linarith),hf.2 (4*x-1) (by linarith),hf.1 (4*x-3) (by linarith)]
    simp [start,step]
  · refine ⟨3,fun _ _ => ⟨by simp; linarith,by simp; linarith⟩,fun f hf => ?_⟩
    rw [bend,hf.2 (4*x) (by linarith),hf.2 (4*x-1) (by linarith),hf.2 (4*x-2) (by linarith)]
    simp [start,step]; ring

lemma bend_at {f : ℝ → ℂ} (hf : Ends f) (i : Fin 4) {y : ℝ} (hy : y ∈ Icc (0:ℝ) 1) :
    bend f (((i:ℕ)+y)/4) = start i + step i*f y := by
  obtain ⟨y0,y1⟩ := hy
  have e (k : ℝ) : 4*(((i:ℕ)+y)/4)-k = (i:ℕ)+y-k := by ring
  have e0 : 4*(((i:ℕ)+y)/4) = (i:ℕ)+y := by ring
  rw [bend,e,e,e,e0]
  fin_cases i
  · rw [hf.1 (_-1) (by simp; linarith),hf.1 (_-2) (by simp; linarith),hf.1 (_-3) (by simp; linarith)]
    simp [start,step]
  · rw [hf.2 _ (by simp; linarith),hf.1 (_-2) (by simp; linarith),hf.1 (_-3) (by simp; linarith)]
    simp [start,step]
  · rw [hf.2 _ (by simp; linarith),hf.2 (_-1) (by simp; linarith),hf.1 (_-3) (by simp; linarith)]
    simp [start,step]
  · rw [hf.2 _ (by simp; linarith),hf.2 (_-1) (by simp; linarith),hf.2 (_-2) (by simp; linarith)]
    simp [start,step]; ring

lemma bend_ends {f : ℝ → ℂ} (hf : Ends f) : Ends (bend f) := by
  constructor <;> intro x hx
  · rw [bend,hf.1 _ (by linarith),hf.1 _ (by linarith),hf.1 _ (by linarith),hf.1 _ (by linarith)]
    simp
  · rw [bend,hf.2 _ (by linarith),hf.2 _ (by linarith),hf.2 _ (by linarith),hf.2 _ (by linarith)]
    ring

/-- The flat triangle over the unit edge. -/
def Tri : Set ℂ := {z | 0 ≤ z.im ∧ Real.sqrt 3*z.im ≤ z.re ∧ Real.sqrt 3*z.im ≤ 1-z.re}

lemma tri_closed : IsClosed Tri :=
  (isClosed_le continuous_const continuous_im).inter
    ((isClosed_le (continuous_const.mul continuous_im) continuous_re).inter
      (isClosed_le (continuous_const.mul continuous_im) (continuous_const.sub continuous_re)))

lemma root : Real.sqrt 3*Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
lemma root_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)

lemma place (i : Fin 4) (z : ℂ) : start i + step i*z =
    (![⟨z.re/3,z.im/3⟩,
      ⟨1/3+(z.re-Real.sqrt 3*z.im)/6,(Real.sqrt 3*z.re+z.im)/6⟩,
      ⟨1/2+(z.re+Real.sqrt 3*z.im)/6,(Real.sqrt 3*(1-z.re)+z.im)/6⟩,
      ⟨2/3+z.re/3,z.im/3⟩] : Fin 4 → ℂ) i := by
  have third : (1/3:ℂ) = ((1/3:ℝ):ℂ) := by norm_num
  have third' : (2/3:ℂ) = ((2/3:ℝ):ℂ) := by norm_num
  have tr : turn/3 = ⟨1/6,Real.sqrt 3/6⟩ := by
    unfold turn; apply Complex.ext <;> simp <;> ring
  have tr' : (1-turn)/3 = ⟨1/6,-(Real.sqrt 3/6)⟩ := by
    rw [sub_div,tr,third]; apply Complex.ext <;> simp <;> norm_num
  fin_cases i <;> simp only [start,step,Fin.zero_eta,Fin.mk_one,Fin.reduceFinMk,Matrix.cons_val,
    tr,tr',third,third'] <;>
    apply Complex.ext <;> simp <;> ring

lemma tri_step (i : Fin 4) {z : ℂ} (hz : z ∈ Tri) : start i + step i*z ∈ Tri := by
  obtain ⟨a,b,c⟩ := hz
  have r := root
  have rp := root_pos
  have q := mul_nonneg rp.le a
  have q' : 0 ≤ Real.sqrt 3*z.re := mul_nonneg rp.le (by linarith)
  have q'' : 0 ≤ Real.sqrt 3*(1-z.re) := mul_nonneg rp.le (by linarith)
  have s1 : Real.sqrt 3*((Real.sqrt 3*z.re+z.im)/6) = (3*z.re+Real.sqrt 3*z.im)/6 := by
    linear_combination z.re/6*r
  have s2 : Real.sqrt 3*((Real.sqrt 3*(1-z.re)+z.im)/6) = (3*(1-z.re)+Real.sqrt 3*z.im)/6 := by
    linear_combination (1-z.re)/6*r
  rw [place]
  fin_cases i <;> simp only [Tri,mem_setOf_eq,Fin.zero_eta,Fin.mk_one,Fin.reduceFinMk,
    Matrix.cons_val,s1,s2] <;> refine ⟨?_,?_,?_⟩ <;> linarith

/-- The four smaller triangles meet only at consecutive corners. -/
lemma tri_meet {i j : Fin 4} (lt : i < j) {z w : ℂ} (hz : z ∈ Tri) (hw : w ∈ Tri)
    (e : start i + step i*z = start j + step j*w) : (j:ℕ) = i+1 ∧ z = 1 ∧ w = 0 := by
  obtain ⟨a,b,c⟩ := hz
  obtain ⟨a',b',c'⟩ := hw
  have rp := root_pos
  have q := mul_nonneg rp.le a
  have q' := mul_nonneg rp.le a'
  have q1 : 0 ≤ Real.sqrt 3*(1-z.re) := mul_nonneg rp.le (by linarith)
  have q2 : 0 ≤ Real.sqrt 3*w.re := mul_nonneg rp.le (by linarith)
  have zero {t : ℝ} (h : Real.sqrt 3*t = 0) : t = 0 := (mul_eq_zero.mp h).resolve_left rp.ne'
  rw [place,place] at e
  have e1 := congrArg Complex.re e
  have e2 := congrArg Complex.im e
  fin_cases i <;> fin_cases j <;> first
    | (exfalso; revert lt; decide)
    | skip
  all_goals
    simp only [Fin.zero_eta,Fin.mk_one,Fin.reduceFinMk,Matrix.cons_val] at e1 e2
  · have x : z.re = 1 := by linarith
    have y : z.im = 0 := zero (by linarith)
    have x' : w.re = 0 := zero (by linarith)
    have y' : w.im = 0 := by linarith
    exact ⟨rfl,Complex.ext x y,Complex.ext x' y'⟩
  · exfalso; linarith
  · exfalso; linarith
  · have x : z.re = 1 := by linarith
    have y : z.im = 0 := zero (by linarith)
    have x' : w.re = 0 := by linarith
    have y' : w.im = 0 := zero (by linarith)
    exact ⟨rfl,Complex.ext x y,Complex.ext x' y'⟩
  · exfalso; linarith
  · have x' : w.re = 0 := by linarith
    have y' : w.im = 0 := zero (by linarith)
    have x : 1-z.re = 0 := zero (by linarith)
    have y : z.im = 0 := by linarith
    exact ⟨rfl,Complex.ext (by rw [one_re]; linarith) y,Complex.ext x' y'⟩

lemma tri_last {i : Fin 4} {z : ℂ} (hz : z ∈ Tri) (e : start i + step i*z = 1) :
    i = 3 ∧ z = 1 := by
  obtain ⟨a,b,c⟩ := hz
  have rp := root_pos
  have q := mul_nonneg rp.le a
  rw [place] at e
  have e1 := congrArg Complex.re e
  have e2 := congrArg Complex.im e
  fin_cases i <;>
    simp only [Fin.zero_eta,Fin.mk_one,Fin.reduceFinMk,Matrix.cons_val,one_re,one_im] at e1 e2
  · linarith
  · linarith
  · linarith
  · exact ⟨rfl,Complex.ext (by rw [one_re]; linarith) (by rw [one_im]; linarith)⟩

lemma tri_first {i : Fin 4} {z : ℂ} (hz : z ∈ Tri) (e : start i + step i*z = 0) :
    i = 0 ∧ z = 0 := by
  obtain ⟨a,b,c⟩ := hz
  have rp := root_pos
  have q := mul_nonneg rp.le a
  rw [place] at e
  have e1 := congrArg Complex.re e
  have e2 := congrArg Complex.im e
  fin_cases i <;>
    simp only [Fin.zero_eta,Fin.mk_one,Fin.reduceFinMk,Matrix.cons_val,zero_re,zero_im] at e1 e2
  · exact ⟨rfl,Complex.ext (by rw [zero_re]; linarith) (by rw [zero_im]; linarith)⟩
  · linarith
  · linarith
  · linarith

/-- The stages of one side. -/
def stage (n : ℕ) : ℝ → ℂ := bend^[n] fun x => clamp x

lemma stage_succ (n : ℕ) : stage (n+1) = bend (stage n) := Function.iterate_succ_apply' _ _ _

lemma stage_ends (n : ℕ) : Ends (stage n) := by
  induction n with
  | zero =>
    constructor <;> intro x hx <;> change ((clamp x : ℝ):ℂ) = _ <;> unfold clamp
    · rw [min_eq_right (by linarith),max_eq_left hx,ofReal_zero]
    · rw [min_eq_left hx,max_eq_right zero_le_one,ofReal_one]
  | succ n ih => rw [stage_succ]; exact bend_ends ih

lemma bend_cont {f : ℝ → ℂ} (hf : Continuous f) : Continuous (bend f) := by
  unfold bend; fun_prop

lemma stage_cont (n : ℕ) : Continuous (stage n) := by
  induction n with
  | zero => change Continuous fun x => ((clamp x : ℝ):ℂ); unfold clamp; fun_prop
  | succ n ih => rw [stage_succ]; exact bend_cont ih

lemma stage_tri (n : ℕ) (x : ℝ) : stage n x ∈ Tri := by
  induction n generalizing x with
  | zero =>
    have h0 : 0 ≤ clamp x := le_max_left _ _
    have h1 : clamp x ≤ 1 := max_le zero_le_one (min_le_left _ _)
    change ((clamp x : ℝ):ℂ) ∈ Tri
    simp only [Tri,mem_setOf_eq,ofReal_im,ofReal_re,mul_zero]
    exact ⟨le_rfl,h0,by linarith⟩
  | succ n ih =>
    obtain ⟨i,-,h⟩ := bend_piece x
    rw [stage_succ,h _ (stage_ends n)]
    exact tri_step i (ih _)

lemma turn_norm : ‖turn‖ = 1 ∧ ‖1-turn‖ = 1 := by
  have r := root
  constructor <;> rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one,← normSq_eq_norm_sq,normSq_apply] <;>
    simp [turn] <;> linear_combination r/4

lemma step_norm (i : Fin 4) : ‖step i‖ = 1/3 := by
  obtain ⟨a,b⟩ := turn_norm
  fin_cases i <;> simp [step,a,b]

lemma stage_near (n : ℕ) (x : ℝ) : dist (stage n x) (stage (n+1) x) ≤ 2*(1/3)^n := by
  induction n generalizing x with
  | zero =>
    have bound {z : ℂ} (h : z ∈ Tri) : ‖z‖ ≤ 1 := by
      obtain ⟨a,b,c⟩ := h
      have r := root
      have rp := root_pos
      have one : 1 ≤ Real.sqrt 3 := by nlinarith
      have y : z.im ≤ Real.sqrt 3*z.im := le_mul_of_one_le_left a one
      refine (norm_le_abs_re_add_abs_im z).trans ?_
      rw [abs_of_nonneg a,abs_of_nonneg (by linarith [mul_nonneg rp.le a])]
      linarith
    rw [pow_zero,mul_one,dist_eq_norm]
    exact (norm_sub_le _ _).trans (by linarith [bound (stage_tri 0 x),bound (stage_tri 1 x)])
  | succ n ih =>
    obtain ⟨i,-,h⟩ := bend_piece x
    rw [stage_succ (n+1),stage_succ n,h _ (stage_ends n),h _ (bend_ends (stage_ends n)),
      dist_add_left,dist_eq_norm,← mul_sub,norm_mul,step_norm,← dist_eq_norm,← stage_succ]
    have := ih (4*x-(i:ℕ))
    rw [pow_succ]; linarith

lemma stage_limit (x : ℝ) : ∃ z, Tendsto (fun n => stage n x) atTop (𝓝 z) :=
  cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric _ _ (by norm_num) (stage_near · x))

/-- One side of the snowflake. -/
def side (x : ℝ) : ℂ := (stage_limit x).choose

lemma side_limit (x : ℝ) : Tendsto (fun n => stage n x) atTop (𝓝 (side x)) :=
  (stage_limit x).choose_spec

lemma side_uniform : TendstoUniformly stage side atTop := by
  rw [Metric.tendstoUniformly_iff]
  intro e he
  have small : Tendsto (fun n : ℕ => 2*(1/3:ℝ)^n/(1-1/3)) atTop (𝓝 0) := by
    have := ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1/3:ℝ)) (by norm_num)
      (by norm_num)).const_mul 2).div_const (1-1/3)
    simpa using this
  filter_upwards [small.eventually_lt_const he] with n hn x
  rw [dist_comm]
  exact (dist_le_of_le_geometric_of_tendsto _ _ (by norm_num) (stage_near · x)
    (side_limit x) n).trans_lt hn

lemma side_cont : Continuous side :=
  side_uniform.continuous (Filter.Frequently.of_forall stage_cont)

lemma side_ends : Ends side :=
  ⟨fun x hx => tendsto_nhds_unique (side_limit x)
      (by simpa only [(stage_ends _).1 x hx] using tendsto_const_nhds),
    fun x hx => tendsto_nhds_unique (side_limit x)
      (by simpa only [(stage_ends _).2 x hx] using tendsto_const_nhds)⟩

lemma side_tri (x : ℝ) : side x ∈ Tri :=
  tri_closed.mem_of_tendsto (side_limit x) (Eventually.of_forall (stage_tri · x))

lemma side_bend (x : ℝ) : side x = bend side x := by
  refine tendsto_nhds_unique ((side_limit x).comp (tendsto_add_atTop_nat 1)) ?_
  have : (fun n => stage n x) ∘ (· + 1) = fun n => bend (stage n) x := by
    funext n; exact congrFun (stage_succ n) x
  rw [this]
  exact ((((side_limit _).const_mul _).add ((side_limit _).const_mul _)).add
    ((side_limit _).const_mul _)).add ((side_limit _).const_mul _)

/-- Every point of the side lies in one of four smaller copies. -/
lemma side_piece {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : ∃ i : Fin 4, ∃ y ∈ Icc (0:ℝ) 1,
    x = ((i:ℕ)+y)/4 ∧ side x = start i + step i*side y := by
  obtain ⟨i,h,k⟩ := bend_piece x
  exact ⟨i,_,h hx.1 hx.2,by ring,(side_bend x).trans (k _ side_ends)⟩

lemma small {t : ℝ} (h : ∀ n : ℕ, t ≤ (1/4)^n) : t ≤ 0 :=
  ge_of_tendsto' (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)) h

lemma side_last {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (e : side x = 1) : x = 1 := by
  refine le_antisymm hx.2 (sub_nonpos.mp (small fun n => ?_))
  induction n generalizing x with
  | zero => linarith [hx.1]
  | succ n ih =>
    obtain ⟨i,y,hy,rfl,k⟩ := side_piece hx
    obtain ⟨rfl,l⟩ := tri_last (side_tri y) (k.symm.trans e)
    have := ih hy l
    have c : (((3:Fin 4):ℕ):ℝ) = 3 := by norm_num
    rw [pow_succ,c]; linarith

lemma side_first {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (e : side x = 0) : x = 0 := by
  refine le_antisymm (small fun n => ?_) hx.1
  induction n generalizing x with
  | zero => linarith [hx.2]
  | succ n ih =>
    obtain ⟨i,y,hy,rfl,k⟩ := side_piece hx
    obtain ⟨rfl,l⟩ := tri_first (side_tri y) (k.symm.trans e)
    have := ih hy l
    have c : (((0:Fin 4):ℕ):ℝ) = 0 := by norm_num
    rw [pow_succ,c]; linarith

lemma step_ne (i : Fin 4) : step i ≠ 0 := norm_pos_iff.mp (by rw [step_norm]; norm_num)

/-- One side of the snowflake does not meet itself. -/
theorem side_inj : InjOn side (Icc 0 1) := by
  have close (n : ℕ) : ∀ x ∈ Icc (0:ℝ) 1, ∀ y ∈ Icc (0:ℝ) 1, side x = side y →
      x - y ≤ (1/4)^n := by
    induction n with
    | zero => intro x hx y hy _; linarith [hx.2,hy.1]
    | succ n ih =>
      intro x hx y hy e
      obtain ⟨i,s,hs,ex,k⟩ := side_piece hx
      obtain ⟨j,t,ht,ey,l⟩ := side_piece hy
      have m := k.symm.trans (e.trans l)
      have pos : (0:ℝ) ≤ (1/4)^(n+1) := by positivity
      rcases lt_trichotomy i j with c|rfl|c
      · obtain ⟨g,a,b⟩ := tri_meet c (side_tri s) (side_tri t) m
        rw [ex,ey,side_last hs a,side_first ht b,g]; push_cast
        linarith
      · have := ih s hs t ht (mul_left_cancel₀ (step_ne i) (add_left_cancel m))
        rw [ex,ey,pow_succ]; linarith
      · obtain ⟨g,a,b⟩ := tri_meet c (side_tri t) (side_tri s) m.symm
        rw [ex,ey,side_last ht a,side_first hs b,g]; push_cast
        linarith
  intro x hx y hy e
  exact le_antisymm (sub_nonpos.mp (small fun n => close n x hx y hy e))
    (sub_nonpos.mp (small fun n => close n y hy x hx e.symm))

/-- The third corner of the seed triangle. -/
def foot : ℂ := (1-Real.sqrt 3*Complex.I)/2

def corner : Fin 3 → ℂ := ![0,1,foot]
def edge : Fin 3 → ℂ := ![1,foot-1,-foot]

/-- Three copies of one path along the sides of the seed triangle. -/
def around (f : ℝ → ℂ) (x : ℝ) : ℂ := f x + (foot-1)*f (x-1) + -foot*f (x-2)

lemma around_at {f : ℝ → ℂ} (hf : Ends f) (i : Fin 3) {y : ℝ} (hy : y ∈ Icc (0:ℝ) 1) :
    around f ((i:ℕ)+y) = corner i + edge i*f y := by
  obtain ⟨y0,y1⟩ := hy
  rw [around]
  fin_cases i
  · rw [hf.1 (_-1) (by simp; linarith),hf.1 (_-2) (by simp; linarith)]
    simp [corner,edge]
  · rw [hf.2 _ (by simp; linarith),hf.1 (_-2) (by simp; linarith)]
    simp [corner,edge]
  · rw [hf.2 _ (by simp; linarith),hf.2 (_-1) (by simp; linarith)]
    simp [corner,edge]

lemma around_closed {f : ℝ → ℂ} (hf : Ends f) : around f 0 = around f (3:ℕ) := by
  rw [around,around,hf.1 0 le_rfl,hf.1 _ (by norm_num),hf.1 _ (by norm_num),
    hf.2 _ (by norm_num),hf.2 _ (by norm_num),hf.2 _ (by norm_num)]
  ring

/-- The triangles over the three sides of the seed meet only at its corners. -/
lemma seed_meet {i j : Fin 3} (lt : i < j) {z w : ℂ} (hz : z ∈ Tri) (hw : w ∈ Tri)
    (e : corner i + edge i*z = corner j + edge j*w) : z = 1 ∨ w = 1 := by
  obtain ⟨a,b,c⟩ := hz
  obtain ⟨a',b',c'⟩ := hw
  have rp := root_pos
  have q := mul_nonneg rp.le a
  have q' := mul_nonneg rp.le a'
  have q1 : 0 ≤ Real.sqrt 3*(1-w.re) := mul_nonneg rp.le (by linarith)
  have q2 : 0 ≤ Real.sqrt 3*w.re := mul_nonneg rp.le (by linarith)
  have zero {t : ℝ} (h : Real.sqrt 3*t = 0) : t = 0 := (mul_eq_zero.mp h).resolve_left rp.ne'
  have fe : foot = ⟨1/2,-(Real.sqrt 3/2)⟩ := by
    unfold foot; apply Complex.ext <;> simp; ring
  have e1 := congrArg Complex.re e
  have e2 := congrArg Complex.im e
  fin_cases i <;> fin_cases j <;> first
    | (exfalso; revert lt; decide)
    | skip
  all_goals
    simp only [corner,edge,Fin.zero_eta,Fin.mk_one,Fin.reduceFinMk,Matrix.cons_val,fe] at e1 e2
    simp at e1 e2
  · left
    have x' : w.re = 0 := zero (by linarith)
    have y' : w.im = 0 := by linarith
    rw [x',y'] at e1 e2
    exact Complex.ext (by rw [one_re]; linarith) (by rw [one_im]; linarith)
  · right
    have x' : 1-w.re = 0 := zero (by linarith)
    have y' : w.im = 0 := by linarith
    exact Complex.ext (by rw [one_re]; linarith) y'
  · left
    have x : z.re = 1 := by linarith
    have y : z.im = 0 := zero (by linarith)
    exact Complex.ext x y

/-- The edge list after `n` more subdivisions. -/
def divide (n : ℕ) (es : List Edge) : List Edge := (fun l => l.flatMap raiseThird)^[n] es

lemma stage_list (n : ℕ) : p216_l09 (n+1) = divide n (p216_l09 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (p216_l09 (n+1)).flatMap raiseThird = _
    rw [ih]
    exact (Function.iterate_succ_apply' _ _ _).symm

lemma divide_append (n : ℕ) (es fs : List Edge) :
    divide n (es ++ fs) = divide n es ++ divide n fs := by
  induction n generalizing es fs with
  | zero => rfl
  | succ n ih =>
    unfold divide at ih ⊢
    rw [Function.iterate_succ_apply,Function.iterate_succ_apply,Function.iterate_succ_apply,
      List.flatMap_append,ih]

/-- The union of the edges in a list. -/
def drawn (es : List Edge) : Set ℂ := {z | ∃ e ∈ es, z ∈ segment ℝ e.1 e.2}

lemma drawn_append (es fs : List Edge) : drawn (es ++ fs) = drawn es ∪ drawn fs := by
  ext z
  simp only [drawn,mem_setOf_eq,mem_union,List.mem_append]
  constructor
  · rintro ⟨e,h|h,k⟩
    · exact .inl ⟨e,h,k⟩
    · exact .inr ⟨e,h,k⟩
  · rintro (⟨e,h,k⟩|⟨e,h,k⟩)
    · exact ⟨e,.inl h,k⟩
    · exact ⟨e,.inr h,k⟩

lemma raise_eq (e : Edge) : raiseThird e =
    [(e.1+(e.2-e.1)*(start 0),e.1+(e.2-e.1)*(start 0+step 0))] ++
    ([(e.1+(e.2-e.1)*(start 1),e.1+(e.2-e.1)*(start 1+step 1))] ++
    ([(e.1+(e.2-e.1)*(start 2),e.1+(e.2-e.1)*(start 2+step 2))] ++
    [(e.1+(e.2-e.1)*(start 3),e.1+(e.2-e.1)*(start 3+step 3))])) := by
  simp only [raiseThird,start,step,turn,Matrix.cons_val,List.cons_append,List.nil_append,
    List.cons.injEq,Prod.mk.injEq,and_true]
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,?_,?_⟩ <;> ring

/-- The `n`th stage over an edge draws exactly the edges of the `n`th subdivision. -/
lemma stage_drawn (n : ℕ) (e : Edge) :
    (fun x => e.1+(e.2-e.1)*stage n x) '' Icc 0 1 = drawn (divide n [e]) := by
  induction n generalizing e with
  | zero =>
    ext z
    have c {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : stage 0 x = x := by
      change ((clamp x : ℝ):ℂ) = x
      unfold clamp; rw [min_eq_right hx.2,max_eq_right hx.1]
    simp only [divide,Function.iterate_zero,id_eq,drawn,List.mem_singleton,exists_eq_left,
      mem_setOf_eq,mem_edge]
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨x,hx,by simp only [c hx]; ring⟩
    · rintro ⟨x,hx,rfl⟩
      exact ⟨x,hx,by simp only [c hx]; ring⟩
  | succ n ih =>
    have next : divide (n+1) [e] = divide n (raiseThird e) := by
      unfold divide; rw [Function.iterate_succ_apply,List.flatMap_singleton]
    have child (i : Fin 4) := ih (e.1+(e.2-e.1)*(start i),e.1+(e.2-e.1)*(start i+step i))
    rw [next,raise_eq,divide_append,divide_append,divide_append,drawn_append,drawn_append,
      drawn_append,← child,← child,← child,← child]
    have all : (fun x => e.1+(e.2-e.1)*stage (n+1) x) '' Icc 0 1 = ⋃ i : Fin 4,
        (fun x => (e.1+(e.2-e.1)*(start i)) +
          ((e.1+(e.2-e.1)*(start i+step i))-(e.1+(e.2-e.1)*(start i)))*stage n x) '' Icc 0 1 := by
      ext z
      rw [mem_iUnion]
      constructor
      · rintro ⟨x,hx,rfl⟩
        obtain ⟨i,h,k⟩ := bend_piece x
        refine ⟨i,_,h hx.1 hx.2,?_⟩
        simp only
        rw [stage_succ,k _ (stage_ends n)]; ring
      · rintro ⟨i,y,hy,rfl⟩
        have il : ((i:ℕ):ℝ)+1 ≤ 4 := by exact_mod_cast i.isLt
        refine ⟨((i:ℕ)+y)/4,⟨by have := hy.1; positivity,by linarith [hy.2]⟩,?_⟩
        simp only
        rw [stage_succ,bend_at (stage_ends n) i hy]; ring
    rw [all]
    ext z
    simp only [mem_iUnion,Fin.exists_fin_succ,mem_union]
    simp

end Koch
open Koch

/-- The closed stages `S₁,S₂,…` converge uniformly to a closed curve without
self-intersections, and the Jordan curve theorem holds for it. -/
theorem p216_l14 : ∃ S : C(Circle,ℂ), Function.Injective S ∧
    (∃ γ : ℕ → C(Circle,ℂ), (∀ n, range (γ n) = drawn (p216_l09 (n+1))) ∧
      TendstoUniformly (fun n => γ n) S atTop) ∧
    ∃ A B, separates (range S) A B := by
  have mk {f : ℝ → ℂ} (cf : Continuous f) (hf : Ends f) := Chapter04.Words.weave
    (N := 3) (by norm_num) (around f) (by unfold around; fun_prop) (around_closed hf)
  obtain ⟨S,hS⟩ := mk side_cont side_ends
  choose γ hγ using fun n => mk (stage_cont n) (stage_ends n)
  have place (u : Circle) : ∃ i : Fin 3, ∃ t : ℝ, 0 ≤ t ∧ t < 1 ∧
      u = Wrap (((i:ℕ)+t)/(3:ℕ)) := by
    obtain ⟨y,y0,y1,rfl⟩ := circle_start (n := 3) (by norm_num) u
    have fl : ⌊y⌋₊ < 3 := (Nat.floor_lt y0).mpr y1
    refine ⟨⟨⌊y⌋₊,fl⟩,y-⌊y⌋₊,sub_nonneg.mpr (Nat.floor_le y0),
      by linarith [Nat.lt_floor_add_one y],?_⟩
    change _ = Wrap ((⌊y⌋₊ + (y-⌊y⌋₊))/_)
    rw [add_sub_cancel]
  have range_le (i : Fin 3) {t : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ 1) :
      (0:ℝ) ≤ (i:ℕ)+t ∧ (i:ℕ)+t ≤ ((3:ℕ):ℝ) := by
    have : ((i:ℕ):ℝ)+1 ≤ 3 := by exact_mod_cast i.isLt
    exact ⟨by positivity,by push_cast; linarith⟩
  have value {f : ℝ → ℂ} (hf : Ends f) {g : C(Circle,ℂ)}
      (hg : ∀ x : ℝ, 0 ≤ x → x ≤ ((3:ℕ):ℝ) → g (Wrap (x/(3:ℕ))) = around f x)
      (i : Fin 3) {t : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ 1) :
      g (Wrap (((i:ℕ)+t)/(3:ℕ))) = corner i + edge i*f t := by
    obtain ⟨a,b⟩ := range_le i t0 t1
    rw [hg _ a b,around_at hf i ⟨t0,t1⟩]
  have inj : Function.Injective S := by
    intro u w e
    obtain ⟨i,t,t0,t1,rfl⟩ := place u
    obtain ⟨j,s,s0,s1,rfl⟩ := place w
    rw [value side_ends hS i t0 t1.le,value side_ends hS j s0 s1.le] at e
    have nt : side t ≠ 1 := fun k => t1.ne (side_last ⟨t0,t1.le⟩ k)
    have ns : side s ≠ 1 := fun k => s1.ne (side_last ⟨s0,s1.le⟩ k)
    rcases lt_trichotomy i j with c|rfl|c
    · rcases seed_meet c (side_tri t) (side_tri s) e with k|k
      · exact (nt k).elim
      · exact (ns k).elim
    · have ne : edge i ≠ 0 := by
        have f0 : foot ≠ 0 := fun k => by
          have := congrArg Complex.re k; norm_num [foot] at this
        have f1 : foot - 1 ≠ 0 := fun k => by
          have := congrArg Complex.re k; norm_num [foot] at this
        fin_cases i <;> simp [edge,f0,f1]
      rw [side_inj ⟨t0,t1.le⟩ ⟨s0,s1.le⟩ (mul_left_cancel₀ ne (add_left_cancel e))]
    · rcases seed_meet c (side_tri s) (side_tri t) e.symm with k|k
      · exact (ns k).elim
      · exact (nt k).elim
  refine ⟨S,inj,⟨γ,fun n => ?_,?_⟩,?_⟩
  · have seed : p216_l09 1 = [((0:ℂ),(1:ℂ))] ++ ([(1,foot)] ++ [(foot,0)]) := rfl
    rw [stage_list,seed,divide_append,divide_append,drawn_append,drawn_append,
      ← stage_drawn,← stage_drawn,← stage_drawn]
    have all : range (γ n) = ⋃ i : Fin 3, (fun x => corner i + edge i*stage n x) '' Icc 0 1 := by
      ext z
      rw [mem_iUnion]
      constructor
      · rintro ⟨u,rfl⟩
        obtain ⟨i,t,t0,t1,rfl⟩ := place u
        exact ⟨i,t,⟨t0,t1.le⟩,(value (stage_ends n) (hγ n) i t0 t1.le).symm⟩
      · rintro ⟨i,t,ht,rfl⟩
        exact ⟨_,value (stage_ends n) (hγ n) i ht.1 ht.2⟩
    rw [all]
    ext z
    simp only [mem_iUnion,Fin.exists_fin_succ,mem_union]
    simp [corner,edge]
  · have u := (side_uniform.add ((uniformContinuous_const_smul (foot-1)).comp_tendstoUniformly
      (side_uniform.comp (· - 1)))).add ((uniformContinuous_const_smul (-foot)).comp_tendstoUniformly
      (side_uniform.comp (· - 2)))
    rw [Metric.tendstoUniformly_iff] at u ⊢
    intro e he
    filter_upwards [u e he] with n hn w
    obtain ⟨y,y0,y1,rfl⟩ := circle_start (n := 3) (by norm_num) w
    rw [hS y y0 y1.le,hγ n y y0 y1.le]
    exact hn y
  · exact theorem_10_14 _ ⟨(S.continuous.isClosedEmbedding inj).isEmbedding.toHomeomorph⟩
abbrev SnowflakeIsJordanCurve := p216_l14

end
end Kinsey.TopologyOfSurfaces.Chapter10
