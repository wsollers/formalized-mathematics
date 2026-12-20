import Lebl.BasicAnalysis1.Chapter05.Oscillation
import Lebl.BasicAnalysis1.Chapter05.PowerTest

noncomputable section
namespace Lebl.BasicAnalysis1.Chapter05
open Filter Set Real
open scoped Topology
variable {a b x L : ℝ} {f g : ℝ → ℝ}

theorem exercise_5_5_6 (h : Ray f 0) (M a T : ℝ) (w : ∀ t ≥ 0, T ≤ t → |f t| ≤ M*exp (a*t))
    (s : ℝ) (i : a < s) : ∃ L, HasTail (fun t => f t*exp (-s*t)) 0 L := by
  let u := max 0 T
  let d := a-s
  have k : d < 0 := sub_neg.mpr i
  have r : Ray (fun t => f t*exp (-s*t)) 0 := fun _ e =>
    (h _ e).mul (lemma_5_2_7 e (by fun_prop))
  have m : HasTail (fun x => exp (d*x)) u (0-exp (d*u)/d) := by
    have t := ((tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg k)).div_const d).sub_const
      (exp (d*u)/d)
    rw [zero_div] at t
    refine ⟨fun _ e => lemma_5_2_7 e (by fun_prop),t.congr' ?_⟩
    filter_upwards with y
    symm
    apply everywhere (F := fun t => exp (d*t)/d) (by fun_prop)
    intro t
    convert! (((hasDerivAt_id' t).const_mul d).exp).div_const d using 1
    field_simp [k.ne]
  have l : 0 ≤ u := le_max_left _ _
  have e (t : ℝ) (j : u ≤ t) : |f t*exp (-s*t)| ≤ M*exp (d*t) := by
    rw [abs_mul,abs_of_pos (exp_pos _)]
    have v := mul_le_mul_of_nonneg_right (w t (l.trans j) ((le_max_right _ _).trans j)) (exp_pos (-s*t)).le
    rwa [mul_assoc,← exp_add,show a*t+-s*t = d*t by unfold d; ring] at v
  obtain ⟨_,z,_⟩ := proposition_5_5_5_i (r.sub l) e (m.scale M)
  exact ⟨_,r.extend l z⟩
abbrev LaplaceTransformAboveGrowthRate := @exercise_5_5_6

theorem leftComparison (h : LocalOn f univ) (w : ∀ t, |f t| ≤ g t) (k : HasHead g 0 L) :
    ∃ y, HasHead f 0 y ∧ |y| ≤ L := by
  let F := fun t => area f t 0
  have d {x y : ℝ} (i : x ≤ y) (j : y ≤ 0) :
      dist (F x) (F y) ≤ dist (area g x 0) (area g y 0) := by
    have t := (proposition_5_2_2 i j).1.mp (k.1 _ (i.trans j))
    rw [Real.dist_eq,Real.dist_eq,(proposition_5_2_2 i j).2 (k.1 _ (i.trans j)),add_sub_cancel_right]
    unfold F
    rw [h.add x y 0,add_sub_cancel_right]
    exact (p216_l116 (h x trivial y trivial i) t.1 (fun x _ => w x)).trans (le_abs_self _)
  have u : Cauchy (map F atBot) := by
    refine Metric.cauchy_iff.mpr ⟨inferInstance,fun ε i => ?_⟩
    obtain ⟨M,v⟩ := eventually_atBot.1
      ((Metric.tendsto_nhds.mp k.2 _ (half_pos i)).and (eventually_le_atBot (0:ℝ)))
    refine ⟨F '' Iic M,mem_map.mpr (mem_of_superset (Iic_mem_atBot _)
      (subset_preimage_image _ _)),?_⟩
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    have t : dist (F x) (F y) ≤ dist (area g x 0) (area g y 0) := by
      rcases le_total x y with e|e
      · exact d e (v _ hy).2
      rw [dist_comm,dist_comm (area g x 0)]
      exact d e (v _ hx).2
    exact t.trans_lt ((dist_triangle_right _ _ L).trans_lt
      (by linarith [(v _ hx).1,(v _ hy).1]))
  obtain ⟨y,t⟩ := cauchy_map_iff_exists_tendsto.mp u
  exact ⟨y,⟨fun x => h x trivial 0 trivial,t⟩,le_of_tendsto_of_tendsto t.abs k.2
    ((eventually_le_atBot (0:ℝ)).mono fun x e =>
      p216_l116 (h x trivial 0 trivial e) (k.1 _ e) fun _ _ => w _)⟩

theorem transformBound (h : LocalOn f univ) (k : Whole (fun t => |f t|) L)
    (u : Continuous g) (m : ∀ t, |g t| ≤ 1) :
    ∃ y, Whole (fun t => f t*g t) y ∧ |y/π| ≤ L/π := by
  have j : LocalOn (fun t => f t*g t) univ :=
    fun x _ y _ e => (h x trivial y trivial e).mul (lemma_5_2_7 e u.continuousOn)
  have w (t : ℝ) : |f t*g t| ≤ |f t| := by
    rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (m t)
  obtain ⟨a,b,l,r,e⟩ := (wholeSplit k.1 0).mp k
  obtain ⟨s,p,i⟩ := leftComparison j w l
  obtain ⟨t,q,v⟩ := proposition_5_5_5_i (fun x => j 0 trivial x trivial) (fun x _ => w x) r
  refine ⟨s+t,(wholeSplit j 0).mpr ⟨s,t,p,q,rfl⟩,?_⟩
  rw [abs_div,abs_of_pos pi_pos,← e]
  exact div_le_div_of_nonneg_right ((abs_add_le _ _).trans (add_le_add i v)) pi_pos.le

theorem exercise_5_5_7 (h : LocalOn f univ) (k : Whole (fun t => |f t|) L) :
    ∀ ω : ℝ, 0 ≤ ω → ∃ s c,
      Whole (fun t => f t*sin (ω*t)) s ∧ Whole (fun t => f t*cos (ω*t)) c ∧
      |s/π| ≤ L/π ∧ |c/π| ≤ L/π := by
  intro ω _
  obtain ⟨s,u,v⟩ := transformBound h k (g := fun t => sin (ω*t)) (by fun_prop) fun t => abs_sin_le_one _
  obtain ⟨c,m,n⟩ := transformBound h k (g := fun t => cos (ω*t)) (by fun_prop) fun t => abs_cos_le_one _
  exact ⟨s,c,u,m,v,n⟩
abbrev UniformFourierBounds := @exercise_5_5_7

def p225_l98 (g f : ℝ → ℝ) (x y : ℝ) := Whole (fun t => f t*g (x-t)) y
abbrev ConvolutionValue := p225_l98

def conv (f g : ℝ → ℝ) (a b x : ℝ) := area (fun t => f t*g (x-t)) (x-b) (x-a)

theorem exercise_5_5_14_a (e : a ≤ b) (h : Continuous f) (k : Continuous g)
    (w : ∀ t ∉ Icc a b, g t = 0) (x : ℝ) :
    ConvolutionValue g f x (conv f g a b x) := by
  let u := fun t => f t*g (x-t)
  have i : LocalOn u univ := fun _ _ _ _ j => lemma_5_2_7 j (by unfold u; fun_prop)
  refine ⟨i,fun t => area u t (x-a),?_,tendsto_const_nhds.congr' ?_⟩
  · intro t _
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (x-a)] with y hy
    have z := flat (f := u) hy 0 (fun s hs => by
      simp [u,w (x-s) (fun j => by linarith [j.1,hs.1])])
    rw [i.add t (x-a) y,z.2,zero_mul,add_zero]
  filter_upwards [eventually_le_atBot (x-b)] with t ht
  have z := flat (f := u) ht 0 (fun s hs => by
    simp [u,w (x-s) (fun j => by linarith [j.2,hs.2])])
  rw [i.add t (x-b) (x-a),z.2,zero_mul,zero_add]
  rfl
abbrev CompactKernelConvolution := @exercise_5_5_14_a

theorem exercise_5_5_14_b (e : a ≤ b) (h : Continuous f) (k : Continuous g)
    (w : ∀ t ∉ Icc a b, g t = 0) (t : Whole (fun y => |f y|) L) :
    Tendsto (conv f g a b) atBot (𝓝 0) ∧ Tendsto (conv f g a b) atTop (𝓝 0) := by
  obtain ⟨K,p,r⟩ := absoluteBound (compactBounds e k.continuousOn)
  let F := fun x => area (fun y => |f y|) 0 x
  obtain ⟨l,u,i,j,_⟩ := (wholeSplit t.1 0).mp t
  have m (x : ℝ) : |conv f g a b x| ≤ K*(F (x-a)-F (x-b)) := by
    have q : x-b ≤ x-a := by linarith
    have v := (lemma_5_2_7 q h.abs.continuousOn).scale K
    unfold F
    rw [t.1.add 0 (x-b) (x-a),add_sub_cancel_left,← v.2]
    refine p216_l116 (lemma_5_2_7 q (by fun_prop)) v.1 fun y hy => ?_
    rw [abs_mul,mul_comm]
    exact mul_le_mul_of_nonneg_right (r _ ⟨by linarith [hy.2],by linarith [hy.1]⟩) (abs_nonneg _)
  have z {s : Filter ℝ} {v : ℝ} (l : Tendsto F s (𝓝 v))
      (shift : ∀ c : ℝ, Tendsto (fun x => x-c) s s) : Tendsto (conv f g a b) s (𝓝 0) := by
    have y := ((l.comp (shift a)).sub (l.comp (shift b))).const_mul K
    rw [sub_self,mul_zero] at y
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simp only [sub_zero,Real.norm_eq_abs]
    exact squeeze_zero (fun _ => abs_nonneg _) m y
  have d : Tendsto F atBot (𝓝 (-l)) := i.2.neg.congr'
    (Eventually.of_forall fun x => (p188_l49 _ 0 x).1.symm)
  exact ⟨z d (fun c => tendsto_atBot_add_const_right atBot (-c) tendsto_id),
    z j.2 (fun c => tendsto_atTop_add_const_right atTop (-c) tendsto_id)⟩
abbrev ConvolutionVanishesAtBothEnds := @exercise_5_5_14_b

end Lebl.BasicAnalysis1.Chapter05
