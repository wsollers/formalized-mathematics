import Tao.Analysis1.Chapter10.Powers
import Tao.Analysis1.Chapter06.Completeness
import Mathlib.Tactic.Choose

noncomputable section
namespace Tao.Analysis1.Chapter10
open Set Filter Chapter09
open scoped Topology

variable {X : Set ℝ} {x y a b c L M : ℝ} {f g F G : ℝ → ℝ}

theorem exercise_10_5_1_hint (k : HasSlope X g x M) (e : g x = 0) (n : M ≠ 0) :
    ∃ d : ℝ, 0 < d ∧ ∀ t ∈ (X ∩ Ioo (x-d) (x+d)) \ {x}, g t ≠ 0 := by
  obtain ⟨d,p,r⟩ := (proposition_10_1_7 k.1 k.2.1).mp k _ (half_pos (abs_pos.mpr n))
  refine ⟨d,p,fun t m z => ?_⟩
  have w := r t m.1.1 (abs_le.mpr ⟨by linarith [m.1.2.1],by linarith [m.1.2.2]⟩)
  rw [z,e,zero_add,zero_sub,abs_neg,abs_mul] at w
  exact (mul_lt_mul_of_pos_right (half_lt_self (abs_pos.mpr n))
    (abs_pos.mpr (sub_ne_zero.mpr m.2))).not_ge w
abbrev NewtonExcludesNearbyZeros := @exercise_10_5_1_hint

theorem proposition_10_5_1 (h : HasSlope X f x L) (k : HasSlope X g x M)
    (z : f x = 0) (e : g x = 0) (n : M ≠ 0) :
    ∃ d : ℝ, 0 < d ∧ (∀ t ∈ (X ∩ Ioo (x-d) (x+d)) \ {x}, g t ≠ 0) ∧
      HasValue ((X ∩ Ioo (x-d) (x+d)) \ {x}) (fun t => f t/g t) x (L/M) := by
  obtain ⟨d,p,w⟩ := exercise_10_5_1_hint k e n
  have s : (X ∩ Ioo (x-d) (x+d)) \ {x} = (X \ {x}) ∩ Ioo (x-d) (x+d) :=
    Set.ext fun _ => ⟨fun m => ⟨⟨m.1.1,m.2⟩,m.1.2⟩,fun m => ⟨⟨m.1.1,m.2⟩,m.1.2⟩⟩
  refine ⟨d,p,w,?_⟩
  rw [s] at w ⊢
  have u := (proposition_9_3_18 h.2.1 d p).mp h.2
  have v := (proposition_9_3_18 k.2.1 d p).mp k.2
  have q := proposition_9_3_14_div u v (fun t m => by
    rw [e,sub_zero]
    exact div_ne_zero (w t m) (sub_ne_zero.mpr m.1.2)) n
  apply (definition_9_3_6_iff q.1).mpr
  apply (valueT q).congr'
  filter_upwards [eventually_mem_nhdsWithin] with t m
  simp only [Pi.div_apply,z,e,sub_zero]
  exact div_div_div_cancel_right₀ (sub_ne_zero.mpr m.1.2) _ _
abbrev LHopitalAtMember := @proposition_10_5_1
abbrev exercise_10_5_1 := @proposition_10_5_1
abbrev FirstQuotientRuleProof := exercise_10_5_1

theorem p281_l48 :
    let g := fun t : ℝ => t^2-t
    g 0 = 0 ∧ HasSlope univ g 0 (-1) ∧ (1:ℝ) ∈ univ \ {0} ∧ g 1 = 0 := by
  intro g
  exact ⟨by norm_num [g],by simpa [g] using
    theorem_10_1_13_f (example_10_1_3 0) (wholeD.mpr (hasDerivAt_id' 0)),
    by norm_num,by norm_num [g]⟩
abbrev AnotherDenominatorZero := p281_l48

-- 281:22-23. The first rule applied to the differences gives the alternate limit proof.
theorem exercise_10_4_2_b_alternate (q : ℚ) :
    HasValue (Ioi 0 \ {1}) (fun t => (t^(q:ℝ)-1)/(t-1)) 1 (q:ℝ) := by
  have h := exercise_10_4_2_b_hint q
  have k := theorem_10_1_13_b (f := fun t => t) h.1 h.2.1 fun _ _ => rfl
  have u := theorem_10_1_13_a (f := fun _ => 1) h.1 h.2.1 ⟨1,fun _ _ => rfl⟩
  obtain ⟨d,p,_,v⟩ := proposition_10_5_1 (theorem_10_1_13_f h u) (theorem_10_1_13_f k u)
    (by simp) (by simp) (by norm_num)
  have s : (Ioi 0 ∩ Ioo (1-d) (1+d)) \ {1} = (Ioi 0 \ {1}) ∩ Ioo (1-d) (1+d) :=
    Set.ext fun _ => ⟨fun m => ⟨⟨m.1.1,m.2⟩,m.1.2⟩,fun m => ⟨⟨m.1.1,m.2⟩,m.1.2⟩⟩
  apply (proposition_9_3_18 h.2.1 d p).mpr
  simpa only [s,sub_zero,div_one] using v
abbrev RationalLimitViaLHopital := exercise_10_4_2_b_alternate

-- In the second rule F and G stand for actual derivatives on the closed
-- segment, including its endpoints. Work on the hull of either pair of points.
private theorem hull (m : c ∈ Icc a b) (n : x ∈ Icc a b) :
    Icc (min c x) (max c x) ⊆ Icc a b :=
  Icc_subset_Icc (le_min m.1 n.1) (max_le m.2 n.2)

private theorem zeroBetween (m : c ∈ Icc a b) (n : x ∈ Icc a b) (e : x ≠ c)
    (h : ∀ t ∈ Icc a b, HasSlope (Icc a b) f t (F t)) (r : f c = f x) :
    ∃ y ∈ Ioo (min c x) (max c x), F y = 0 := by
  have p : min c x < max c x := by
    rcases lt_or_gt_of_ne e with l|l
    · simpa [min_eq_right l.le,max_eq_left l.le] using l
    · simpa [min_eq_left l.le,max_eq_right l.le] using l
  have w : f (min c x) = f (max c x) := by
    rcases le_total c x with l|l
    · simpa [min_eq_left l,max_eq_right l] using r
    · simpa [min_eq_right l,max_eq_left l] using r.symm
  have d : DomainDifferentiable (Icc a b) f := fun t u _ => ⟨_,h t u⟩
  obtain ⟨y,v,z⟩ := remark_10_2_8 p (restrictD d (hull m n)) w
  have s := Ioo_subset_Icc_self.trans (hull m n)
  exact ⟨y,v,corollary_9_3_13 (exercise_10_1_1 (h y (s v)) s v (openCluster v)).2 z.2⟩

theorem p282_l32 (m : c ∈ Icc a b) (z : g c = 0)
    (k : ∀ t ∈ Icc a b, HasSlope (Icc a b) g t (G t)) (w : ∀ t ∈ Icc a b, G t ≠ 0) :
    ∀ x ∈ Icc a b \ {c}, g x ≠ 0 := by
  intro t u e
  obtain ⟨y,v,r⟩ := zeroBetween m u.1 u.2 k (z.trans e.symm)
  exact w y (hull m u.1 (Ioo_subset_Icc_self v)) r
abbrev RolleExcludesSecondZero := @p282_l32

theorem p282_l47 (m : c ∈ Icc a b) (n : x ∈ Icc a b) (z : f c = 0) (r : g c = 0)
    (h : ∀ t ∈ Icc a b, HasSlope (Icc a b) f t (F t))
    (k : ∀ t ∈ Icc a b, HasSlope (Icc a b) g t (G t)) :
    let H := fun t => f t*g x-g t*f x
    H c = 0 ∧ H x = 0 ∧ ContinuousOn H (Icc (min c x) (max c x)) ∧
    ∀ t ∈ Icc a b, HasSlope (Icc a b) H t (F t*g x-G t*f x) := by
  intro H
  have d (t : ℝ) (u : t ∈ Icc a b) : HasSlope (Icc a b) H t (F t*g x-G t*f x) := by
    have v (s : ℝ) := theorem_10_1_13_a (f := fun _ => s) u (h t u).2.1 ⟨s,fun _ _ => rfl⟩
    simpa [H] using theorem_10_1_13_f (theorem_10_1_13_d (h t u) (v (g x)))
      (theorem_10_1_13_d (k t u) (v (f x)))
  exact ⟨by simp [H,z,r],by simp [H,mul_comm],
    (corollary_10_1_12 (X := Icc a b) (f := H) fun t u _ => ⟨_,d t u⟩).mono (hull m n),d⟩
abbrev CrossProductAuxiliary := @p282_l47

theorem p283_l04 (m : c ∈ Icc a b) (z : f c = 0) (r : g c = 0)
    (h : ∀ t ∈ Icc a b, HasSlope (Icc a b) f t (F t))
    (k : ∀ t ∈ Icc a b, HasSlope (Icc a b) g t (G t)) (w : ∀ t ∈ Icc a b, G t ≠ 0)
    (n : x ∈ Icc a b \ {c}) :
    ∃ y ∈ Ioo (min c x) (max c x), y ∈ Icc a b \ {c} ∧ f x/g x = F y/G y := by
  obtain ⟨l,u,_,d⟩ := p282_l47 m n.1 z r h k
  obtain ⟨y,v,t⟩ := zeroBetween m n.1 n.2 d (l.trans u.symm)
  have j := hull m n.1 (Ioo_subset_Icc_self v)
  refine ⟨y,v,⟨j,?_⟩,(div_eq_div_iff (p282_l32 m r k w _ n) (w y j)).mpr ?_⟩
  · intro e
    have e' : y = c := e
    rcases le_total c x with q|q
    · exact v.1.ne ((min_eq_left q).trans e'.symm)
    · exact v.2.ne (e'.trans (max_eq_left q).symm)
  · change F y*g x-G y*f x = 0 at t
    linarith
abbrev InteriorRatioWitness := @p283_l04

theorem p283_l10 (u v : ℕ → ℝ) (t : Tendsto u atTop (𝓝 c))
    (m : ∀ j, v j ∈ Ioo (min c (u j)) (max c (u j))) : Tendsto v atTop (𝓝 c) :=
  Chapter06.corollary_6_4_14 (fun j => min c (u j)) v (fun j => max c (u j)) c
    (fun j => ⟨(m j).1.le,(m j).2.le⟩)
    (by simpa using (tendsto_const_nhds (x := c)).min t)
    (by simpa using (tendsto_const_nhds (x := c)).max t)
abbrev SqueezeInteriorWitnesses := @p283_l10

-- Term j is the source term numbered j+1. The input stream must approach c.
theorem p282_l46_corrected (m : c ∈ Icc a b) (z : f c = 0) (r : g c = 0)
    (h : ∀ t ∈ Icc a b, HasSlope (Icc a b) f t (F t))
    (k : ∀ t ∈ Icc a b, HasSlope (Icc a b) g t (G t)) (w : ∀ t ∈ Icc a b, G t ≠ 0)
    (lim : HasValue (Icc a b \ {c}) (fun t => F t/G t) c L)
    (u : ℕ → ℝ) (n : ∀ j, u j ∈ Icc a b \ {c}) (t : Tendsto u atTop (𝓝 c)) :
    Tendsto (fun j => f (u j)/g (u j)) atTop (𝓝 L) := by
  choose v p q e using fun j => p283_l04 m z r h k w (n j)
  exact (remark_9_3_10 lim v q (p283_l10 u v t p)).congr (fun j => (e j).symm)
abbrev RatioStreamAtCommonZero := @p282_l46_corrected

theorem p282_l46_counterexample :
    let X := Icc (0:ℝ) 1
    let f := fun t : ℝ => t^2
    let g : ℝ → ℝ := id
    let u := fun _ : ℕ => (1:ℝ)
    f 0 = 0 ∧ g 0 = 0 ∧
    (∀ t ∈ X, HasSlope X f t (2*t) ∧ HasSlope X g t 1 ∧ (1:ℝ) ≠ 0) ∧
    HasValue (Ioc 0 1) (fun t => 2*t/1) 0 0 ∧
    (∀ j, u j ∈ Ioc 0 1) ∧ Tendsto u atTop (𝓝 1) ∧
    ¬Tendsto (fun j => f (u j)/g (u j)) atTop (𝓝 0) := by
  intro X f g u
  have c : AdherentTo (Ioc 0 1) 0 := by
    rw [← Icc_sdiff_left]
    exact closedCluster zero_lt_one (left_mem_Icc.mpr zero_le_one)
  refine ⟨by norm_num [f],rfl,fun t m => ?_,(definition_9_3_6_iff c).mpr ?_,
    fun _ => ⟨one_pos,le_rfl⟩,tendsto_const_nhds,fun v => ?_⟩
  · have h := closedCluster zero_lt_one m
    exact ⟨exercise_10_1_1 (example_10_1_3 t) (subset_univ _) m h,
      theorem_10_1_13_b m h (fun _ _ => rfl),one_ne_zero⟩
  · have t : ContinuousWithinAt (fun t : ℝ => 2*t/1) (Ioc 0 1) 0 :=
      (show Continuous (fun t : ℝ => 2*t/1) by fun_prop).continuousWithinAt
    simpa using t.tendsto
  · have w : Tendsto (fun j => f (u j)/g (u j)) atTop (𝓝 1) := by
      simpa [u,f,g] using (tendsto_const_nhds (x := (1:ℝ)) (f := (atTop : Filter ℕ)))
    exact one_ne_zero (tendsto_nhds_unique w v)
abbrev WrongStreamCenter := p282_l46_counterexample

private theorem ratioOnSegment (m : c ∈ Icc a b) (z : f c = 0) (r : g c = 0)
    (h : ∀ t ∈ Icc a b, HasSlope (Icc a b) f t (F t))
    (k : ∀ t ∈ Icc a b, HasSlope (Icc a b) g t (G t)) (w : ∀ t ∈ Icc a b, G t ≠ 0)
    (lim : HasValue (Icc a b \ {c}) (fun t => F t/G t) c L) :
    (∀ x ∈ Icc a b \ {c}, g x ≠ 0) ∧ HasValue (Icc a b \ {c}) (fun t => f t/g t) c L :=
  ⟨p282_l32 m r k w,(exercise_9_3_1 lim.1).mpr (p282_l46_corrected m z r h k w lim)⟩

theorem proposition_10_5_2 (p : a < b) (z : f a = 0) (r : g a = 0)
    (h : ∀ t ∈ Icc a b, HasSlope (Icc a b) f t (F t))
    (k : ∀ t ∈ Icc a b, HasSlope (Icc a b) g t (G t)) (w : ∀ t ∈ Icc a b, G t ≠ 0)
    (lim : HasValue (Ioc a b) (fun t => F t/G t) a L) :
    (∀ x ∈ Ioc a b, g x ≠ 0) ∧ HasValue (Ioc a b) (fun t => f t/g t) a L := by
  rw [← Icc_sdiff_left] at lim ⊢
  exact ratioOnSegment (left_mem_Icc.mpr p.le) z r h k w lim
abbrev LHopitalRightEndpoint := @proposition_10_5_2

theorem remark_10_5_3_left (p : a < b) (z : f b = 0) (r : g b = 0)
    (h : ∀ t ∈ Icc a b, HasSlope (Icc a b) f t (F t))
    (k : ∀ t ∈ Icc a b, HasSlope (Icc a b) g t (G t)) (w : ∀ t ∈ Icc a b, G t ≠ 0)
    (lim : HasValue (Ico a b) (fun t => F t/G t) b L) :
    (∀ x ∈ Ico a b, g x ≠ 0) ∧ HasValue (Ico a b) (fun t => f t/g t) b L := by
  rw [← Icc_sdiff_right] at lim ⊢
  exact ratioOnSegment (right_mem_Icc.mpr p.le) z r h k w lim
abbrev LHopitalLeftEndpoint := @remark_10_5_3_left

theorem remark_10_5_3_both (m : c ∈ Ioo a b) (z : f c = 0) (r : g c = 0)
    (h : ∀ t ∈ Icc a b, HasSlope (Icc a b) f t (F t))
    (k : ∀ t ∈ Icc a b, HasSlope (Icc a b) g t (G t)) (w : ∀ t ∈ Icc a b, G t ≠ 0)
    (lim : HasValue (Icc a b \ {c}) (fun t => F t/G t) c L) :
    (∀ x ∈ Icc a b \ {c}, g x ≠ 0) ∧ HasValue (Icc a b \ {c}) (fun t => f t/g t) c L :=
  ratioOnSegment (Ioo_subset_Icc_self m) z r h k w lim
abbrev LHopitalInterior := @remark_10_5_3_both

end Tao.Analysis1.Chapter10
