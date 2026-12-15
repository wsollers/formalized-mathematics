import Zorich.MathematicalAnalysis1.Chapter04.Monotonicity

namespace Zorich.MathematicalAnalysis1.Chapter04
noncomputable section
open Filter Topology Set Function Chapter03 Real
variable {f g : ℝ → ℝ} {a b : ℝ}
local notation "I" => Icc (0:ℝ) 1

-- 188:34-36 exercise GraphCrossing | Opposite endpoint comparisons give an intersection.
theorem exercise_4_2_4_a (p : a ≤ b) (h : ContinuousOn f (Icc a b))
    (k : ContinuousOn g (Icc a b)) (u : f a < g a) (v : g b < f b) :
    ∃ x ∈ Icc a b, f x = g x := by
  obtain ⟨x,i,t⟩ := theorem_4_2_2 p (h.sub k)
    (mul_neg_of_neg_of_pos (sub_neg.mpr u) (sub_pos.mpr v))
  exact ⟨x,i,sub_eq_zero.mp t⟩

-- 188:37-38 exercise IntervalFixedPoint | Endpoint equality is allowed.
theorem exercise_4_2_4_b (h : ContinuousOn f I) (m : MapsTo f I I) :
    ∃ x ∈ I, f x = x := exists_mem_Icc_isFixedPt_of_mapsTo h zero_le_one m

-- 188:39-40 exercise CommutingWithoutCommonPoint | Two different contractions toward an omitted endpoint commute.
theorem exercise_4_2_4_c :
    let J := Ioo (0:ℝ) 1
    let u := fun x : ℝ => x/2
    let v := fun x : ℝ => x/3
    ContinuousOn u J ∧ ContinuousOn v J ∧ MapsTo u J J ∧ MapsTo v J J ∧
      Function.Commute u v ∧ ¬ ∃ x ∈ J, u x = x ∧ v x = x := by
  intro J u v
  refine ⟨continuousOn_id.div_const _,continuousOn_id.div_const _,?_,?_,?_,?_⟩
  · rintro x ⟨p,q⟩; unfold u; constructor <;> linarith
  · rintro x ⟨p,q⟩; unfold v; constructor <;> linarith
  · intro x; unfold u v; ring
  rintro ⟨x,h,e,_⟩; unfold u at e; linarith [h.1]

-- 188:41-41 exercise FixedFreeLine | Translation by one.
theorem exercise_4_2_4_d : Continuous (fun x : ℝ => x+1) ∧ ∀ x : ℝ, x+1 ≠ x :=
  ⟨continuous_id.add continuous_const,fun x => by linarith⟩

-- 188:42-42 exercise FixedFreeOpenInterval | Halving has no fixed point in the open unit interval.
theorem exercise_4_2_4_e : ContinuousOn (fun x : ℝ => x/2) (Ioo 0 1) ∧
    MapsTo (fun x => x/2) (Ioo (0:ℝ) 1) (Ioo 0 1) ∧ ∀ x ∈ Ioo (0:ℝ) 1, x/2 ≠ x :=
  ⟨exercise_4_2_4_c.1,exercise_4_2_4_c.2.2.1,fun x i => by linarith [i.1]⟩

-- 189:4-5 exercise ClosedIntervalRange | The exact endpoints of the range are the attained extrema.
theorem exercise_4_2_5 (p : a ≤ b) (h : ContinuousOn f (Icc a b)) :
    f '' Icc a b = Icc (sInf (f '' Icc a b)) (sSup (f '' Icc a b)) := h.image_Icc p

lemma orbitOrder (m : MapsTo f I I) (u : MonotoneOn f I) {x : ℝ} (i : x ∈ I) :
    Monotone (fun n => f^[n] x) ∨ Antitone (fun n => f^[n] x) := by
  rcases le_total x (f x) with p|p
  · left; apply monotone_nat_of_le_succ
    intro n
    induction n with
    | zero => exact p
    | succ n ih =>
      rw [iterate_succ_apply' f (n+1),iterate_succ_apply' f n x]
      rw [iterate_succ_apply' f n x] at ih
      exact u (m.iterate n i) (m (m.iterate n i)) ih
  right; apply antitone_nat_of_succ_le
  intro n
  induction n with
  | zero => exact p
  | succ n ih =>
    rw [iterate_succ_apply' f (n+1),iterate_succ_apply' f n x]
    rw [iterate_succ_apply' f n x] at ih
    exact u (m (m.iterate n i)) (m.iterate n i) ih

-- 189:6-14 exercise FiniteOrderRigidity | A positive identity iterate gives injectivity, then a trapped monotone orbit.
theorem exercise_4_2_6_a (h : ContinuousOn f I) (m : MapsTo f I I)
    (l : f 0 = 0) (r : f 1 = 1) {n : ℕ} (p : 0 < n) (e : ∀ x ∈ I, f^[n] x = x) :
    ∀ x ∈ I, f x = x := by
  have j : InjOn f I := by
    intro x i y k w
    rw [← e x i,← e y k]
    cases n with
    | zero => omega
    | succ n => rw [iterate_succ_apply,iterate_succ_apply,w]
  have u := h.strictMonoOn_of_injOn_Icc zero_le_one (by rw [l,r]; norm_num) j
  intro x i
  rcases orbitOrder m u.monotoneOn i with q|q
  · exact le_antisymm ((q (show 1 ≤ n from p)).trans_eq (e x i)) (q (Nat.zero_le 1))
  exact le_antisymm (q (Nat.zero_le 1)) ((e x i).symm.trans_le (q (show 1 ≤ n from p)))

-- 188:43-44 exercise EndpointInvolution | Specialize rigidity to the second iterate.
theorem exercise_4_2_4_f (h : ContinuousOn f I) (m : MapsTo f I I) (l : f 0 = 0)
    (r : f 1 = 1) (e : ∀ x ∈ I, f (f x) = x) : ∀ x ∈ I, f x = x :=
  exercise_4_2_6_a h m l r (show 0 < 2 by decide) e

-- 189:15-18 exercise MonotoneOrbit | Every starting value has a limiting fixed point, including stationary starts.
theorem exercise_4_2_6_b (h : ContinuousOn f I) (m : MapsTo f I I) (u : MonotoneOn f I)
    {x : ℝ} (i : x ∈ I) : ∃ y ∈ I, f y = y ∧ Tendsto (fun n => f^[n] x) atTop (𝓝 y) := by
  have k : range (fun n => f^[n] x) ⊆ I := range_subset_iff.mpr fun n => m.iterate n i
  have v : ∃ y, Tendsto (fun n => f^[n] x) atTop (𝓝 y) := by
    rcases orbitOrder m u i with q|q
    · exact (theorem_3_1_5 q).1.mpr (bddAbove_Icc.mono k)
    exact (p109_l16 q).1.mpr (bddBelow_Icc.mono k)
  obtain ⟨y,t⟩ := v
  have j : ∀ᶠ n : ℕ in atTop, f^[n] x ∈ I := Eventually.of_forall fun n => m.iterate n i
  have w := isClosed_Icc.mem_of_tendsto t j
  refine ⟨y,w,tendsto_nhds_unique ((h y w).tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨t,j⟩)) ?_,t⟩
  exact (t.comp (tendsto_add_atTop_nat 1)).congr fun n => iterate_succ_apply' _ _ _

lemma meshGain (h : ContinuousOn f I) (e : f 0 = f 1) {n : ℕ} (p : 0 < n) :
    ∃ x ∈ Icc (0:ℝ) (1-1/n), f (x+1/n) ≤ f x := by
  have z : (0:ℝ) < n := by exact_mod_cast p
  by_contra! k
  have step (i : ℕ) (hi : i < n) : f (i/n : ℝ) < f (((i+1:ℕ):ℝ)/n) := by
    have b : (i:ℝ)+1 ≤ n := by exact_mod_cast Nat.succ_le_of_lt hi
    have q := k ((i:ℝ)/n) ⟨by positivity,by
      rw [le_sub_iff_add_le,← add_div,div_le_iff₀ z]; linarith⟩
    simpa [add_div] using q
  have v (j : ℕ) (hj : j ≤ n) : f 0 ≤ f (j/n : ℝ) := by
    induction j with
    | zero => simp
    | succ j ih => exact (ih (by omega)).trans (step j hj).le
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero p.ne'
  have t := (v j (by omega)).trans_lt (step j (Nat.lt_succ_self _))
  rw [div_self z.ne',e] at t
  exact lt_irrefl _ t

-- 189:19-22 exercise ReciprocalChords | On the n-step mesh there are increments of both weak signs.
theorem exercise_4_2_7_a (h : ContinuousOn f I) (e : f 0 = f 1) (n : ℕ) (p : 0 < n) :
    ∃ x ∈ I, x+1/(n:ℝ) ∈ I ∧ f x = f (x+1/n) := by
  obtain ⟨x,i,u⟩ := meshGain h e p
  obtain ⟨y,j,v⟩ := meshGain h.neg (congrArg Neg.neg e) p
  let J := Icc (0:ℝ) (1-1/n)
  have k : J ⊆ I := Icc_subset_Icc le_rfl (sub_le_self _ (by positivity))
  have m : MapsTo (fun x => x+1/(n:ℝ)) J I := by
    intro z hz; exact ⟨add_nonneg hz.1 (by positivity),le_sub_iff_add_le.mp hz.2⟩
  have t : ContinuousOn (fun z => f (z+1/n)-f z) J :=
    (h.comp (continuousOn_id.add continuousOn_const) m).sub (h.mono k)
  obtain ⟨z,w,q⟩ := isPreconnected_Icc.intermediate_value i j t
    (show (0:ℝ) ∈ Icc (f (x+1/n)-f x) (f (y+1/n)-f y) from
      ⟨sub_nonpos.mpr u,sub_nonneg.mpr (neg_le_neg_iff.mp v)⟩)
  exact ⟨z,k w,m w,(sub_eq_zero.mp q).symm⟩

-- 189:23-25 exercise NonreciprocalChords | A periodic cosine plus a nonzero linear drift closes at one but never after the proposed positive length.
theorem exercise_4_2_7_b (l : ℝ) (p : 0 < l) (h : ∀ n : ℕ, 0 < n → l ≠ 1/(n:ℝ)) :
    ∃ g : ℝ → ℝ, ContinuousOn g I ∧ g 0 = g 1 ∧ ∀ x ∈ I, x+l ∈ I → g x ≠ g (x+l) := by
  let c := 2*π/l
  have k : cos c ≠ 1 := by
    intro w
    obtain ⟨z,e⟩ := (cos_eq_one_iff c).mp w
    have u : (z:ℝ) = 1/l := by
      apply mul_right_cancel₀ (show (2:ℝ)*π ≠ 0 by positivity)
      rw [e]; unfold c; ring
    have v : (0:ℝ) < z := by rw [u]; exact one_div_pos.mpr p
    have s : (0:ℤ) < z := by exact_mod_cast v
    apply h z.toNat (by omega)
    rw [show (z.toNat:ℝ) = z by exact_mod_cast Int.toNat_of_nonneg s.le,u,one_div_one_div]
  refine ⟨fun x => cos (c*x) + x*(1-cos c),by fun_prop,by simp <;> ring,fun x _ _ w => ?_⟩
  have t : c*(x+l) = c*x+2*π := by unfold c; field_simp <;> ring
  dsimp only at w
  rw [t,cos_add_two_pi] at w
  have z := mul_ne_zero p.ne' (sub_ne_zero.mpr (Ne.symm k))
  exact z (by linarith)

abbrev GraphCrossing := @exercise_4_2_4_a
abbrev IntervalFixedPoint := @exercise_4_2_4_b
abbrev CommutingWithoutCommonPoint := @exercise_4_2_4_c
abbrev FixedFreeLine := @exercise_4_2_4_d
abbrev FixedFreeOpenInterval := @exercise_4_2_4_e
abbrev ClosedIntervalRange := @exercise_4_2_5
abbrev FiniteOrderRigidity := @exercise_4_2_6_a
abbrev EndpointInvolution := @exercise_4_2_4_f
abbrev MonotoneOrbit := @exercise_4_2_6_b
abbrev ReciprocalChords := @exercise_4_2_7_a
abbrev NonreciprocalChords := @exercise_4_2_7_b

end
end Zorich.MathematicalAnalysis1.Chapter04
