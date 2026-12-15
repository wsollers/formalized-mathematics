import Zorich.MathematicalAnalysis1.Chapter08.Scaling
import Zorich.MathematicalAnalysis1.Chapter07.Global
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

namespace Zorich.MathematicalAnalysis1.Chapter08
noncomputable section
open Chapter07 Set Filter Topology Asymptotics Metric
variable {m : ℕ} {f : Point m → ℝ} {x h : Point m} {G : Set (Point m)}

def chord (x h : Point m) (t : ℝ) := x + t • h
lemma chord_deriv (x h : Point m) (t : ℝ) : HasDerivAt (chord x h) h t := by
  change HasDerivAt (fun t => x + t • h) h t
  simpa using (((hasDerivAt_id' t).smul_const h).const_add x)

-- 474:23-38 Assume continuity on the closed segment in G and differentiability only at its interior parameter values. The mean parameter lies strictly between zero and one.
theorem theorem_8_4_1 (hG : MapsTo (chord x h) (Icc 0 1) G) (hc : ContinuousOn f (chord x h '' Icc 0 1))
    (hd : ∀ t ∈ Ioo 0 1, DifferentiableAt ℝ f (chord x h t)) :
    ∃ t ∈ Ioo 0 1, chord x h t ∈ G ∧ f (x+h)-f x = fderiv ℝ f (chord x h t) h := by
  have c : ContinuousOn (f ∘ chord x h) (Icc 0 1) := hc.comp
    (fun t _ => (chord_deriv x h t).continuousAt.continuousWithinAt) (mapsTo_image _ _)
  obtain ⟨t,ht,e⟩ := exists_hasDerivAt_eq_slope _ (fun t => fderiv ℝ f (chord x h t) h)
    zero_lt_one c (fun t ht => (hd t ht).hasFDerivAt.comp_hasDerivAt t (chord_deriv x h t))
  exact ⟨t,ht,hG (Ioo_subset_Icc_self ht),by simpa [chord] using e.symm⟩

-- 475:4-50 The same interior parameter works in every term of the contraction.
theorem p475_l04 (hG : MapsTo (chord x h) (Icc 0 1) G) (hc : ContinuousOn f (chord x h '' Icc 0 1))
    (hd : ∀ t ∈ Ioo 0 1, DifferentiableAt ℝ f (chord x h t)) :
    ∃ t ∈ Ioo 0 1, f (x+h)-f x = ∑ i, definition_8_2_2 f (chord x h t) i * h i := by
  obtain ⟨t,ht,_,e⟩ := theorem_8_4_1 hG hc hd
  exact ⟨t,ht,e.trans ((proposition_8_2_2 (s := univ) univ_mem
    (hd t ht).hasFDerivAt.hasFDerivWithinAt).2 h)⟩

-- 475:57-476:21 Zero differential gives equal values on an open path-connected domain, including balls.
theorem corollary_8_4_1 (ho : IsOpen G) (hc : ∀ a ∈ G, ∀ b ∈ G, JoinedIn G a b)
    (hf : ∀ x ∈ G, HasFDerivAt f (0 : Point m →L[ℝ] ℝ) x) {y : Point m} (hx : x ∈ G) (hy : y ∈ G) : f x = f y :=
  ho.is_const_of_fderiv_eq_zero ((show IsPathConnected G from ⟨x,hx,hc x hx⟩).isConnected.isPreconnected)
    (fun z hz => (hf z hz).differentiableAt.differentiableWithinAt) (fun z hz => (hf z hz).fderiv) hx hy

abbrev partialAt (f : Point m → ℝ) (i : Fin m) (z : Point m) := definition_8_2_2 f z i
def axesExist (f : Point m → ℝ) (z : Point m) :=
  ∀ i, HasLineDerivAt ℝ f (partialAt f i z) z (p447_l32 i)

lemma shiftAxis {p : Point m} {v : Point m} {d t : ℝ}
    (hd : HasLineDerivAt ℝ f d (p + t • v) v) : HasDerivAt (fun r : ℝ => f (p+r • v)) d t := by
  unfold HasLineDerivAt at hd
  have q := hd.comp_of_eq t ((hasDerivAt_id' t).sub_const t) (by simp)
  simpa [Function.comp_def, sub_smul,← add_assoc,add_sub_assoc] using q

lemma unitMean {g d : ℝ → ℝ} (h : ∀ t ∈ Icc 0 1, HasDerivAt g (d t) t) :
    ∃ t ∈ Ioo 0 1, g 1 - g 0 = d t := by
  obtain ⟨t,ht,e⟩ := exists_hasDerivAt_eq_slope g d zero_lt_one
    (fun t ht => (h t ht).continuousAt.continuousWithinAt) (fun t ht => h t (Ioo_subset_Icc_self ht))
  exact ⟨t,ht,by simpa using e.symm⟩

-- 476:32-477:17 Successive coordinate steps stay close, with one mean point per nonzero step. A sum of absolute coordinate lengths bounds all excursions.
theorem p476_l32 (r ε : ℝ) (hr : 0 < r) (hε : 0 < ε)
    (hd : ∀ y ∈ ball x r, axesExist f y ∧ ∀ i, |partialAt f i y - partialAt f i x| < ε)
    (hh : ((m:ℝ)+1)*‖h‖ < r) (S : Finset (Fin m)) :
    |f (x + ∑ i ∈ S, h i • p447_l32 i) - f x - ∑ i ∈ S, partialAt f i x * h i| ≤
      S.card * (ε*‖h‖) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    let p := x + ∑ j ∈ S, h j • p447_l32 j
    let v := h i • p447_l32 i
    have b (t : ℝ) (ht : t ∈ Icc 0 1) : p+t • v ∈ ball x r := by
      have a : ‖∑ j ∈ S, h j • p447_l32 j‖ ≤ (m:ℝ)*‖h‖ := by
        apply (norm_sum_le _ _).trans
        calc
          _ ≤ ∑ _j ∈ S, ‖h‖ := Finset.sum_le_sum fun j _ => by
            simpa [norm_smul,p447_l32] using (p450_l25 h).1 j
          _ ≤ _ := by
            simp only [Finset.sum_const,nsmul_eq_mul]
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast (Finset.card_le_univ S).trans_eq (Fintype.card_fin m)) (norm_nonneg _)
      have u : ‖t • v‖ ≤ ‖h‖ := by
        rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1]
        exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans (by simpa [v,norm_smul,p447_l32] using (p450_l25 h).1 i)
      rw [mem_ball,dist_eq_norm,show p+t • v-x = (∑ j ∈ S, h j • p447_l32 j) + t • v by unfold p; abel]
      exact (norm_add_le _ _).trans_lt (by linarith)
    obtain ⟨t,ht,e⟩ := unitMean (g := fun t => f (p+t • v))
      (d := fun t => h i * partialAt f i (p+t • v)) (fun t ht => shiftAxis (((hd _ (b t ht)).1 i).smul (h i)))
    simp only [one_smul,zero_smul,add_zero] at e
    have a := mul_le_mul ((hd _ (b t (Ioo_subset_Icc_self ht))).2 i).le ((p450_l25 h).1 i) (abs_nonneg _) hε.le
    rw [← abs_mul] at a
    rw [Finset.sum_insert hi,Finset.sum_insert hi,Finset.card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one]
    rw [add_comm (h i • _),← add_assoc]
    change |f (p+v)-f x- _| ≤ _
    change |f p-f x- _| ≤ _ at ih
    rw [abs_le] at a ih ⊢; constructor <;> nlinarith [a.1,a.2,ih.1,ih.2]

-- 476:25-477:37 Only continuity at the center is needed if all partials exist throughout a neighborhood.
theorem theorem_8_4_2 (hd : ∀ᶠ y in 𝓝 x, axesExist f y) (hc : ∀ i, ContinuousAt (partialAt f i) x) :
    HasFDerivAt f (∑ i, partialAt f i x • (PiLp.proj 2 _ i : Point m →L[ℝ] ℝ)) x := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero,isLittleO_iff]
  intro c hpos
  let ε := c/((m:ℝ)+1)
  have he : 0 < ε := by unfold ε; positivity
  have e : ∀ᶠ y in 𝓝 x, ∀ i, |partialAt f i y - partialAt f i x| < ε :=
    eventually_all.mpr fun i => by
      simpa only [Real.dist_eq] using (tendsto_iff_dist_tendsto_zero.mp (hc i).tendsto).eventually (gt_mem_nhds he)
  obtain ⟨r,hr,b⟩ := Metric.mem_nhds_iff.mp (hd.and e)
  have t : Tendsto (fun h : Point m => ((m:ℝ)+1)*‖h‖) (𝓝 0) (𝓝 0) := by
    simpa using (show Continuous (fun h : Point m => ((m:ℝ)+1)*‖h‖) by fun_prop).continuousAt (x := 0) |>.tendsto
  filter_upwards [t.eventually (gt_mem_nhds hr)] with h hh
  have q := p476_l32 (f := f) (x := x) (h := h) r ε hr he (fun y hy => b hy) hh Finset.univ
  simp only [p447_l39,Finset.card_univ,Fintype.card_fin] at q
  simp only [ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,PiLp.proj_apply,smul_eq_mul,Real.norm_eq_abs]
  apply q.trans
  have eq : ((m:ℝ)+1)*ε = c := by unfold ε; field_simp
  nlinarith [congrArg (fun a : ℝ => a*‖h‖) eq,mul_nonneg he.le (norm_nonneg h)]

-- 477:39-43 C¹ in the text requires existence and continuity of every first partial on the domain.
def p477_l39 (G : Set (Point m)) (f : Point m → ℝ) := (∀ x ∈ G, axesExist f x) ∧ ∀ i, ContinuousOn (partialAt f i) G

-- 477:39-41 Continuous partials throughout an open domain give total differentiability throughout.
theorem corollary_8_4_2 (ho : IsOpen G) (hf : p477_l39 G f) : DifferentiableOn ℝ f G := fun y hy =>
  (theorem_8_4_2 (eventually_of_mem (ho.mem_nhds hy) hf.1)
    (fun i => (hf.2 i y hy).continuousAt (ho.mem_nhds hy))).differentiableAt.differentiableWithinAt

-- 477:45-57 In ∂ji differentiate first with respect to i and then j.
abbrev p477_l45 (f : Point m → ℝ) (j i : Fin m) := partialAt (partialAt f i) j

-- 478:4-12 For an index word the rightmost differentiation acts first; existence is tracked separately.
def p478_l04 (f : Point m → ℝ) (w : List (Fin m)) := w.foldr (fun i g => partialAt g i) f

-- 478:48-479:40 The alternating rectangle increment equals side product times a mixed partial at an interior point. Interchanging i and j gives the second representation.
theorem p478_l48 (i j : Fin m) (a b : ℝ)
    (h : ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1,
      let p := x + s • (a • p447_l32 i) + t • (b • p447_l32 j)
      HasLineDerivAt ℝ f (partialAt f i p) p (p447_l32 i) ∧
      HasLineDerivAt ℝ (partialAt f i) (p477_l45 f j i p) p (p447_l32 j)) :
    ∃ s ∈ Ioo (0:ℝ) 1, ∃ t ∈ Ioo (0:ℝ) 1,
      f (x+a • p447_l32 i+b • p447_l32 j)-f (x+a • p447_l32 i)-f (x+b • p447_l32 j)+f x =
      a*b*p477_l45 f j i (x+s • (a • p447_l32 i)+t • (b • p447_l32 j)) := by
  let v := a • p447_l32 i
  let w := b • p447_l32 j
  have d (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      HasDerivAt (fun r : ℝ => f (x+t • w+r • v)) (a*partialAt f i (x+t • w+s • v)) s := by
    apply shiftAxis; simpa [v,w,add_right_comm] using ((h s hs t ht).1.smul a)
  obtain ⟨s,hs,e⟩ := unitMean (fun s hs => (d s hs 1 (by simp)).sub (d s hs 0 (by simp)))
  obtain ⟨t,ht,u⟩ := unitMean (g := fun t => partialAt f i (x+s • v+t • w))
    (d := fun t => b * p477_l45 f j i (x+s • v+t • w)) (fun t ht => shiftAxis
      ((h s (Ioo_subset_Icc_self hs) t ht).2.smul b))
  refine ⟨s,hs,t,ht,?_⟩
  simp only [Pi.sub_apply,one_smul,zero_smul,add_zero] at e u
  rw [add_right_comm x w v,add_right_comm x w (s • v)] at e
  unfold v w at e u
  linear_combination e + a*u

-- 478:13-19 Both mixed partials exist near the point and are continuous there at the center. No total second differential is assumed.
theorem theorem_8_4_3 (i j : Fin m) (hd : ∀ᶠ y in 𝓝 x, ∀ a b, (a=i ∧ b=j) ∨ (a=j ∧ b=i) →
    HasLineDerivAt ℝ f (partialAt f a y) y (p447_l32 a) ∧
    HasLineDerivAt ℝ (partialAt f a) (p477_l45 f b a y) y (p447_l32 b))
    (hu : ContinuousAt (p477_l45 f j i) x) (hv : ContinuousAt (p477_l45 f i j) x) :
    p477_l45 f j i x = p477_l45 f i j x := by
  by_contra ne
  let ε := dist (p477_l45 f j i x) (p477_l45 f i j x)/3
  have he : 0 < ε := div_pos (dist_pos.mpr ne) (by norm_num)
  obtain ⟨r,hr,H⟩ := Metric.mem_nhds_iff.mp (hd.and ((show ∀ᶠ y in 𝓝 x, p477_l45 f j i y ∈ ball (p477_l45 f j i x) ε from hu.preimage_mem_nhds (ball_mem_nhds _ he)).and
    (show ∀ᶠ y in 𝓝 x, p477_l45 f i j y ∈ ball (p477_l45 f i j x) ε from hv.preimage_mem_nhds (ball_mem_nhds _ he))))
  let d := r/3
  have pos : 0 < d := by unfold d; positivity
  have near (a b : Fin m) (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :=
    H (show x+s • (d • p447_l32 a)+t • (d • p447_l32 b) ∈ ball x r by
      rw [mem_ball,dist_eq_norm,add_assoc,add_sub_cancel_left]
      apply (norm_add_le _ _).trans_lt
      simp [norm_smul,p447_l32, abs_of_nonneg hs.1,abs_of_nonneg ht.1,abs_of_pos pos]
      nlinarith [hs.2,ht.2,show r = d*3 by unfold d; ring])
  obtain ⟨s,hs,t,ht,e⟩ := p478_l48 (x := x) (f := f) i j d d (fun s hs t ht =>
    (near i j s hs t ht).1 i j (Or.inl ⟨rfl,rfl⟩))
  obtain ⟨u,hu',v,hv',e'⟩ := p478_l48 (x := x) (f := f) j i d d (fun s hs t ht =>
    (near j i s hs t ht).1 j i (Or.inr ⟨rfl,rfl⟩))
  rw [add_right_comm x (d • p447_l32 j) (d • p447_l32 i),sub_right_comm] at e'
  have q := mul_left_cancel₀ (mul_ne_zero pos.ne' pos.ne') (e.symm.trans e')
  have a := (near i j s (Ioo_subset_Icc_self hs) t (Ioo_subset_Icc_self ht)).2.1
  have b := (near j i u (Ioo_subset_Icc_self hu') v (Ioo_subset_Icc_self hv')).2.2
  simp only [mem_preimage,mem_ball] at a b
  rw [q] at a
  have l := dist_triangle_left (p477_l45 f j i x) (p477_l45 f i j x)
    (p477_l45 f i j (x+u • (d • p447_l32 j)+v • (d • p447_l32 i)))
  unfold ε at a b; linarith only [a,b,l,dist_pos.mpr ne]

-- 479:63-65 Cᵏ includes order zero and every continuous partial through k with existence of each next derivative up to that order.
def p479_l63 (G : Set (Point m)) (k : ℕ) (f : Point m → ℝ) :=
  (∀ w : List (Fin m), w.length ≤ k → ContinuousOn (p478_l04 f w) G) ∧
  ∀ w : List (Fin m), w.length < k → ∀ z ∈ G, axesExist (p478_l04 f w) z

lemma smoothWords {n : ℕ} (ho : IsOpen G) (hf : ∀ x∈G, ContDiffAt ℝ n f x) :
    p479_l63 G n f := by
  have word (w : List (Fin m)) (j : ℕ) (h : w.length+j≤n) (x) (hx : x∈G) :
      ContDiffAt ℝ j (p478_l04 f w) x := by
    induction w generalizing j x with
    | nil => exact (hf _ hx).of_le (by simp at h;exact_mod_cast h)
    | cons i w ih =>
      have k (y) (hy : y∈G) := ih (j+1) (by simp at h;omega) y hy
      have c : ContDiffAt ℝ j (fun y => fderiv ℝ (p478_l04 f w) y (p447_l32 i)) x :=
        ((k x hx).fderiv_right (by simp)).clm_apply contDiffAt_const
      apply c.congr_of_eventuallyEq
      filter_upwards [ho.mem_nhds hx] with y hy
      exact (((k y hy).differentiableAt (by simp)).hasFDerivAt.hasLineDerivAt _).lineDeriv
  refine ⟨fun w h x hx => (word w 0 (by omega) x hx).continuousAt.continuousWithinAt,?_⟩
  intro w h y hy i
  have u := ((word w 1 (by omega) y hy).differentiableAt (by simp)).hasFDerivAt.hasLineDerivAt (p447_l32 i)
  unfold partialAt definition_8_2_2;rw [u.lineDeriv]; exact u

-- 479:67-480:7 Any permutation of a word of order at most k leaves its value unchanged throughout the domain.
theorem proposition_8_4_1 {k : ℕ} (ho : IsOpen G) (hf : p479_l63 G k f) {u v : List (Fin m)} (p : u.Perm v)
    (h : u.length ≤ k) : EqOn (p478_l04 f u) (p478_l04 f v) G := by
  induction p with
  | nil => exact fun _ _ => rfl
  | cons i p ih =>
    intro z hz
    have e := (ih (by simp at h; omega)).eventuallyEq_of_mem (ho.mem_nhds hz)
    exact e.lineDeriv_eq
  | swap i j l =>
    intro z hz
    simp only [List.length_cons] at h
    have c (a b) : ContinuousAt (p477_l45 (p478_l04 f l) b a) z :=
      (hf.1 (b::a::l) (by simp; omega) z hz).continuousAt (ho.mem_nhds hz)
    apply theorem_8_4_3 i j _ (c i j) (c j i)
    filter_upwards [ho.mem_nhds hz] with y hy
    intro a b _
    exact ⟨hf.2 l (by omega) y hy a,hf.2 (a::l) (by simp; omega) y hy b⟩
  | trans p q ih jh => exact (ih h).trans (jh (p.length_eq ▸ h))

abbrev SegmentMean := @theorem_8_4_1
abbrev CoordinateMean := @p475_l04
abbrev VanishingDifferential := @corollary_8_4_1
abbrev CoordinateTelescope := @p476_l32
abbrev ContinuousPartialsSuffice := @theorem_8_4_2
abbrev ContinuousAxes := @p477_l39
abbrev DifferentiableThroughout := @corollary_8_4_2
abbrev OrderedSecondPartial := @p477_l45
abbrev PartialWord := @p478_l04
abbrev MixedRectangle := @p478_l48
abbrev MixedSymmetry := @theorem_8_4_3
abbrev ContinuousPartialWords := @p479_l63
abbrev PermutationOfPartials := @proposition_8_4_1

end
end Zorich.MathematicalAnalysis1.Chapter08
