import Bartle.RealAnalysis.Chapter06.TurningPoints

namespace Bartle.RealAnalysis.Chapter06
noncomputable section
open Set Real Filter Topology Chapter05
variable {a b c x : ℝ} {f : ℝ → ℝ}

theorem noTurn (h : StrictMonoOn f (Icc a b)) (u : x ∈ Ioo a b) : ¬ IsLocalExtr f x := by
  have p : ∀ᶠ y in 𝓝 x, y ∈ Ioo a b := Ioo_mem_nhds u.1 u.2
  rintro (m|m)
  · obtain ⟨y,hy,v,e⟩ := (Filter.Eventually.and (self_mem_nhdsWithin : ∀ᶠ y in 𝓝[<] x, y < x)
      ((p.and m).filter_mono nhdsWithin_le_nhds)).exists
    exact (h (Ioo_subset_Icc_self v) (Ioo_subset_Icc_self u) hy).not_ge e
  obtain ⟨y,hy,v,e⟩ := (Filter.Eventually.and (self_mem_nhdsWithin : ∀ᶠ y in 𝓝[>] x, x < y)
    ((p.and m).filter_mono nhdsWithin_le_nhds)).exists
  exact (h (Ioo_subset_Icc_self u) (Ioo_subset_Icc_self v) hy).not_ge e

theorem noFallTurn (h : StrictAntiOn f (Icc a b)) (u : x ∈ Ioo a b) : ¬ IsLocalExtr f x := by
  intro H
  apply noTurn (f := fun t => -f t) (fun _ p _ q t => neg_lt_neg (h p q t)) u
  rcases H with h|h
  · exact Or.inr (h.mono fun _ v => neg_le_neg v)
  exact Or.inl (h.mono fun _ v => neg_le_neg v)

theorem closedValley (l : a < c) (r : c < b)
    (p : StrictAntiOn f (Icc a c)) (q : StrictMonoOn f (Icc c b)) :
    IsLocalMaxOn f (Icc a b) a ∧ IsLocalMinOn f (Icc a b) c ∧ IsLocalMaxOn f (Icc a b) b ∧
    ∀ x ∈ Icc a b, IsLocalExtrOn f (Icc a b) x → x = a ∨ x = c ∨ x = b := by
  refine ⟨?_,?_,?_,fun x hx m => ?_⟩
  · filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds l)] with y hy t
    exact p.antitoneOn (left_mem_Icc.mpr l.le) ⟨hy.1,le_of_lt t⟩ hy.1
  · exact eventually_mem_nhdsWithin.mono fun y hy => (le_total y c).elim
      (fun h => p.antitoneOn ⟨hy.1,h⟩ (right_mem_Icc.mpr l.le) h)
      (fun h => q.monotoneOn (left_mem_Icc.mpr r.le) ⟨h,hy.2⟩ h)
  · filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds r)] with y hy t
    exact q.monotoneOn ⟨le_of_lt t,hy.2⟩ (right_mem_Icc.mpr r.le) hy.2
  by_contra! H
  have u := lt_of_le_of_ne hx.1 H.1.symm
  have v := lt_of_le_of_ne hx.2 H.2.2
  have M := m.isLocalExtr (Icc_mem_nhds u v)
  exact H.2.1.lt_or_gt.elim (fun t => noFallTurn p ⟨u,t⟩ M) (fun t => noTurn q ⟨t,v⟩ M)

theorem exercise_6_2_3_a :
    let f := fun t : ℝ => |t^2-1|
    let I := Icc (-4:ℝ) 4
    (∀ t ∈ ({-1,1}:Set ℝ), IsLocalMinOn f I t) ∧
    (∀ t ∈ ({-4,0,4}:Set ℝ), IsLocalMaxOn f I t) ∧
    ∀ x ∈ I, IsLocalExtrOn f I x → x ∈ ({-4,-1,0,1,4}:Set ℝ) := by
  intro f I
  have L : StrictAntiOn f (Icc (-4) (-1)) := by
    rintro x ⟨_,h⟩ y ⟨_,k⟩ e; unfold f
    rw [abs_of_nonneg (by nlinarith : 0 ≤ y^2-1), abs_of_nonneg (by nlinarith : 0 ≤ x^2-1)]
    nlinarith
  have R : StrictMonoOn f (Icc 1 4) := by
    rintro x ⟨h,_⟩ y ⟨k,_⟩ e; unfold f
    rw [abs_of_nonneg (by nlinarith : 0 ≤ x^2-1), abs_of_nonneg (by nlinarith : 0 ≤ y^2-1)]
    nlinarith
  have M : StrictMonoOn f (Icc (-1) 0) := by
    rintro x ⟨a,b⟩ y ⟨c,d⟩ e; unfold f
    rw [abs_of_nonpos (by nlinarith : x^2-1 ≤ 0),abs_of_nonpos (by nlinarith : y^2-1 ≤ 0)]
    nlinarith
  have N : StrictAntiOn f (Icc 0 1) := by
    rintro x ⟨a,b⟩ y ⟨c,d⟩ e; unfold f
    rw [abs_of_nonpos (by nlinarith : y^2-1 ≤ 0),abs_of_nonpos (by nlinarith : x^2-1 ≤ 0)]
    nlinarith
  refine ⟨?_,?_,?_⟩
  · rintro t (rfl|rfl) <;> exact Eventually.of_forall fun t => by norm_num [f]
  · rintro t (rfl|rfl|rfl)
    · exact eventually_mem_nhdsWithin.mono fun t ht => by
        obtain ⟨a,b⟩ := ht; norm_num [f,abs_le]; constructor <;> nlinarith
    · exact (isLocalMax_of_mono_anti' (Icc_mem_nhdsLE (by norm_num)) (Icc_mem_nhdsGE (by norm_num))
        M.monotoneOn N.antitoneOn).filter_mono nhdsWithin_le_nhds
    exact eventually_mem_nhdsWithin.mono fun t ht => by
      obtain ⟨a,b⟩ := ht; norm_num [f,abs_le]; constructor <;> nlinarith
  rintro x ⟨a,b⟩ h
  simp only [mem_insert_iff,mem_singleton_iff]
  by_contra! e
  have m := h.isLocalExtr (Icc_mem_nhds (by grind) (by grind))
  by_cases t : x < -1
  · exact noFallTurn L ⟨by grind,t⟩ m
  by_cases u : x < 0
  · exact noTurn M ⟨by grind,u⟩ m
  by_cases v : x < 1
  · exact noFallTurn N ⟨by grind,v⟩ m
  exact noTurn R ⟨by grind,by grind⟩ m

theorem exercise_6_2_3_b :
    let g := fun x : ℝ => - (1-(oddRoot 3 (x-1))^2)
    IsLocalMaxOn g (Icc 0 2) 0 ∧ IsLocalMinOn g (Icc 0 2) 1 ∧ IsLocalMaxOn g (Icc 0 2) 2 ∧
    ∀ x ∈ Icc 0 2, IsLocalExtrOn g (Icc 0 2) x → x = 0 ∨ x = 1 ∨ x = 2 := by
  have h := (figure_5_6_7 (show Odd 3 from ⟨1,rfl⟩)).1
  have z : oddRoot 3 0 = 0 := by simpa using (p166_l15 (show Odd 3 from ⟨1,rfl⟩) 0).1
  apply closedValley zero_lt_one (by norm_num)
  · rintro x ⟨_,p⟩ y ⟨_,q⟩ l
    nlinarith [h (sub_lt_sub_right l 1),h.monotone (show y-1 ≤ 0 by linarith)]
  rintro x ⟨p,_⟩ y ⟨q,_⟩ l
  nlinarith [h (sub_lt_sub_right l 1),h.monotone (show 0 ≤ x-1 by linarith)]

theorem exercise_6_2_3_c :
    let g := fun x : ℝ => -(x*|x^2-12|)
    IsLocalMaxOn g (Icc (-2) 3) (-2) ∧ IsLocalMinOn g (Icc (-2) 3) 2 ∧ IsLocalMaxOn g (Icc (-2) 3) 3 ∧
    ∀ x ∈ Icc (-2) 3, IsLocalExtrOn g (Icc (-2) 3) x → x = -2 ∨ x = 2 ∨ x = 3 := by
  intro g
  have H (x : ℝ) (p : -2 < x) (q : x < 3) : deriv g x = 3*x^2-12 := by
    apply HasDerivAt.deriv
    have t : HasDerivAt (fun y => y^3-12*y) (3*x^2-12) x := by
      simpa [Pi.sub_def] using (p174_l11 x).sub ((hasDerivAt_id' x).const_mul 12)
    apply t.congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds p q] with y hy
    unfold g; rw [abs_of_neg (by nlinarith [hy.1,hy.2] : y^2-12 < 0)]; ring
  apply closedValley (by norm_num) (by norm_num)
  · apply strictAntiOn_of_deriv_neg (convex_Icc _ _) (by unfold g; fun_prop)
    rw [interior_Icc]; rintro x ⟨u,v⟩; rw [H x u (by linarith)]; nlinarith
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (by unfold g; fun_prop)
  rw [interior_Icc]; rintro x ⟨u,v⟩; rw [H x (by linarith) v]; nlinarith

theorem exercise_6_2_3_d :
    let g := fun x : ℝ => x*oddRoot 3 (x-8)
    IsLocalMaxOn g (Icc 0 9) 0 ∧ IsLocalMinOn g (Icc 0 9) 6 ∧ IsLocalMaxOn g (Icc 0 9) 9 ∧
    ∀ x ∈ Icc 0 9, IsLocalExtrOn g (Icc 0 9) x → x = 0 ∨ x = 6 ∨ x = 9 := by
  intro g
  let F := fun t : ℝ => t^4+8*t
  let u := fun x : ℝ => oddRoot 3 (x-8)
  have o : Odd 3 := ⟨1,rfl⟩
  have P (x) : u x ^ 3 = x-8 := (p166_l15 o _).2
  have m : StrictMono u := fun _ _ l => (figure_5_6_7 o).1 (sub_lt_sub_right l 8)
  have e : g = F ∘ u := by
    funext x; change x*u x = u x^4+8*u x; nlinarith [congrArg (· * u x) (P x)]
  have H (x : ℝ) : deriv F x = 4*x^3+8 := by
    simpa [F,Pi.add_def] using ((hasDerivAt_pow 4 x).add ((hasDerivAt_id' x).const_mul 8)).deriv
  have L : StrictAntiOn F (Iic (u 6)) := by
    apply strictAntiOn_of_deriv_neg (convex_Iic _) (by unfold F; fun_prop)
    rw [interior_Iic]; intro x h; rw [H]; linarith [P 6,o.strictMono_pow (show x < u 6 from h)]
  have R : StrictMonoOn F (Ici (u 6)) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici _) (by unfold F; fun_prop)
    rw [interior_Ici]; intro x h; rw [H]; linarith [P 6,o.strictMono_pow (show u 6 < x from h)]
  rw [e]
  exact closedValley (by norm_num) (by norm_num)
    (fun _ p _ q l => L (m.monotone p.2) (m.monotone q.2) (m l))
    (fun _ p _ q l => R (m.monotone p.1) (m.monotone q.1) (m l))

abbrev ClosedFoldedQuadratic := @exercise_6_2_3_a
abbrev TwoThirdsCusp := @exercise_6_2_3_b
abbrev CubicWithAbsoluteFactor := @exercise_6_2_3_c
abbrev CubeRootProduct := @exercise_6_2_3_d

end
end Bartle.RealAnalysis.Chapter06
