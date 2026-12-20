import Trench.IntroductionToRealAnalysis.Chapter03.LogScales

noncomputable section
namespace Trench.IntroductionToRealAnalysis.Chapter03
open Lebl.BasicAnalysis1.Chapter05 Set Filter Real
open Lebl.BasicAnalysis1.Chapter04 (DerivativesOn)
open scoped Topology
variable {f g : ℝ → ℝ} {L p : ℝ}

theorem positive_ends :
    EndsAt f (Ioi 0) 1 L ↔ SplitLimit f (Ioi 0) (𝓝[>] 0) atTop 1 L := by
  have A (G : ℝ → ℝ) (l : ℝ) :
      Edge (Ioi 0) (· ≥ ·) G l ↔ Tendsto G (𝓝[>] 0) (𝓝 l) := by
    refine edge_iff self_mem_nhdsWithin (fun x hx => ?_) (fun u hu => ?_)
    · filter_upwards [Ioc_mem_nhdsGT (show 0 < x from hx)] with y hy using hy.2
    obtain ⟨d,h,k⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hu
    obtain ⟨z,i,j⟩ := exists_between (mem_Ioi.mp h)
    exact ⟨z,mem_Ioi.mpr i,fun _ hx e => k ⟨hx,lt_of_le_of_lt e j⟩⟩
  have B (G : ℝ → ℝ) (l : ℝ) :
      Edge (Ioi 0) (· ≤ ·) G l ↔ Tendsto G atTop (𝓝 l) := by
    refine edge_iff (Ioi_mem_atTop _) (fun x _ => eventually_ge_atTop x) (fun u hu => ?_)
    obtain ⟨d,h⟩ := mem_atTop_sets.mp hu
    exact ⟨max d 1,mem_Ioi.mpr (zero_lt_one.trans_le (le_max_right _ _)),fun _ _ e => h _ ((le_max_left _ _).trans e)⟩
  simp only [EndsAt,SplitLimit,definition_3_4_3,A,B,mem_Ioi,zero_lt_one,true_and]

theorem origin_ends : EndsAt f (Ioc 0 1) 1 L ↔ AtLeft f 0 1 L := by
  have e : (1:ℝ) ∈ Ioc 0 1 := ⟨zero_lt_one,le_rfl⟩
  constructor
  · rintro ⟨h,l,u,i,j,rfl⟩
    have T := (closed_edge e (R := (· ≤ ·)) (fun _ hx => hx.2)
      (fun _ hx z => le_antisymm hx.2 z)).mp j
    rw [← T,(point f 1).2,add_zero]
    exact ⟨zero_lt_one,fun x hx => h x hx 1 e hx.2,(left_iff zero_lt_one).mp i⟩
  rintro ⟨_,i,t⟩
  exact ⟨fun x hx y hy w => theorem_3_3_8 (i x hx) le_rfl w hy.2,L,0,
    (left_iff zero_lt_one).mpr t,(closed_edge e (R := (· ≤ ·)) (fun _ hx => hx.2)
      (fun _ hx z => le_antisymm hx.2 z)).mpr (point f 1).2,(add_zero _).symm⟩

theorem reciprocal_change (C : ContinuousOn f (Ioc 0 1))
    (E : ∀ t ≥ 1, f (1/t)*(1/t^2) = g t) :
    AtLeft f 0 1 L ↔ HasTail g 1 L := by
  let F := fun t : ℝ => 1/t
  have D : DerivativesOn F (fun t => -(1/t^2)) (Ici 1) := by
    intro t ht
    have e : 0 < t := zero_lt_one.trans_le (show 1 ≤ t from ht)
    simpa [F,one_div,neg_div] using! ((hasDerivAt_id' t).inv e.ne').hasDerivWithinAt
      (s := Ici 1)
  have i : LocalOn (fun t => -(1/t^2)) (Ici 1) := local_cont ordConnected_Ici
    (by intro x hx; have e := zero_lt_one.trans_le (mem_Ici.mp hx); fun_prop (disch := positivity))
  have m : AntitoneOn F (Ici 1) := fun _ hx _ _ e =>
    one_div_le_one_div_of_le (zero_lt_one.trans_le hx) e
  have A : MapsTo F (Ici 1) (Ioc 0 1) := fun t ht =>
    ⟨one_div_pos.mpr (zero_lt_one.trans_le ht),by simpa [F] using m (mem_Ici.mpr le_rfl) ht ht⟩
  have B : SurjOn F (Ici 1) (Ioc 0 1) := fun y hy =>
    ⟨1/y,(le_div_iff₀ hy.1).mpr (by simpa using hy.2),by simp [F]⟩
  have W := theorem_3_4_13 (a := 1) (L := L) ordConnected_Ici (local_cont ordConnected_Ioc C)
    D i (.inr m) A B (mem_Ici.mpr le_rfl)
  have H : EqOn (fun t => f (F t)*|-(1/t^2)|) g (Ici 1) := by
    intro t ht
    dsimp only; rw [abs_neg,abs_of_nonneg (by positivity : 0 ≤ (1:ℝ)/t^2)]
    exact E t ht
  rw [ends_congr H (mem_Ici.mpr le_rfl) ordConnected_Ici,p174_l39 (infEnd 1),show F 1 = 1 by simp [F],
    origin_ends] at W
  exact W.symm.trans ⟨fun k => ⟨fun _ e => k.1 _ (mem_Ici.mpr le_rfl) _ (mem_Ici.mpr e) e,k.2⟩,
    fun k => ⟨fun _ hx _ hy e => theorem_3_3_8 (k.1 _ hy) hx e le_rfl,k.2⟩⟩

theorem example_3_4_17 (q : ℝ) :
    (∀ L, AtLeft (fun x => x^q) 0 1 L ↔ HasTail (kernel (q+2)) 1 L) ∧
    (Origin (fun x => x^q) 1 ↔ -1 < q) := by
  have H (L : ℝ) : AtLeft (fun x => x^q) 0 1 L ↔ HasTail (kernel (q+2)) 1 L := by
    apply reciprocal_change (fun x hx =>
      (continuousAt_rpow_const x q (.inl hx.1.ne')).continuousWithinAt)
    intro t ht
    have e : 0 < t := zero_lt_one.trans_le (show 1 ≤ t from ht)
    rw [kernel,rpow_add e,rpow_two,one_div,inv_rpow e.le]; simp [div_eq_mul_inv,mul_comm]
  refine ⟨H,⟨fun ⟨L,h⟩ => ?_,fun e => ?_⟩⟩
  · have z := (conv_power _).mp ⟨L,((H L).mp h).2⟩; linarith
  exact ⟨_,(H _).mpr (upperPower (by linarith))⟩
abbrev ReciprocalChangeUnitesThePowerTests := example_3_4_17 -- 175:26-43

def AbsLeft (f : ℝ → ℝ) := Origin f 1 ∧ Origin (fun t => |f t|) 1
def CondLeft (f : ℝ → ℝ) := Origin f 1 ∧ ¬ Origin (fun t => |f t|) 1

theorem exercise_3_4_25_a (p : ℝ) :
    let f := fun t : ℝ => t^p*sin (1/t)
    (AbsLeft f ↔ -1 < p) ∧ (CondLeft f ↔ -2 < p ∧ p ≤ -1) := by
  intro f
  let g := fun t => sin t*kernel (p+2) t
  have C : ContinuousOn f (Ioc 0 1) := by
    intro x hx
    have e := hx.1
    exact ((continuousAt_rpow_const x p (.inl e.ne')).mul (continuous_sin.continuousAt.comp
      (continuousAt_const.div continuousAt_id e.ne'))).continuousWithinAt
  have E (t : ℝ) (ht : 1 ≤ t) : f (1/t)*(1/t^2) = g t := by
    have e : 0 < t := zero_lt_one.trans_le (show 1 ≤ t from ht)
    unfold f g kernel
    rw [one_div_one_div,rpow_add e,rpow_two,one_div,inv_rpow e.le]
    simp [div_eq_mul_inv]; ring
  have I := local_cont ordConnected_Ici (continuous_sin.continuousOn.mul (rp_cont (p+2)))
  have A : Origin f 1 ↔ 0 < p+2 := by
    rw [← (example_3_4_14 (p+2)).1]
    exact exists_congr fun _ => (reciprocal_change C E).trans
      ⟨fun t => t.2,fun t => ⟨fun _ e => I _ (mem_Ici.mpr le_rfl) _ (mem_Ici.mpr e) e,t⟩⟩
  have B : Origin (fun t => |f t|) 1 ↔ 1 < p+2 := by
    rw [← example_3_4_13,Absolute,definition_3_4_8]
    refine Iff.trans ?_ (and_iff_right I).symm
    exact exists_congr fun _ => (reciprocal_change C.abs (g := fun t => |g t|)
      (fun t ht => by rw [← E t ht,abs_mul (f (1/t)),abs_of_nonneg (by positivity : 0 ≤ (1:ℝ)/t^2)])).trans
        ⟨fun t => t.2,fun t => ⟨fun _ e => local_abs I _ (mem_Ici.mpr le_rfl) _ (mem_Ici.mpr e) e,t⟩⟩
  simp only [AbsLeft,CondLeft,A,B,not_lt]
  constructor
  · exact ⟨fun h => by linarith [h.2],fun h => ⟨by linarith,by linarith⟩⟩
  exact ⟨fun h => ⟨by linarith [h.1],by linarith [h.2]⟩,
    fun h => ⟨by linarith [h.1],by linarith [h.2]⟩⟩
abbrev ReciprocalSineBothConvergenceClasses := exercise_3_4_25_a -- 179:16-22

theorem exercise_3_4_25_b (p : ℝ) :
    let f := fun x : ℝ => |log x|^p
    ((∃ L, EndsAt (fun x => |f x|) (Ioo 0 1) (exp (-1)) L) ↔ -1 < p) ∧
    ¬ ((∃ L, EndsAt f (Ioo 0 1) (exp (-1)) L) ∧
      ¬ ∃ L, EndsAt (fun x => |f x|) (Ioo 0 1) (exp (-1)) L) := by
  intro f
  have E : (fun x => |f x|) = f :=
    funext fun x => abs_of_nonneg (rpow_nonneg (abs_nonneg _) p)
  rw [E]
  refine ⟨?_,fun t => t.2 t.1⟩
  have H : ContinuousOn f (Ioo 0 1) := fun _ hx =>
    ((continuousAt_log hx.1.ne').abs.rpow_const
      (.inl (abs_pos.mpr (log_neg hx.1 hx.2).ne).ne')).continuousWithinAt
  have B : SurjOn (fun t => exp (-t)) (Ioi 0) (Ioo 0 1) :=
    fun x hx => ⟨-log x,neg_pos.mpr (log_neg hx.1 hx.2),by dsimp only; rw [neg_neg,exp_log hx.1]⟩
  have D : DerivativesOn (fun t => exp (-t)) (fun t => -exp (-t)) (Ioi 0) :=
    fun x _ => by simpa using (hasDerivAt_id' x).neg.exp.hasDerivWithinAt (s := Ioi 0)
  rw [← exercise_3_4_9_c]
  apply exists_congr
  intro L
  rw [← theorem_3_4_13 ordConnected_Ioi (local_cont ordConnected_Ioo H) D
    (local_cont ordConnected_Ioi (by fun_prop)) (.inr (fun _ _ _ _ e => exp_le_exp.mpr (neg_le_neg e)))
    (fun _ hx => ⟨exp_pos _,exp_lt_one_iff.mpr (neg_neg_of_pos hx)⟩) B
    (show (1:ℝ) ∈ Ioi 0 from mem_Ioi.mpr zero_lt_one),← positive_ends]
  apply ends_congr _ (mem_Ioi.mpr zero_lt_one) ordConnected_Ioi
  intro t ht
  simp [f,abs_of_pos (show 0 < t from ht),abs_of_pos (exp_pos _)]
abbrev LogMomentIsGammaIntegral := exercise_3_4_25_b -- 179:23-26

end Trench.IntroductionToRealAnalysis.Chapter03
