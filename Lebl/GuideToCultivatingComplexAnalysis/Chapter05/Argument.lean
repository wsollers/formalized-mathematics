import Lebl.GuideToCultivatingComplexAnalysis.Chapter05.Divisors

noncomputable section
namespace Lebl.GuideToCultivatingComplexAnalysis.Chapter05
open Set Filter Metric Complex Chapter01 Chapter02 Chapter03 Chapter04
open scoped Topology
variable {p : ℂ} {f g h : ℂ → ℂ} {U S T : Set ℂ} {A : List (ℤ × Track U)}

def logDensity (f h : ℂ → ℂ) (z : ℂ) := h z * (deriv f z / f z)
def ld (f : ℂ → ℂ) (z : ℂ) := deriv f z / f z

lemma regularLD (a : p ∈ Good f) : AnalyticAt ℂ (ld f) p :=
  a.1.deriv.div a.1 a.2

lemma centeredSimple (p : ℂ) : SimpleZero (fun z => z-p) p := by
  have a : AnalyticAt ℂ (fun z => z-p) p := analyticAt_id.sub analyticAt_const
  exact ⟨one_pos,a,by simpa using a.analyticOrderAt_eq_one_of_zero_deriv_ne_zero (sub_self p) (by simp)⟩

theorem p137_l58 (m : MeromorphicAt f p) (n : meromorphicOrderAt f p ≠ ⊤)
    (a : AnalyticAt ℂ h p) :
    Res (logDensity f h) p = (multiplicity f p : ℂ)*h p := by
  let j := multiplicity f p
  obtain ⟨g,b,c,e⟩ := (meromorphicOrderAt_ne_top_iff m).mp n
  let G := fun z => h z * (deriv g z / g z)
  let H := fun z => (j:ℂ)*h z
  let X := fun z => z-p
  have u : AnalyticAt ℂ G p := a.mul (b.deriv.div b c)
  have v : AnalyticAt ℂ H p := analyticAt_const.mul a
  have i : Isolated (H/X) p :=
    (v.meromorphicAt.div (centeredSimple p).2.1.meromorphicAt).eventually_analyticAt.mono
      fun _ k => k.differentiableAt
  have E : logDensity f h =ᶠ[𝓝[≠] p] G + H/X := by
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds
      (eventually_eventually_nhds.mpr (eventually_nhdsWithin_iff.mp e)),
      self_mem_nhdsWithin,b.eventually_analyticAt.filter_mono nhdsWithin_le_nhds,
      (b.continuousAt.eventually (isOpen_ne.mem_nhds c)).filter_mono nhdsWithin_le_nhds]
      with z ez nz bz cz
    have E : f =ᶠ[𝓝 z] fun y => (y-p)^j*g y := by
      filter_upwards [ez,isOpen_ne.mem_nhds (show z ≠ p from nz)] with y u w
      exact u w
    have x : z-p ≠ 0 := sub_ne_zero.mpr nz
    have D := ((hasDerivAt_zpow j (z-p) (.inl x)).comp z
      ((hasDerivAt_id' z).sub_const p)).mul bz.differentiableAt.hasDerivAt
    have L := (D.congr_of_eventuallyEq E).deriv
    simp only [logDensity,L,E.eq_of_nhds,Pi.add_apply,Pi.div_apply,G,H,X,
      zpow_sub₀ x,zpow_one,Function.comp_apply]
    field_simp [zpow_ne_zero j x]
    <;> ring
  rw [resCongr E,proposition_5_3_3 u i,proposition_5_3_5 v (centeredSimple p)]
  simp [H,X,j]
abbrev LogDerivativeResidue := @p137_l58

theorem theorem_5_4_1 (o : IsOpen U) (a : Cycle A) (n : NullIn A U)
    (d : WithPoles f U S) (t : trace A ⊆ Good f) (l : Holomorphic h U) :
    τ⁻¹ * Along A (logDensity f h) =
      ∑ z ∈ support f (core A), Winding A z * ((multiplicity f z : ℂ)*h z) := by
  obtain ⟨V,s,v,b,N,e,_⟩ := exercise_5_4_2 o a n d t
  have F := exercise_5_4_1 a n d t
  have H (z) : z ∈ support f (core A) ↔ z ∈ V \ Good f := by rw [e]; exact memSupport F
  have M : ↑(support f (core A)) ⊆ V := fun z hz => ((H z).mp hz).1
  have T : trace A ⊆ V \ ↑(support f (core A)) := fun z hz =>
    ⟨b hz,fun j => ((H z).mp j).2 (t hz)⟩
  rw [theorem_5_3_2 _ v s M a N T (f := logDensity f h) (by
    intro z hz
    have G : z ∈ Good f := by_contra fun j => hz.2 ((H z).mpr ⟨hz.1,j⟩)
    exact (l z (s hz.1)).mul (regularLD G).differentiableAt)]
  apply Finset.sum_congr rfl
  intro z hz
  have j := ((memSupport F).mp hz).1
  rw [p137_l58 (goodMeromorphic d z (coreSub n j)) (noFlatCore a n (goodMeromorphic d) t j)
    (analytic o l z (coreSub n j))]
abbrev WeightedArgumentPrinciple := @theorem_5_4_1

theorem p136_l29 (o : IsOpen U) (a : Cycle A) (n : NullIn A U)
    (d : WithPoles f U S) (t : trace A ⊆ Good f) :
    τ⁻¹ * Along A (ld f) =
      ∑ z ∈ support f (core A), Winding A z * (multiplicity f z : ℂ) := by
  have H := theorem_5_4_1 o a n d t (h := fun _ => 1) (fun _ _ => differentiableAt_const _)
  unfold logDensity at H
  unfold ld
  simpa using H
abbrev ArgumentPrinciple := @p136_l29

lemma filledDefects (a : UnitCycle A) (t : trace A ⊆ Good f) :
    core A \ Good f = Filled A \ Good f := by
  ext z
  constructor
  · rintro ⟨h,b⟩
    have i : z ∉ trace A := fun k => b (t k)
    exact ⟨⟨i,(a.2 _ i).resolve_left fun e => h ⟨i,e⟩⟩,b⟩
  exact fun h => ⟨fun j => zero_ne_one (j.2.symm.trans h.1.2),h.2⟩

lemma filledSupport (a : UnitCycle A) (t : trace A ⊆ Good f) :
    support f (core A) = support f (Filled A) := by
  unfold support
  rw [filledDefects a t]

theorem p137_l06 (o : IsOpen U) (a : UnitCycle A) (n : NullIn A U)
    (d : WithPoles f U S) (t : trace A ⊆ Good f) :
    τ⁻¹ * Along A (ld f) = (count f (Filled A) : ℂ) := by
  have b := exercise_5_4_1 a.1 n d t
  rw [filledDefects a t] at b
  rw [p136_l29 o a.1 n d t,filledSupport a t,count,Int.cast_sum]
  exact Finset.sum_congr rfl fun z hz => by rw [((memSupport b).mp hz).1.2,one_mul]
abbrev NetCount := @p137_l06

lemma goodTrace (o : IsOpen U) (d : Holomorphic f U) (n : ∀ z ∈ trace A, f z ≠ 0) :
    trace A ⊆ Good f := fun z hz => ⟨analytic o d _ (traceSubset A hz),n _ hz⟩

theorem p138_l08 (o : IsOpen U) (a : UnitCycle A) (n : NullIn A U)
    (d : Holomorphic f U) (t : ∀ z ∈ trace A, f z ≠ 0) (k : ℕ) :
    τ⁻¹ * Along A (fun z => z^k * (deriv f z / f z)) =
      ∑ z ∈ support f (Filled A), (multiplicity f z : ℂ)*z^k := by
  have T := goodTrace o d t
  have b := exercise_5_4_1 a.1 n (withoutPoles o d) T
  rw [filledDefects a T] at b
  have H := theorem_5_4_1 o a.1 n (withoutPoles o d) T
    (h := fun z => z^k) (fun _ _ => differentiableAt_fun_id.pow _)
  rw [filledSupport a T] at H
  exact H.trans (Finset.sum_congr rfl fun z hz => by rw [((memSupport b).mp hz).1.2,one_mul])
abbrev ContourPowerSums := @p138_l08

theorem p138_l03 {x : ℂ} {j k : ℤ} (a : ‖x-j‖ < 1/2) (b : ‖x-k‖ < 1/2) : j = k := by
  have e : ‖((j-k:ℤ):ℂ)‖ < 1 := by
    rw [Int.cast_sub,← dist_eq_norm]
    rw [← dist_eq_norm,dist_comm] at a
    rw [← dist_eq_norm] at b
    linarith [dist_triangle (j:ℂ) x k]
  rw [Complex.norm_intCast] at e
  have l : |j-k| < 1 := by exact_mod_cast e
  rw [abs_lt] at l; omega
abbrev UniqueHalfUnitRounding := @p138_l03

lemma exactNearTrace (a : Cycle A) (c : ContinuousOn f (trace A)) (P : Primitive g f (trace A)) :
    Along A f = 0 := by
  classical
  obtain ⟨S,b⟩ := stopPoints A
  let Q := Lagrange.interpolate S id g
  let D := fun z => Q.derivative.eval z
  have h : Primitive (fun z => Q.eval z) D U := fun z _ => Q.hasDerivAt z
  have d : ContinuousOn D U := Q.derivative.continuous.continuousOn
  rw [← corollary_3_2_6 a d h]
  unfold Along p058_l90
  congr 1
  apply List.map_congr_left
  intro w hw
  have i : MapsTo w.2.curve (Icc w.2.start w.2.stop) (trace A) :=
    mapsTo_iff_image_subset.mpr (individualTrace hw)
  have e (z) (hz : z ∈ S) : Q.eval z = g z :=
    Lagrange.eval_interpolate_at_node g (injOn_id (s := (S:Set ℂ))) hz
  unfold Track.run
  rw [theorem_3_2_3 w.2.path i c P,theorem_3_2_3 w.2.path w.2.inside d h,
    e _ (b w hw).1,e _ (b w hw).2]

theorem p140_l30 {x y : ℂ} (h : ‖x-y‖ < ‖x‖+‖y‖) : x ≠ 0 ∧ y ≠ 0 ∧ x/y ∈ slitPlane := by
  have u : x ≠ 0 := by rintro rfl; simp at h
  have v : y ≠ 0 := by rintro rfl; simp at h
  refine ⟨u,v,?_⟩
  by_contra e
  rw [mem_slitPlane_iff] at e
  push Not at e
  have b : x/y = ((x/y).re:ℂ) := by apply Complex.ext <;> simp [e.2]
  have w : ‖x/y-1‖ = ‖x/y‖ + 1 := by
    rw [b,← ofReal_one,← ofReal_sub,norm_real,norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_nonpos (by linarith [e.1]),abs_of_nonpos e.1]
    ring
  rw [← div_self v,← sub_div,norm_div,div_eq_iff (norm_ne_zero_iff.mpr v),
    add_mul,norm_div,div_mul_cancel₀ _ (norm_ne_zero_iff.mpr v),one_mul] at w
  exact h.ne w
abbrev StrictTriangleAvoidsCut := @p140_l30

theorem theorem_5_4_2 (o : IsOpen U) (a : UnitCycle A) (n : NullIn A U)
    (d : WithPoles f U S) (e : WithPoles g U T) (t : trace A ⊆ Good f)
    (u : trace A ⊆ Good g) (b : ∀ z ∈ trace A, ‖f z-g z‖ < ‖f z‖+‖g z‖) :
    count f (Filled A) = count g (Filled A) := by
  have C : ContinuousOn (ld f) (trace A) := fun _ h => (regularLD (t h)).continuousAt.continuousWithinAt
  have D : ContinuousOn (ld g) (trace A) := fun _ h => (regularLD (u h)).continuousAt.continuousWithinAt
  have P : Primitive (fun z => log (f z/g z)) (fun z => ld f z-ld g z) (trace A) := by
    intro z hz
    have F := t hz
    have G := u hz
    convert! ((F.1.differentiableAt.hasDerivAt.div G.1.differentiableAt.hasDerivAt G.2).clog
      (p140_l30 (b z hz)).2.2) using 1
    unfold ld
    simp only [Pi.div_apply]
    field_simp [F.2,G.2]
    <;> ring
  have H := exactNearTrace a.1 (C.sub D) P
  rw [Pi.sub_def,alongDiff C D] at H
  apply Int.cast_injective (α := ℂ)
  rw [← p137_l06 o a n d t,← p137_l06 o a n e u,sub_eq_zero.mp H]
abbrev SymmetricRouche := @theorem_5_4_2

theorem corollary_5_4_3 (o : IsOpen U) (a : UnitCycle A) (n : NullIn A U)
    (d : Holomorphic f U) (e : Holomorphic g U)
    (b : ∀ z ∈ trace A, ‖f z-g z‖ < ‖f z‖+‖g z‖) :
    count f (Filled A) = count g (Filled A) :=
  theorem_5_4_2 o a n (withoutPoles o d) (withoutPoles o e)
    (goodTrace o d fun z hz => (p140_l30 (b z hz)).1)
    (goodTrace o e fun z hz => (p140_l30 (b z hz)).2.1) b
abbrev HolomorphicRouche := @corollary_5_4_3

theorem p139_l45 (o : IsOpen U) (a : UnitCycle A) (n : NullIn A U)
    (d : Holomorphic f U) (e : Holomorphic g U)
    (b : ∀ z ∈ trace A, ‖f z-g z‖ < ‖f z‖) :
    count f (Filled A) = count g (Filled A) :=
  corollary_5_4_3 o a n d e fun z hz => (b z hz).trans_le (le_add_of_nonneg_right (norm_nonneg _))
abbrev ClassicalRouche := @p139_l45

end Lebl.GuideToCultivatingComplexAnalysis.Chapter05
