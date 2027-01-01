import Wilansky.TopologyForAnalysis.Chapter08.LineModels

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter08
open Set Topology

-- Two injective real curves that return to their value at zero in both directions
-- have homeomorphic images.
theorem imagesAgree {f g : ℝ → ℝ × ℝ} (cf : Continuous f) (cg : Continuous g)
    (jf : Function.Injective f) (jg : Function.Injective g)
    (lf : Filter.Tendsto f (Filter.cocompact ℝ) (𝓝 (f 0)))
    (lg : Filter.Tendsto g (Filter.cocompact ℝ) (𝓝 (g 0))) : Nonempty (range f ≃ₜ range g) := by
  have extend {h : ℝ → ℝ × ℝ} (ch : Continuous h)
      (lh : Filter.Tendsto h (Filter.cocompact ℝ) (𝓝 (h 0))) :
      ∃ H : OnePoint ℝ → range h, Continuous H ∧ Function.Surjective H ∧
        (∀ x : ℝ, (H x).val = h x) ∧ (H OnePoint.infty).val = h 0 := by
    let G : OnePoint ℝ → ℝ × ℝ := fun p => p.elim (h 0) h
    have cG : Continuous G := by
      rw [continuous_iff_continuousAt]
      intro p
      induction p with
      | infty =>
        rw [OnePoint.continuousAt_infty',Filter.coclosedCompact_eq_cocompact]
        exact lh
      | coe x => exact OnePoint.continuousAt_coe.mpr ch.continuousAt
    have hit : ∀ p, G p ∈ range h := by
      intro p
      induction p with
      | infty => exact ⟨0,rfl⟩
      | coe x => exact ⟨x,rfl⟩
    exact ⟨fun p => ⟨G p,hit p⟩,cG.subtype_mk _,by rintro ⟨_,x,rfl⟩; exact ⟨x,rfl⟩,
      fun _ => rfl,rfl⟩
  obtain ⟨F,cF,sF,valF,infF⟩ := extend cf lf
  obtain ⟨G,cG,sG,valG,infG⟩ := extend cg lg
  let e : range f ≃ range g := (Equiv.ofInjective f jf).symm.trans (Equiv.ofInjective g jg)
  have match' : ∀ p, e (F p) = G p := by
    intro p
    obtain ⟨x,hx,gx⟩ : ∃ x : ℝ, (F p).val = f x ∧ (G p).val = g x := by
      induction p with
      | infty => exact ⟨0,infF,infG⟩
      | coe x => exact ⟨x,valF x,valG x⟩
    have : F p = Equiv.ofInjective f jf x := Subtype.ext hx
    rw [this]
    apply Subtype.ext
    simp [e,gx]
  have quotient : IsQuotientMap F := cF.isClosedMap.isQuotientMap cF sF
  have ce : Continuous e := quotient.continuous_iff.mpr (by
    rw [show e ∘ F = G from funext match']; exact cG)
  haveI : CompactSpace (range f) := sF.compactSpace cF
  exact ⟨ce.homeoOfEquivCompactToT2⟩

def FigureEight : Set (ℝ × ℝ) :=
  {p | (p.1-1)^2 + p.2^2 = 1 ∨ (p.1+1)^2 + p.2^2 = 1}

private def trace (x : ℝ) : ℝ × ℝ :=
  (2*x*|x|/(x^4-x^2+1),2*x*(x^2-1)/(x^4-x^2+1))

private theorem traceDenominator (x : ℝ) : 0 < x^4-x^2+1 := by nlinarith [sq_nonneg (x^2-1/2)]

private theorem traceContinuous : Continuous trace := by
  unfold trace
  exact ((by fun_prop : Continuous fun x : ℝ => 2*x*|x|).div (by fun_prop)
    fun x => (traceDenominator x).ne').prodMk
    ((by fun_prop : Continuous fun x : ℝ => 2*x*(x^2-1)).div (by fun_prop)
    fun x => (traceDenominator x).ne')

private theorem traceSign (x : ℝ) : (0 < (trace x).1 ↔ 0 < x) ∧ ((trace x).1 < 0 ↔ x < 0) := by
  have pos := traceDenominator x
  rcases lt_trichotomy x 0 with h | h | h
  · have : (trace x).1 < 0 := div_neg_of_neg_of_pos (by nlinarith [abs_pos.mpr h.ne]) pos
    exact ⟨⟨fun t => (lt_asymm t this).elim,fun t => (lt_asymm t h).elim⟩,fun _ => h,fun _ => this⟩
  · subst h; simp [trace]
  · have : 0 < (trace x).1 := div_pos (by positivity) pos
    exact ⟨⟨fun _ => h,fun _ => this⟩,fun t => (lt_asymm t this).elim,fun t => (lt_asymm t h).elim⟩

private theorem traceSlope (x : ℝ) : |x| * (trace x).2 = (x^2-1) * (trace x).1 := by
  simp only [trace]; ring

private theorem traceInjective : Function.Injective trace := by
  intro x y same
  have sx := traceSign x
  have sy := traceSign y
  have mx := traceSlope x
  have my := traceSlope y
  rw [same] at sx mx
  rcases lt_trichotomy x 0 with h | h | h
  · have hy := sy.2.mp (sx.2.mpr h)
    have hn := sx.2.mpr h
    rw [abs_of_neg h] at mx
    rw [abs_of_neg hy] at my
    have : (x-y)*(x*y+1)*(trace y).1 = 0 := by linear_combination (-y)*mx + x*my
    have p : 0 < x*y+1 := by nlinarith
    rcases mul_eq_zero.mp this with h | h
    · exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right p.ne')
    · exact (hn.ne h).elim
  · rcases lt_trichotomy y 0 with k | k | k
    · exact (((sx.2.mp (sy.2.mpr k)).ne h)).elim
    · exact h.trans k.symm
    · exact (((sx.1.mp (sy.1.mpr k)).ne' h)).elim
  · have hy := sy.1.mp (sx.1.mpr h)
    have hn := sx.1.mpr h
    rw [abs_of_pos h] at mx
    rw [abs_of_pos hy] at my
    have : (x-y)*(x*y+1)*(trace y).1 = 0 := by linear_combination (-y)*mx + x*my
    have p : 0 < x*y+1 := by nlinarith
    rcases mul_eq_zero.mp this with h | h
    · exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right p.ne')
    · exact (hn.ne' h).elim

private theorem traceCircle {x : ℝ} (h : 0 ≤ x) : ((trace x).1-1)^2 + (trace x).2^2 = 1 := by
  have := (traceDenominator x).ne'
  simp only [trace,abs_of_nonneg h]
  rw [div_sub_one this,div_pow,div_pow,← add_div,div_eq_iff (pow_ne_zero 2 this)]
  ring

private theorem traceNeg (x : ℝ) : trace (-x) = -trace x := by
  ext <;> simp [trace] <;> ring

private theorem traceOnto {p : ℝ × ℝ} (h : (p.1-1)^2 + p.2^2 = 1) : p ∈ range trace := by
  have low : 0 ≤ p.1 := by nlinarith [sq_nonneg p.1,sq_nonneg p.2]
  rcases low.eq_or_lt with zero | pos
  · refine ⟨0,?_⟩
    rw [← zero] at h
    have : p.2 = 0 := by nlinarith [sq_nonneg p.2]
    ext <;> simp [trace,← zero,this]
  let m := p.2/p.1
  let r := √(m^2+4)
  have square : r^2 = m^2+4 := Real.sq_sqrt (by positivity)
  have big : 0 < r := Real.sqrt_pos.mpr (by positivity)
  let x := (m+r)/2
  have xpos : 0 < x := by
    have : -m < r := by
      by_contra! bad
      nlinarith
    show 0 < (m+r)/2
    linarith
  have equation : x^2-1 = m*x := by
    show ((m+r)/2)^2-1 = m*((m+r)/2)
    linear_combination square/4
  have height : p.2 = m*p.1 := by simp only [m]; field_simp
  have den : x^4-x^2+1 = x^2*(1+m^2) := by linear_combination (x^2-1+m*x)*equation
  have first : p.1*(1+m^2) = 2 := by
    apply mul_left_cancel₀ pos.ne'
    rw [height] at h
    linear_combination h
  have unit : (1+m^2) ≠ 0 := by positivity
  have value : p.1 = 2/(1+m^2) := by rw [eq_div_iff unit]; exact first
  refine ⟨x,?_⟩
  ext
  · simp only [trace,abs_of_pos xpos,den,value]
    field_simp
  · simp only [trace,den,equation,height,value]
    field_simp

private theorem traceRange : range trace = FigureEight := by
  ext p
  constructor
  · rintro ⟨x,rfl⟩
    rcases le_total 0 x with h | h
    · exact .inl (traceCircle h)
    · right
      have := traceCircle (neg_nonneg.mpr h)
      rw [traceNeg] at this
      simp only [Prod.fst_neg,Prod.snd_neg] at this
      linear_combination this
  · rintro (h | h)
    · exact traceOnto h
    · obtain ⟨x,hx⟩ := traceOnto (p := -p) (by
        simp only [Prod.fst_neg,Prod.snd_neg]; linear_combination h)
      exact ⟨-x,by rw [traceNeg,hx,neg_neg]⟩

private theorem decay {f : ℝ → ℝ} {C : ℝ} (bound : ∀ x, 1 ≤ |x| → |f x| ≤ C/|x|) :
    Filter.Tendsto f (Filter.cocompact ℝ) (𝓝 0) := by
  have large : Filter.Tendsto (fun x : ℝ => |x|) (Filter.cocompact ℝ) Filter.atTop :=
    tendsto_norm_cocompact_atTop
  apply squeeze_zero_norm' _ (large.const_div_atTop C)
  filter_upwards [large.eventually_ge_atTop 1] with x hx
  exact bound x hx

private theorem traceLimit : Filter.Tendsto trace (Filter.cocompact ℝ) (𝓝 (trace 0)) := by
  rw [show trace 0 = (0,0) by simp [trace]]
  apply Filter.Tendsto.prodMk_nhds
  · apply decay (C := 4)
    intro x hx
    have pos := traceDenominator x
    have sq : x^2 = |x|^2 := (sq_abs x).symm
    have four : x^4 = |x|^4 := by rw [show x^4 = (x^2)^2 by ring,sq]; ring
    rw [abs_div,abs_of_pos pos,abs_mul,abs_mul,abs_abs,abs_two,div_le_div_iff₀ pos (by linarith),four,sq]
    generalize |x| = a at hx
    nlinarith [sq_nonneg (a^2-1),mul_nonneg (mul_nonneg (by linarith : 0 ≤ a) (by linarith : 0 ≤ a)) (sq_nonneg (a-1)),sq_nonneg (a^2-a)]
  · apply decay (C := 4)
    intro x hx
    have pos := traceDenominator x
    have sq : x^2 = |x|^2 := (sq_abs x).symm
    have four : x^4 = |x|^4 := by rw [show x^4 = (x^2)^2 by ring,sq]; ring
    have gap : |x^2-1| = |x|^2-1 := by rw [abs_of_nonneg (by nlinarith),sq]
    rw [abs_div,abs_of_pos pos,abs_mul,abs_mul,gap,abs_two,div_le_div_iff₀ pos (by linarith),four,sq]
    generalize |x| = a at hx
    nlinarith [sq_nonneg (a^2-1),sq_nonneg (a^2)]

theorem problem_8_2_101_simple_corrected :
    -- "figure 8", not a simple closed curve: changed because of Errata Wilansky-042.
    Nonempty (range (fun x => (RationalCoordinate 1 x,RationalCoordinate 2 x)) ≃ₜ FigureEight) := by
  have regular (k : ℕ+) : Continuous (RationalCoordinate k) :=
    continuous_id.div (by fun_prop) fun x => by
      have : (0:ℝ) < k.val := by exact_mod_cast k.pos
      positivity
  have limit (k : ℕ+) :
      Filter.Tendsto (RationalCoordinate k) (Filter.cocompact ℝ) (𝓝 (RationalCoordinate k 0)) := by
    rw [show RationalCoordinate k 0 = 0 by simp [RationalCoordinate,problem_8_2_101_def]]
    apply decay (C := 1)
    intro x hx
    have positive : (0:ℝ) < k.val := by exact_mod_cast k.pos
    have pos : 0 < (k.val:ℝ)+x^2 := by positivity
    change |x/((k.val:ℝ)+x^2)| ≤ 1/|x|
    rw [abs_div,abs_of_pos pos,div_le_div_iff₀ pos (by linarith),← sq_abs x]
    nlinarith
  rw [← traceRange]
  exact imagesAgree ((regular 1).prodMk (regular 2)) traceContinuous problem_8_2_101_injective
    traceInjective ((limit 1).prodMk_nhds (limit 2)) traceLimit
abbrev RationalCoordinateImageIsAFigureEight := problem_8_2_101_simple_corrected

end Wilansky.TopologyForAnalysis.Chapter08
