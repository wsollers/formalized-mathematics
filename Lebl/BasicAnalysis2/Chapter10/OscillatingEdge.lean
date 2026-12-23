import Mathlib.Analysis.Real.Pi.Bounds
import Lebl.BasicAnalysis2.Chapter10.Green
import Lebl.BasicAnalysis1.Chapter04.Oscillation

noncomputable section
namespace Lebl.BasicAnalysis2.Chapter10
namespace OscillatingEdge

open Set Filter Real Chapter08 Chapter09
open Lebl.BasicAnalysis1.Chapter03 Lebl.BasicAnalysis1.Chapter04
open scoped Topology Classical

def crest (x : ℝ) := x^3 * wave x
def speed (x : ℝ) := 3*x^2 * wave x - x*cos (1/x)
def high (x : ℝ) := crest x * (1-x)
def low (x : ℝ) := -2*x^3 * (1-x)
def region := Strip 0 1 low high

lemma crestDeriv (x : ℝ) : HasDerivAt crest (speed x) x := by
  by_cases h : x = 0
  · subst x
    have flat := exercise_4_1_11 (f := wave) (g := fun x => x^3) (I := univ) (c := 0)
      (M := 1) (fun x _ => abs_sin_le_one _)
      (by simpa using ((hasDerivAt_id' (0:ℝ)).fun_pow 3).hasDerivWithinAt (s := univ))
      (by norm_num)
    simpa [crest,speed,mul_comm] using! hasDerivWithinAt_univ.mp flat
  apply (((hasDerivAt_id' x).fun_pow 3).fun_mul (waveDerivative h)).congr_deriv
  unfold speed
  norm_num
  field_simp
  ring

lemma speedContinuous : Continuous speed := by
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases h : x = 0
  · subst x
    have first := damp (S := univ) (c := 0) (u := fun x => 3*x^2) (v := wave)
      (by simpa using ((show Continuous (fun x : ℝ => 3*x^2) by fun_prop).continuousWithinAt
        (x := 0) (s := univ \ {0})).tendsto) (fun _ => abs_sin_le_one _)
    have second := damp (S := univ) (c := 0) (u := id) (v := fun x => cos (1/x))
      (tendsto_id.mono_left nhdsWithin_le_nhds) (fun _ => abs_cos_le_one _)
    rw [continuousAt_iff_punctured_nhds]
    unfold speed
    simpa [Limit,punct,Set.sdiff_eq] using first.sub second
  unfold speed wave
  fun_prop

lemma highSmooth : ContDiff ℝ 1 high := by
  have smooth : ContDiff ℝ 1 crest :=
    contDiff_one_iff_deriv.mpr ⟨fun x => (crestDeriv x).differentiableAt,
      (funext fun x => (crestDeriv x).deriv).symm ▸ speedContinuous⟩
  exact smooth.mul (contDiff_const.sub contDiff_id)

lemma lowSmooth : ContDiff ℝ 1 low := by unfold low; fun_prop

lemma gap {x : ℝ} (h : x ∈ Ioo (0 : ℝ) 1) : low x < high x := by
  have pos := h.1
  exact mul_lt_mul_of_pos_right
    ((mul_comm _ _).trans_lt (mul_lt_mul_of_pos_left
      (show -2 < wave x by unfold wave; linarith [neg_one_le_sin (1/x)]) (pow_pos pos 3)))
    (sub_pos.mpr h.2)


def path (t : ℝ) := if t ≤ 1 then plane t (low t) else plane (2-t) (high (2-t))

lemma outward {t : ℝ} (h : t ≤ 1) : path t = plane t (low t) := if_pos h
lemma returning {t : ℝ} (h : 1 ≤ t) : path t = plane (2-t) (high (2-t)) := by
  rcases h.eq_or_lt with rfl|lt
  · norm_num [path,low,high]
  exact if_neg lt.not_ge

lemma regularGraph {f g : ℝ → ℝ} (first : ContDiff ℝ 1 f) (second : ContDiff ℝ 1 g)
    (moves : ∀ x, deriv f x ≠ 0) {a b : ℝ} (ab : a < b) :
    Chapter09.Regular (fun t => plane (f t) (g t)) a b := by
  obtain ⟨df,cf⟩ := contDiff_one_iff_deriv.mp first
  obtain ⟨dg,cg⟩ := contDiff_one_iff_deriv.mp second
  refine ⟨ab,fun t => plane (deriv f t) (deriv g t),⟨?_,?_⟩,?_⟩
  · intro t _
    apply vectorWithin.mpr
    intro i; fin_cases i
    · exact (df t).hasDerivAt.hasDerivWithinAt
    exact (dg t).hasDerivAt.hasDerivWithinAt
  · apply continuousCoords.mpr
    intro i; fin_cases i
    · exact cf.continuousOn
    exact cg.continuousOn
  intro t _ zero
  exact moves t (congrArg (fun z : E 2 => z 0) zero)

lemma traversed : Pieces path 0 2 := by
  have out := regularGraph (f := fun x => x) contDiff_id lowSmooth
    (by simp) (show (0:ℝ) < 1 by norm_num)
  have back := regularGraph (f := fun x => 2-x) (by fun_prop)
    (highSmooth.comp (show ContDiff ℝ 1 (fun x : ℝ => 2-x) by fun_prop))
    (fun x => by rw [((hasDerivAt_id' x).const_sub 2).deriv]; norm_num) (show (1:ℝ) < 2 by norm_num)
  exact (out.pieces.congr (fun t ht => outward ht.2)).join
    (back.pieces.congr (fun t ht => returning ht.1))

lemma closes : ClosedPath path 0 2 := by
  rw [ClosedPath,p071_l37,outward (by norm_num),returning (by norm_num)]
  norm_num [low,high,crest]

lemma noCross {x y : ℝ} (hx : x ≤ 1) (hy : y ∈ Ioo (1:ℝ) 2)
    (same : path x = path y) : False := by
  rw [outward hx,returning hy.1.le] at same
  have eq : x = 2-y := congrArg (fun z : E 2 => z 0) same
  have vertical : low x = high (2-y) := congrArg (fun z : E 2 => z 1) same
  subst x
  exact (gap (x := 2-y) ⟨by linarith [hy.2],by linarith [hy.1]⟩).ne vertical

lemma simple : SimplePath path 0 2 := by
  refine Or.inr ⟨?_,closes⟩
  intro x hx y hy same
  rcases le_or_gt x 1 with a|a <;> rcases le_or_gt y 1 with b|b
  · rw [outward a,outward b] at same
    exact congrArg (fun z : E 2 => z 0) same
  · exact (noCross a ⟨b,hy.2⟩ same).elim
  · exact (noCross b ⟨a,hx.2⟩ same.symm).elim
  rw [returning a.le,returning b.le] at same
  have eq : 2-x = 2-y := congrArg (fun z : E 2 => z 0) same
  linarith

def loop : Loop := ⟨0,2,path,traversed,simple,closes⟩

def spread (u : ℝ × ℝ) : Plane := ![u.1,low u.1 + u.2 * (high u.1-low u.1)]

lemma continuousSpread : Continuous spread := by
  have c := lowSmooth.continuous
  have d := highSmooth.continuous
  apply continuous_pi
  intro i; fin_cases i
  · exact continuous_fst
  exact (c.comp continuous_fst).add
    (continuous_snd.mul ((d.comp continuous_fst).sub (c.comp continuous_fst)))

lemma coordinates (z : Plane) : ![z 0,z 1] = z := by ext i; fin_cases i <;> rfl

lemma imageSquare :
    spread '' (Ioo 0 1 ×ˢ Ioo 0 1) = region := by
  ext z
  constructor
  · rintro ⟨⟨x,u⟩,⟨hx,hu⟩,rfl⟩
    have positive := sub_pos.mpr (gap hx)
    change u ∈ Ioo (0:ℝ) 1 at hu
    exact ⟨hx,lt_add_of_pos_right _ (mul_pos hu.1 positive),
      by change low x + u * (high x-low x) < high x
         linarith [mul_lt_of_lt_one_left positive hu.2]⟩
  intro hz
  have diff := sub_pos.mpr (gap hz.1)
  refine ⟨(z 0,(z 1-low (z 0))/(high (z 0)-low (z 0))),⟨hz.1,
    div_pos (sub_pos.mpr hz.2.1) diff,(div_lt_one diff).mpr (sub_lt_sub_right hz.2.2 _)⟩,?_⟩
  simp only [spread,div_mul_cancel₀ _ diff.ne',add_sub_cancel,coordinates]

lemma regionOpen : IsOpen region := by
  have x : Continuous (fun p : Plane => p 0) := continuous_apply _
  have y : Continuous (fun p : Plane => p 1) := continuous_apply _
  exact (isOpen_Ioo.preimage x).inter ((isOpen_lt (lowSmooth.continuous.comp x) y).inter
    (isOpen_lt y (highSmooth.continuous.comp x)))

lemma regionBounds {z : Plane} (hz : z ∈ closure region) :
    z 0 ∈ Icc (0:ℝ) 1 ∧ z 1 ∈ Icc (low (z 0)) (high (z 0)) := by
  have x : Continuous (fun p : Plane => p 0) := continuous_apply _
  have y : Continuous (fun p : Plane => p 1) := continuous_apply _
  exact closure_minimal (s := region) (t := {p : Plane | p 0 ∈ Icc (0:ℝ) 1 ∧ p 1 ∈ Icc (low (p 0)) (high (p 0))}) (fun _ h => ⟨Ioo_subset_Icc_self h.1,h.2.1.le,h.2.2.le⟩)
    ((isClosed_Icc.preimage x).inter ((isClosed_le (lowSmooth.continuous.comp x) y).inter
      (isClosed_le y (highSmooth.continuous.comp x)))) hz

lemma edge {z : Plane} : z ∈ frontier region ↔
    z 0 ∈ Icc (0:ℝ) 1 ∧ (z 1 = low (z 0) ∨ z 1 = high (z 0)) := by
  rw [frontier,regionOpen.interior_eq]
  constructor
  · intro hz
    obtain ⟨hx,l,r⟩ := regionBounds hz.1
    refine ⟨hx,?_⟩
    by_contra! different
    have inner : z 0 ∈ Ioo (0:ℝ) 1 := by
      rcases hx.1.eq_or_lt with h|h
      · simp [← h,low,high,crest] at different l r
        exact (different (le_antisymm r l)).elim
      rcases hx.2.eq_or_lt with h'|h'
      · simp [h',low,high] at different l r
        exact (different (le_antisymm r l)).elim
      exact ⟨h,h'⟩
    exact hz.2 ⟨inner,l.lt_of_ne different.1.symm,r.lt_of_ne different.2⟩
  rintro ⟨hx,either⟩
  have near := (show MapsTo spread (Ioo 0 1 ×ˢ Ioo 0 1) region from
    fun p hp => imageSquare.subset (mem_image_of_mem _ hp)).closure continuousSpread
  rw [closure_prod_eq,closure_Ioo zero_ne_one] at near
  rcases either with e|e
  · refine ⟨?_,fun h => h.2.1.ne e.symm⟩
    have atLow := near (show (z 0,(0:ℝ)) ∈ Icc 0 1 ×ˢ Icc 0 1 from ⟨hx,left_mem_Icc.mpr zero_le_one⟩)
    simpa [spread,← e,coordinates] using atLow
  refine ⟨?_,fun h => h.2.2.ne e⟩
  have atHigh := near (show (z 0,(1:ℝ)) ∈ Icc 0 1 ×ˢ Icc 0 1 from ⟨hx,right_mem_Icc.mpr zero_le_one⟩)
  simpa [spread,← e,coordinates] using atHigh

lemma trace : frontier region = loop.trace := by
  ext z
  rw [edge]
  constructor
  · rintro ⟨hx,e|e⟩
    · refine ⟨z 0,show z 0 ∈ Icc (0:ℝ) 2 from ⟨hx.1,by linarith [hx.2]⟩,?_⟩
      change xy (path (z 0)) = z
      rw [outward hx.2,← e]
      exact coordinates z
    refine ⟨2-z 0,show 2-z 0 ∈ Icc (0:ℝ) 2 from ⟨by linarith [hx.2],by linarith [hx.1]⟩,?_⟩
    change xy (path (2-z 0)) = z
    rw [returning (by linarith [hx.2]),sub_sub_cancel,← e]
    exact coordinates z
  rintro ⟨t,ht,rfl⟩
  change t ∈ Icc (0:ℝ) 2 at ht
  change xy (path t) 0 ∈ Icc (0:ℝ) 1 ∧ _
  simp only [Function.comp_apply,loop]
  rcases le_total t 1 with h|h
  · rw [outward h]
    exact ⟨⟨ht.1,h⟩,Or.inl rfl⟩
  rw [returning h]
  exact ⟨show 2-t ∈ Icc (0:ℝ) 1 from ⟨by linarith [ht.2],by linarith⟩,Or.inr rfl⟩

lemma exterior : frontier region ⊆ closure (closure region)ᶜ := by
  intro z hz
  have cont : Continuous (fun t : ℝ => (![z 0,t] : Plane)) := by
    apply continuous_pi
    intro i; fin_cases i <;> simp <;> fun_prop
  rcases (edge.mp hz).2 with e|e
  · have below : MapsTo (fun t : ℝ => (![z 0,t] : Plane)) (Iio (z 1)) (closure region)ᶜ :=
      fun _ ht hit => (show _ < z 1 from ht).not_ge (e.trans_le (regionBounds hit).2.1)
    have limit := below.closure cont
    rw [closure_Iio] at limit
    simpa only [coordinates] using limit (self_mem_Iic : z 1 ∈ Iic (z 1))
  have above : MapsTo (fun t : ℝ => (![z 0,t] : Plane)) (Ioi (z 1)) (closure region)ᶜ :=
    fun _ ht hit => (show z 1 < _ from ht).not_ge ((regionBounds hit).2.2.trans_eq e.symm)
  have limit := above.closure cont
  rw [closure_Ioi] at limit
  simpa only [coordinates] using limit (self_mem_Ici : z 1 ∈ Ici (z 1))

theorem domain : PiecewiseDomain region := by
  have compact := ((isCompact_Icc (a := (0:ℝ)) (b := 1)).prod
    (isCompact_Icc (a := (0:ℝ)) (b := 1))).image continuousSpread
  have unit := isConnected_Ioo (show (0:ℝ) < 1 by norm_num)
  refine ⟨?_,?_,regionOpen,exterior,1,fun _ => loop,?_,?_⟩
  · rw [← imageSquare]
    exact compact.isBounded.subset (image_mono (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self))
  · rw [← imageSquare]
    exact (unit.prod unit).image _ continuousSpread.continuousOn
  · exact fun _ _ ne => (ne (Subsingleton.elim _ _)).elim
  rw [trace]
  exact Subset.antisymm (fun _ hz => mem_iUnion.mpr ⟨0,hz⟩) (iUnion_subset fun _ => Subset.rfl)

/-- Even allowing the cuts themselves to be omitted, the closure of one
horizontal strip cannot span a gap in the closed domain at height zero. -/
lemma span {s : Set Plane} (strip : TypeII s) (inside : s ⊆ closure region)
    {a b x : ℝ} (first : ![a,0] ∈ closure s) (last : ![b,0] ∈ closure s)
    (ax : a < x) (xb : x < b) : 0 ≤ high x := by
  obtain ⟨c,d,f,g,_,left,right,description⟩ := strip
  have member (z : Plane) :
      z ∈ s ↔ z 1 ∈ Ioo c d ∧ z 0 ∈ Ioo (f (z 1)) (g (z 1)) := by
    have swapped : (![![z 1,z 0] 1,![z 1,z 0] 0] : Plane) = z := coordinates z
    conv_lhs => rw [← swapped]
    exact Set.ext_iff.mp description ![z 1,z 0]
  have height : MapsTo (fun z : Plane => z 1) s (Icc c d) :=
    fun _ hz => Ioo_subset_Icc_self ((member _).mp hz).1
  have xCont : Continuous (fun z : Plane => z 0) := continuous_apply _
  have yCont : Continuous (fun z : Plane => z 1) := continuous_apply _
  have cHeight : MapsTo (fun z : Plane => z 1) (closure s) (Icc c d) := by
    simpa only [isClosed_Icc.closure_eq] using height.closure yCont
  have leftLimit := left.comp yCont.continuousOn cHeight
  have rightLimit := right.comp yCont.continuousOn cHeight
  have bounds : closure s ⊆ {z : Plane | z ∈ closure s ∧ f (z 1) ≤ z 0} :=
    closure_minimal (fun z hz => ⟨subset_closure hz,((member z).mp hz).2.1.le⟩)
      (isClosed_closure.isClosed_le leftLimit xCont.continuousOn)
  have bounds' : closure s ⊆ {z : Plane | z ∈ closure s ∧ z 0 ≤ g (z 1)} :=
    closure_minimal (fun z hz => ⟨subset_closure hz,((member z).mp hz).2.2.le⟩)
      (isClosed_closure.isClosed_le xCont.continuousOn rightLimit)
  have fx : f 0 < x := lt_of_le_of_lt (bounds first).2 ax
  have gx : x < g 0 := xb.trans_le (bounds' last).2
  have nearLeft : ∀ᶠ z in 𝓝[s] ![a,0], f (z 1) < x :=
    ((leftLimit _ first).mono subset_closure).tendsto.eventually (gt_mem_nhds fx)
  have nearRight : ∀ᶠ z in 𝓝[s] ![a,0], x < g (z 1) :=
    ((rightLimit _ first).mono subset_closure).tendsto.eventually (lt_mem_nhds gx)
  haveI := mem_closure_iff_nhdsWithin_neBot.mp first
  apply le_of_tendsto (show Tendsto (fun z : Plane => z 1) (𝓝[s] ![a,0]) (𝓝 0) from
    yCont.continuousWithinAt)
  filter_upwards [nearLeft,nearRight,self_mem_nhdsWithin] with z l r hz
  have here : ![x,z 1] ∈ s := (member _).mpr ⟨((member z).mp hz).1,l,r⟩
  exact (regionBounds (inside here)).2.2

def peak (n : ℕ) := sample (π/2) n
def trough (n : ℕ) := sample (π/2+π) n

lemma reaches (n : ℕ) : ![peak n,0] ∈ region := by
  have positive : 0 < peak n := by unfold peak sample; positivity
  have less : peak n < 1 := by
    unfold peak sample
    exact inv_lt_one_of_one_lt₀ (by linarith [pi_gt_three,show 0 ≤ (n:ℝ)*(2*π) by positivity])
  have sign : wave (peak n) = 1 := (phase _ _).trans sin_pi_div_two
  refine ⟨⟨positive,less⟩,?_,?_⟩
  · change -2 * peak n ^ 3 * (1-peak n) < 0
    exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by norm_num) (by positivity)) (sub_pos.mpr less)
  change 0 < peak n ^ 3 * wave (peak n) * (1-peak n)
  rw [sign]
  exact mul_pos (by positivity) (sub_pos.mpr less)

lemma misses {m n : ℕ} (h : m < n) :
    peak n < trough m ∧ trough m < peak m ∧ high (trough m) < 0 := by
  have earlier : peak n < trough m := by
    unfold peak trough sample
    apply inv_strictAnti₀ (by positivity)
    nlinarith [show (m:ℝ)+1 ≤ n by exact_mod_cast h,pi_pos]
  have later : trough m < peak m := by
    unfold trough peak sample
    exact inv_strictAnti₀ (by positivity) (by linarith [pi_pos])
  have positive : 0 < trough m := by unfold trough sample; positivity
  have less := later.trans (show peak m < 1 from (reaches m).1.2)
  have sign : wave (trough m) = -1 := by rw [trough,phase,sin_add_pi,sin_pi_div_two]
  refine ⟨earlier,later,?_⟩
  unfold high crest
  rw [sign]
  exact mul_neg_of_neg_of_pos (by simpa using pow_pos positive 3) (sub_pos.mpr less)

lemma separated {s : Set Plane} (strip : TypeII s) (inside : s ⊆ closure region)
    {m n : ℕ} (hm : ![peak m,0] ∈ closure s) (hn : ![peak n,0] ∈ closure s)
    (h : m < n) : False := by
  obtain ⟨left,right,negative⟩ := misses h
  exact negative.not_ge (span strip inside hn hm left right)

end OscillatingEdge

open OscillatingEdge

/-- 129:37–40. The fixed-axis type III version of the proposed finite cutting
argument fails even if boundary points of pieces may cover the cut lines. -/
theorem p129_l38_counterexample :
    ∃ s : Set Plane, PiecewiseDomain s ∧
      ∀ (n : ℕ) (pieces : Fin n → Set Plane),
        (∀ i, TypeIII (pieces i)) → (∀ i, pieces i ⊆ closure s) →
        ¬ s ⊆ ⋃ i, closure (pieces i) := by
  refine ⟨region,domain,?_⟩
  intro n pieces strips inside covers
  choose assign contains using fun k : Fin (n+1) => Set.mem_iUnion.mp (covers (reaches k.val))
  obtain ⟨i,j,ne,same⟩ := Fintype.exists_ne_map_eq_of_card_lt assign (by simp)
  have first := contains i
  rw [same] at first
  rcases lt_or_gt_of_ne (show i.val ≠ j.val from mt Fin.ext ne) with before|after
  · exact separated (strips _).2 (inside _) first (contains j) before
  exact separated (strips _).2 (inside _) (contains j) first after

abbrev NoFiniteTypeIIISubdivision := p129_l38_counterexample

end Lebl.BasicAnalysis2.Chapter10
