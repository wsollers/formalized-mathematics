import Trench.IntroductionToRealAnalysis.Chapter02.Differentiation
import Mathlib.Analysis.Calculus.LHopital

/-! §2.4. On a tail where a derivative ratio is separated from a cut,
the same holds for secants. A fixed anchor becomes negligible on division. -/
namespace Trench.IntroductionToRealAnalysis.Chapter02
noncomputable section
open Filter Topology Set
variable {f g d e : ℝ → ℝ} {L T : Filter ℝ} {b r s : ℝ}

def Side (L : Filter ℝ) :=
  L = atTop ∨ L = atBot ∨ (∃ x, L = 𝓝[<] x) ∨ ∃ x, L = 𝓝[>] x

def EscapeToEnd (f : ℝ → ℝ) (L : Filter ℝ) :=
  Tendsto f L atTop ∨ Tendsto f L atBot

-- @100:8-12 VanishingPair
def p100_l08 (f g : ℝ → ℝ) (L : Filter ℝ) :=
  Tendsto f L (𝓝 0) ∧ Tendsto g L (𝓝 0)

-- @100:13-20 EscapingPair
def p100_l13 (f g : ℝ → ℝ) (L : Filter ℝ) :=
  EscapeToEnd f L ∧ EscapeToEnd g L

theorem Side.interval (h : Side L) {P : ℝ → Prop} (p : ∀ᶠ x in L, P x) :
    ∃ I : Set ℝ, I ∈ L ∧ I.OrdConnected ∧ ∀ x ∈ I, P x := by
  rcases h with rfl|rfl|⟨a,rfl⟩|⟨a,rfl⟩
  · obtain ⟨a,u⟩ := eventually_atTop.1 p
    exact ⟨Ici a,Ici_mem_atTop a,ordConnected_Ici,u⟩
  · obtain ⟨a,u⟩ := eventually_atBot.1 p
    exact ⟨Iic a,Iic_mem_atBot a,ordConnected_Iic,u⟩
  · obtain ⟨c,hc,u⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp p
    exact ⟨Ioo c a,Ioo_mem_nhdsLT hc,ordConnected_Ioo,fun _ m => u m⟩
  · obtain ⟨c,hc,u⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp p
    exact ⟨Ioo a c,Ioo_mem_nhdsGT hc,ordConnected_Ioo,fun _ m => u m⟩

theorem secantCut {I : Set ℝ} (o : I.OrdConnected)
    (h : ∀ x ∈ I, HasDerivAt f (d x) x ∧ HasDerivAt g (e x) x ∧ e x ≠ 0 ∧ s < d x / e x)
    {a x : ℝ} (ha : a ∈ I) (hx : x ∈ I) (n : g x ≠ g a) :
    s < (f x-f a)/(g x-g a) := by
  have aux {u v : ℝ} (hu : u ∈ I) (hv : v ∈ I) (p : u < v) (ng : g v ≠ g u) :
      s < (f v-f u)/(g v-g u) := by
    have w := o.out hu hv
    obtain ⟨c,m,t⟩ := theorem_2_3_10 (f := f) (g := g) (F := d) (G := e) p
      (fun y hy => (h y (w hy)).1.continuousAt.continuousWithinAt)
      (fun y hy => (h y (w (Ioo_subset_Icc_self hy))).1)
      (fun y hy => (h y (w hy)).2.1.continuousAt.continuousWithinAt)
      (fun y hy => (h y (w (Ioo_subset_Icc_self hy))).2.1)
    obtain ⟨ne,q⟩ := (h c (w (Ioo_subset_Icc_self m))).2.2
    rw [(div_eq_div_iff (sub_ne_zero.mpr ng) ne).mpr t]
    exact q
  rcases lt_trichotomy a x with p|p|p
  · exact aux ha hx p n
  · exact False.elim (n (congrArg g p.symm))
  · rw [← neg_div_neg_eq,neg_sub,neg_sub]
    exact aux hx ha p n.symm

theorem transferCut [L.NeBot] (side : Side L) (df : ∀ᶠ x in L, HasDerivAt f (d x) x)
    (dg : ∀ᶠ x in L, HasDerivAt g (e x) x) (de : ∀ᶠ x in L, e x ≠ 0)
    (tg : EscapeToEnd g L) (rs : r < s) (h : ∀ᶠ x in L, s < d x / e x) :
    ∀ᶠ x in L, r < f x / g x := by
  obtain ⟨I,mi,o,u⟩ := side.interval (df.and (dg.and (de.and h)))
  obtain ⟨a,ha⟩ := (show ∀ᶠ x in L, x ∈ I from mi).exists
  have ti : Tendsto (fun x => (g x)⁻¹) L (𝓝 0) :=
    tg.elim (fun t => tendsto_inv_atTop_zero.comp t) (fun t => tendsto_inv_atBot_zero.comp t)
  have nz (c : ℝ) : ∀ᶠ x in L, g x ≠ c := by
    rcases tg with t|t
    · exact (t.eventually (eventually_gt_atTop c)).mono fun _ e => e.ne'
    · exact (t.eventually (eventually_lt_atBot c)).mono fun _ e => e.ne
  have tu : Tendsto (fun x => 1-g a*(g x)⁻¹) L (𝓝 1) := by
    simpa using (ti.const_mul (g a)).const_sub 1
  have tv := (tu.const_mul s).add (ti.const_mul (f a))
  simp only [mul_one,mul_zero,add_zero] at tv
  filter_upwards [mi,nz 0,nz (g a),tu.eventually (lt_mem_nhds zero_lt_one),
    tv.eventually (lt_mem_nhds rs)] with x hx gx n pos v
  calc
    r < s*(1-g a*(g x)⁻¹)+f a*(g x)⁻¹ := v
    _ < (f x-f a)/(g x-g a)*(1-g a*(g x)⁻¹)+f a*(g x)⁻¹ := by
      linarith only [mul_lt_mul_of_pos_right (secantCut o u ha hx n) pos]
    _ = f x/g x := by field_simp [sub_ne_zero.mpr n]; ring

theorem escapeRatio [L.NeBot] (side : Side L) (df : ∀ᶠ x in L, HasDerivAt f (d x) x)
    (dg : ∀ᶠ x in L, HasDerivAt g (e x) x) (de : ∀ᶠ x in L, e x ≠ 0)
    (tg : EscapeToEnd g L) (out : T = atTop ∨ T = atBot ∨ ∃ l, T = 𝓝 l)
    (h : Tendsto (fun x => d x/e x) L T) : Tendsto (fun x => f x/g x) L T := by
  have hi {u v : ℝ} (p : u < v) (t : ∀ᶠ x in L, d x/e x < u) :
      ∀ᶠ x in L, f x/g x < v := by
    have q := transferCut (f := fun x => -f x) (d := fun x => -d x) side
      (df.mono fun _ z => z.neg) dg de tg (neg_lt_neg p)
      (by simpa only [neg_div,neg_lt_neg_iff] using t)
    simpa only [neg_div,neg_lt_neg_iff] using q
  rcases out with rfl|rfl|⟨l,rfl⟩
  · exact tendsto_atTop.mpr fun r =>
      (transferCut side df dg de tg (show r < r+1 by linarith)
        (h.eventually (eventually_gt_atTop _))).mono fun _ e => e.le
  · exact tendsto_atBot.mpr fun r =>
      (hi (show r-1 < r by linarith) (h.eventually (eventually_lt_atBot _))).mono fun _ e => e.le
  · apply tendsto_order.mpr
    constructor
    · intro r p
      obtain ⟨s,u,v⟩ := exists_between p
      exact transferCut side df dg de tg u ((tendsto_order.mp h).1 s v)
    · intro r p
      obtain ⟨s,u,v⟩ := exists_between p
      exact hi v ((tendsto_order.mp h).2 s u)

-- @97:54-98:20 EndpointRatioRule
theorem theorem_2_4_1 [L.NeBot] (side : Side L) (df : ∀ᶠ x in L, HasDerivAt f (d x) x)
    (dg : ∀ᶠ x in L, HasDerivAt g (e x) x) (de : ∀ᶠ x in L, e x ≠ 0)
    (form : p100_l08 f g L ∨ EscapeToEnd g L)
    (out : T = atTop ∨ T = atBot ∨ ∃ l, T = 𝓝 l)
    (h : Tendsto (fun x => d x/e x) L T) : Tendsto (fun x => f x/g x) L T := by
  rcases form with ⟨u,v⟩|t
  · rcases side with rfl|rfl|⟨a,rfl⟩|⟨a,rfl⟩
    · exact HasDerivAt.lhopital_zero_atTop df dg de u v h
    · exact HasDerivAt.lhopital_zero_atBot df dg de u v h
    · exact HasDerivAt.lhopital_zero_nhdsLT df dg de u v h
    · exact HasDerivAt.lhopital_zero_nhdsGT df dg de u v h
  · exact escapeRatio side df dg de t out h

-- @100:4-7 TwoSidedRatioByGluing
theorem p100_l04 (df : ∀ᶠ x in 𝓝[≠] b, HasDerivAt f (d x) x)
    (dg : ∀ᶠ x in 𝓝[≠] b, HasDerivAt g (e x) x) (de : ∀ᶠ x in 𝓝[≠] b, e x ≠ 0)
    (left : p100_l08 f g (𝓝[<] b) ∨ EscapeToEnd g (𝓝[<] b))
    (right : p100_l08 f g (𝓝[>] b) ∨ EscapeToEnd g (𝓝[>] b))
    (out : T = atTop ∨ T = atBot ∨ ∃ l, T = 𝓝 l)
    (h : Tendsto (fun x => d x/e x) (𝓝[≠] b) T) :
    Tendsto (fun x => f x/g x) (𝓝[≠] b) T := by
  simp only [← Iio_union_Ioi,nhdsWithin_union,eventually_sup,tendsto_sup] at df dg de h ⊢
  exact ⟨theorem_2_4_1 (.inr (.inr (.inl ⟨b,rfl⟩))) df.1 dg.1 de.1 left out h.1,
    theorem_2_4_1 (.inr (.inr (.inr ⟨b,rfl⟩))) df.2 dg.2 de.2 right out h.2⟩

-- @105:7-8 InfiniteDerivativeRatio
theorem exercise_2_4_1 (df : ∀ᶠ x in 𝓝[<] b, HasDerivAt f (d x) x)
    (dg : ∀ᶠ x in 𝓝[<] b, HasDerivAt g (e x) x) (de : ∀ᶠ x in 𝓝[<] b, e x ≠ 0)
    (form : p100_l08 f g (𝓝[<] b) ∨ p100_l13 f g (𝓝[<] b))
    (out : T = atTop ∨ T = atBot) (h : Tendsto (fun x => d x/e x) (𝓝[<] b) T) :
    Tendsto (fun x => f x/g x) (𝓝[<] b) T :=
  theorem_2_4_1 (.inr (.inr (.inl ⟨b,rfl⟩))) df dg de (form.imp_right And.right)
    (out.imp_right Or.inl) h

abbrev VanishingPair := @p100_l08
abbrev EscapingPair := @p100_l13
abbrev EndpointRatioRule := @theorem_2_4_1
abbrev TwoSidedRatioByGluing := @p100_l04
abbrev InfiniteDerivativeRatio := @exercise_2_4_1

end
end Trench.IntroductionToRealAnalysis.Chapter02
