import Kinsey.TopologyOfSurfaces.Chapter05.AngleGerms
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-! The direction function of the plane turns once around the origin, and the same is true in
any chart of a surface. -/

namespace Kinsey.TopologyOfSurfaces.Chapter05.Angles
open Set Topology Filter
open Chapter10.PlaneLogs
noncomputable section

variable {X : Type*} [TopologicalSpace X]

lemma ang_of_logged {S : Set X} {f : X → Circle} (h : Logged fun s : S => (f s : ℂ)) :
    f ∈ ang S := by
  classical
  obtain ⟨L,hL⟩ := h
  refine ⟨fun x => if hx : x ∈ S then (L ⟨x,hx⟩).im else 0,?_,fun x hx => ?_⟩
  · rw [continuousOn_iff_continuous_restrict]
    refine (Complex.continuous_im.comp L.continuous).congr fun x => ?_
    simp [Set.restrict]
  · have e := hL ⟨x,hx⟩
    have n : (L ⟨x,hx⟩).re = 0 := by
      have := congrArg norm e
      rw [Complex.norm_exp,Circle.norm_coe] at this
      exact Real.exp_eq_one_iff _ |>.mp this
    apply Circle.ext
    refine Eq.trans ?_ e
    change ((Circle.exp (if hx : x ∈ S then (L ⟨x,hx⟩).im else 0) : Circle) : ℂ) = _
    rw [dif_pos hx,Circle.coe_exp]
    congr 1
    apply Complex.ext <;> simp [n]

lemma logged_of_ang {S : Set X} {f : X → Circle} (h : f ∈ ang S) :
    Logged fun s : S => (f s : ℂ) := by
  obtain ⟨θ,hθ,a⟩ := h
  have c := continuousOn_iff_continuous_restrict.mp hθ
  refine ⟨⟨fun s => (θ s : ℂ)*Complex.I,(Complex.continuous_ofReal.comp c).mul continuous_const⟩,fun s => ?_⟩
  exact (Circle.coe_exp _).symm.trans (congrArg (fun u : Circle => (u : ℂ)) (a s s.2))

/-- The direction of a nonzero number. -/
def dir (z : ℂ) : Circle := if h : z = 0 then 1 else
  ⟨z/‖z‖,mem_sphere_zero_iff_norm.mpr (by simp [h])⟩

lemma dir_coe {z : ℂ} (h : z ≠ 0) : (dir z : ℂ) = z/‖z‖ := by rw [dir,dif_neg h]

lemma dir_cont : ContinuousOn dir {0}ᶜ := by
  refine (IsInducing.subtypeVal (t := (Submonoid.unitSphere ℂ : Set ℂ))).continuousOn_iff.mpr ?_
  refine ContinuousOn.congr (f := fun z : ℂ => z/‖z‖) ?_ fun z hz => dir_coe hz
  exact continuousOn_id.div (by fun_prop) fun z hz => by simpa using hz

lemma dir_scale {r : ℝ} (hr : 0 < r) (u : Circle) : dir (r*u) = u := by
  have : (r : ℂ)*u ≠ 0 := mul_ne_zero (by simpa using hr.ne') (Circle.coe_ne_zero u)
  apply Circle.ext
  rw [dir_coe this]
  have n : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  rw [norm_mul,Circle.norm_coe,Complex.norm_real,Real.norm_of_nonneg hr.le,mul_one,
    mul_div_cancel_left₀ _ n]

lemma dir_polar (z : ℂ) : (‖z‖ : ℂ)*dir z = z := by
  by_cases h : z = 0
  · simp [h]
  · have n : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_pos_iff.mpr h).ne'
    rw [dir_coe h,mul_div_cancel₀ _ n]

/-- The direction function turns once around the origin. -/
theorem once_dir : Once (0 : ℂ) dir := by
  refine ⟨⟨univ,univ_mem,dir_cont.mono fun z hz => hz.2⟩,?_,?_⟩
  · rintro f ⟨U,hU,hf⟩
    obtain ⟨r,hr,sub⟩ := Metric.mem_nhds_iff.mp hU
    let B := Metric.ball (0 : ℂ) r \ {0}
    have cf : ContinuousOn f B := ContinuousOn.mono hf (sdiff_subset_sdiff_left sub)
    have half (u : Circle) : ((r/2 : ℝ) : ℂ)*u ∈ B := by
      refine ⟨?_,mul_ne_zero (by exact_mod_cast (by positivity)) (Circle.coe_ne_zero u)⟩
      rw [mem_ball_zero_iff,norm_mul,Circle.norm_coe,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
      linarith
    have vc := continuous_subtype_val (p := fun z : ℂ => z ∈ Submonoid.unitSphere ℂ)
    obtain ⟨n,hn⟩ := circle_normal (f := fun u => (f (((r/2 : ℝ) : ℂ)*u) : ℂ))
      (vc.comp (cf.comp_continuous (continuous_const.mul vc) half)) fun u => Circle.coe_ne_zero _
    refine ⟨n,Metric.ball 0 r,Metric.ball_mem_nhds _ hr,ang_of_logged ?_⟩
    have cd : ContinuousOn dir B := dir_cont.mono fun z hz => hz.2
    have cF : ContinuousOn (fun z => ((f*dir^n) z : ℂ)) B :=
      vc.comp_continuousOn (cf.mul (ContinuousOn.zpow cd n))
    let s (p : unitInterval × B) : ℝ := (1-p.1)*(r/2/‖(p.2 : ℂ)‖)+p.1
    have pos (p : unitInterval × B) : 0 < ‖(p.2 : ℂ)‖ := norm_pos_iff.mpr p.2.2.2
    have sp (p) : 0 < s p := by
      have := p.1.2.1; have := p.1.2.2; have := pos p
      have q : 0 < r/2/‖(p.2 : ℂ)‖ := by positivity
      unfold s
      rcases eq_or_lt_of_le p.1.2.1 with h | h
      · rw [← h]; simpa using q
      · have : 0 ≤ (1-(p.1 : ℝ))*(r/2/‖(p.2 : ℂ)‖) := mul_nonneg (by linarith) q.le
        linarith
    have mem (p) : (s p : ℂ)*p.2 ∈ B := by
      refine ⟨?_,mul_ne_zero (by exact_mod_cast (sp p).ne') p.2.2.2⟩
      have a := p.1.2.1; have b := p.1.2.2
      have c : ‖(p.2 : ℂ)‖ < r := by simpa using p.2.2.1
      rw [mem_ball_zero_iff,norm_mul,Complex.norm_real,Real.norm_of_nonneg (sp p).le]
      have : s p*‖(p.2 : ℂ)‖ = (1-p.1)*(r/2)+p.1*‖(p.2 : ℂ)‖ := by
        unfold s; field_simp [(pos p).ne']
      rw [this]
      rcases eq_or_lt_of_le b with h | h
      · rw [h]; simpa using c
      · nlinarith [mul_pos (sub_pos.mpr h) hr,mul_nonneg a (sub_pos.mpr c).le]
    have cs : Continuous s := by
      unfold s
      have : Continuous fun p : unitInterval × B => ‖(p.2 : ℂ)‖ := by fun_prop
      exact ((by fun_prop : Continuous fun p : unitInterval × B => 1-(p.1 : ℝ)).mul
        (continuous_const.div this fun p => (pos p).ne')).add (by fun_prop)
    have h := logged_homotopy (fun p : unitInterval × B => ((f*dir^n) ((s p : ℂ)*p.2) : ℂ))
      (cF.comp_continuous (by fun_prop) mem) (fun _ => Circle.coe_ne_zero _) ?_
    · refine h.congr fun z => ?_
      simp [s]
    · refine (hn.comp ⟨fun z : B => dir z,cd.restrict⟩).congr fun z => ?_
      have e : ((s (0,z) : ℝ) : ℂ)*z = ((r/2 : ℝ) : ℂ)*dir z := by
        have := (pos (0,z)).ne'
        rw [dir_coe z.2.2]
        simp only [s]; push_cast; simp; field_simp
      change (f (((r/2 : ℝ) : ℂ)*dir z) : ℂ)*(dir z : ℂ)^n = _
      rw [e,Pi.mul_apply,Pi.pow_apply,dir_scale (by positivity)]
      simp
  · rintro n ⟨U,hU,h⟩
    obtain ⟨r,hr,sub⟩ := Metric.mem_nhds_iff.mp hU
    refine circle_power (((logged_of_ang h).comp ⟨fun u : Circle => ⟨((r/2 : ℝ) : ℂ)*u,sub ?_,?_⟩,?_⟩).congr fun u => ?_)
    · rw [mem_ball_zero_iff,norm_mul,Circle.norm_coe,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
      linarith
    · exact mul_ne_zero (by exact_mod_cast (by positivity)) (Circle.coe_ne_zero u)
    · exact (continuous_const.mul (continuous_subtype_val (p := fun z : ℂ => z ∈ Submonoid.unitSphere ℂ))).subtype_mk _
    · change ((dir^n) (((r/2 : ℝ) : ℂ)*u) : ℂ) = _
      rw [Pi.pow_apply,dir_scale (by positivity)]; simp

/-! Charts. -/

variable {ψ : ℂ → X}

lemma mild_pull (h : IsOpenEmbedding ψ) {a : ℂ} {f : X → Circle} (hf : f ∈ mild (ψ a)) :
    f ∘ ψ ∈ mild a := by
  obtain ⟨U,hU,c⟩ := hf
  refine ⟨ψ⁻¹' U,h.continuous.continuousAt hU,ContinuousOn.comp c h.continuous.continuousOn ?_⟩
  exact fun z hz => ⟨hz.1,fun e => hz.2 (h.injective e)⟩

lemma near_pull (h : IsOpenEmbedding ψ) {a : ℂ} {f : X → Circle} (hf : f ∈ near (ψ a)) :
    f ∘ ψ ∈ near a := by
  obtain ⟨U,hU,θ,c,e⟩ := hf
  have m : MapsTo ψ (ψ⁻¹' U \ {a}) (U \ {ψ a}) := fun z hz => ⟨hz.1,fun e => hz.2 (h.injective e)⟩
  exact ⟨ψ⁻¹' U,h.continuous.continuousAt hU,θ ∘ ψ,c.comp h.continuous.continuousOn m,
    fun z hz => e _ (m hz)⟩

lemma back (h : IsOpenEmbedding ψ) {V : Set ℂ} {Z : Type*} [TopologicalSpace Z] {θ : ℂ → Z}
    (c : ContinuousOn θ V) : ContinuousOn (θ ∘ Function.invFun ψ) (ψ '' V) := by
  have l : Function.LeftInverse (Function.invFun ψ) ψ := Function.leftInverse_invFun h.injective
  rw [h.toIsEmbedding.toIsInducing.continuousOn_image_iff]
  exact c.congr fun z _ => congrArg θ (l z)

lemma near_push (h : IsOpenEmbedding ψ) {a : ℂ} {f : X → Circle} (hf : f ∘ ψ ∈ near a) :
    f ∈ near (ψ a) := by
  obtain ⟨U,hU,θ,c,e⟩ := hf
  have l : Function.LeftInverse (Function.invFun ψ) ψ := Function.leftInverse_invFun h.injective
  refine ⟨ψ '' U,h.isOpenMap.image_mem_nhds hU,θ ∘ Function.invFun ψ,(back h c).mono ?_,?_⟩
  · rintro _ ⟨⟨z,hz,rfl⟩,hn⟩
    exact ⟨z,⟨hz,fun e => hn (congrArg ψ e)⟩,rfl⟩
  · rintro _ ⟨⟨z,hz,rfl⟩,hn⟩
    change Circle.exp (θ (Function.invFun ψ (ψ z))) = _
    rw [l z]; exact e z ⟨hz,fun e => hn (congrArg ψ e)⟩

lemma mild_push (h : IsOpenEmbedding ψ) {a : ℂ} {f : X → Circle} (hf : f ∘ ψ ∈ mild a) :
    f ∈ mild (ψ a) := by
  obtain ⟨U,hU,c⟩ := hf
  refine ⟨ψ '' U,h.isOpenMap.image_mem_nhds hU,?_⟩
  have := (h.toIsEmbedding.toIsInducing.continuousOn_image_iff).mpr c
  refine ContinuousOn.mono this ?_
  rintro _ ⟨⟨z,hz,rfl⟩,hn⟩
  exact ⟨z,⟨hz,fun e => hn (congrArg ψ e)⟩,rfl⟩

lemma once_push (h : IsOpenEmbedding ψ) {a : ℂ} {g : X → Circle} (hg : Once a (g ∘ ψ)) :
    Once (ψ a) g := by
  refine ⟨mild_push h hg.mild,fun f hf => ?_,fun n hn => hg.free n (near_pull h hn)⟩
  obtain ⟨n,hn⟩ := hg.all _ (mild_pull h hf)
  exact ⟨n,near_push h hn⟩

lemma once_pull (h : IsOpenEmbedding ψ) {a : ℂ} {g : X → Circle} (hg : Once (ψ a) g) :
    Once a (g ∘ ψ) := by
  have l : Function.LeftInverse (Function.invFun ψ) ψ := Function.leftInverse_invFun h.injective
  refine ⟨mild_pull h hg.mild,fun f hf => ?_,fun n hn => hg.free n (near_push h hn)⟩
  have e : (f ∘ Function.invFun ψ) ∘ ψ = f := funext fun z => congrArg f (l z)
  obtain ⟨n,hn⟩ := hg.all (f ∘ Function.invFun ψ) (mild_push h (by rwa [e]))
  refine ⟨n,?_⟩
  have := near_pull h hn
  rwa [show (f ∘ Function.invFun ψ * g^n) ∘ ψ = f*(g ∘ ψ)^n from by
    rw [← e]; rw [e]; funext z; simp [l z]] at this

lemma once_shift (a : ℂ) : Once a fun z => dir (z-a) := by
  have h := once_push (Homeomorph.addRight (-a)).isOpenEmbedding (a := a) (g := dir)
  have k := once_pull (Homeomorph.subRight a).isOpenEmbedding (a := a) (g := dir)
    (by simpa using once_dir)
  exact k

end
end Kinsey.TopologyOfSurfaces.Chapter05.Angles
