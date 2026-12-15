import Bartle.RealAnalysis.Chapter02.Applications

/-! §2.4. Dependent versus independent inputs, and iterated bounds. -/
namespace Bartle.RealAnalysis.Chapter02
noncomputable section
open Set

variable {X Y : Type*} [Nonempty X] [Nonempty Y]

theorem hint_2_4_7 (f g : X → ℝ) (hf : p051_l34 f) (hg : p051_l34 g) (x : X) :
    sInf (range f)+sInf (range g) ≤ f x+g x ∧ f x+g x ≤ sSup (range f)+sSup (range g) :=
  ⟨add_le_add (csInf_le hf.2 (mem_range_self x)) (csInf_le hg.2 (mem_range_self x)),
    add_le_add (le_csSup hf.1 (mem_range_self x)) (le_csSup hg.1 (mem_range_self x))⟩

theorem exercise_2_4_7 (f g : X → ℝ) (hf : p051_l34 f) (hg : p051_l34 g) :
    sSup (range fun x => f x+g x) ≤ sSup (range f)+sSup (range g) ∧
    sInf (range f)+sInf (range g) ≤ sInf (range fun x => f x+g x) := by
  refine ⟨csSup_le (range_nonempty _) ?_,le_csInf (range_nonempty _) ?_⟩ <;>
    rintro _ ⟨x,rfl⟩
  · exact (hint_2_4_7 f g hf hg x).2
  · exact (hint_2_4_7 f g hf hg x).1

theorem exercise_2_4_7_equal :
    let f := fun _ : Bool => (0 : ℝ)
    p051_l34 f ∧ sSup (range fun x => f x+f x) = sSup (range f)+sSup (range f) ∧
    sInf (range fun x => f x+f x) = sInf (range f)+sInf (range f) := by
  simp [p051_l34,definition_2_3_1_c]

theorem exercise_2_4_7_strict :
    let f := fun x : Bool => if x then (1 : ℝ) else 0
    let g := fun x => 1-f x
    p051_l34 f ∧ p051_l34 g ∧ sSup (range fun x => f x+g x) < sSup (range f)+sSup (range g) ∧
    sInf (range f)+sInf (range g) < sInf (range fun x => f x+g x) := by
  intro f g
  have bf : p051_l34 f := ⟨(finite_range f).bddAbove,(finite_range f).bddBelow⟩
  have bg : p051_l34 g := ⟨(finite_range g).bddAbove,(finite_range g).bddBelow⟩
  have hs : (fun x => f x+g x) = fun _ => 1 := funext fun x => by dsimp [g]; ring
  rw [hs,range_const,csSup_singleton,csInf_singleton]
  refine ⟨bf,bg,?_,?_⟩
  · linarith [le_csSup bf.1 (show (1 : ℝ) ∈ range f from ⟨true,rfl⟩),
      le_csSup bg.1 (show (1 : ℝ) ∈ range g from ⟨false,by simp [g,f]⟩)]
  · linarith [csInf_le bf.2 (show (0 : ℝ) ∈ range f from ⟨false,rfl⟩),
      csInf_le bg.2 (show (0 : ℝ) ∈ range g from ⟨true,by simp [g,f]⟩)]

theorem exercise_2_4_8_a :
    (∀ x ∈ Ioo (0 : ℝ) 1, IsLUB ((fun y => 2*x+y) '' Ioo (0 : ℝ) 1) (2*x+1)) ∧
    IsGLB ((fun x => 2*x+1) '' Ioo (0 : ℝ) 1) 1 := by
  have hu := example_2_3_5_c.1
  have hl := example_2_3_5_c.2.1
  have he := nonempty_Ioo.mpr (zero_lt_one : (0 : ℝ) < 1)
  refine ⟨fun x _ => ?_,⟨?_,?_⟩⟩
  · simpa only [hu.csSup_eq he] using example_2_4_1_a _ he hu.bddAbove (2*x)
  · rintro _ ⟨x,hx,rfl⟩; linarith [hl.1 hx]
  · intro l h
    have k : (l-1)/2 ≤ 0 := hl.2 (by
      intro x hx
      linarith [show l ≤ 2*x+1 from h ⟨x,hx,rfl⟩])
    linarith

theorem exercise_2_4_8_b :
    (∀ y ∈ Ioo (0 : ℝ) 1, IsGLB ((fun x => 2*x+y) '' Ioo (0 : ℝ) 1) y) ∧
    IsLUB (id '' Ioo (0 : ℝ) 1) 1 := by
  have hl := example_2_3_5_c.2.1
  refine ⟨fun y _ => ⟨?_,?_⟩,by rw [image_id]; exact example_2_3_5_c.1⟩
  · rintro _ ⟨x,hx,rfl⟩; linarith [hl.1 hx]
  · intro l h
    have k : (l-y)/2 ≤ 0 := hl.2 (by
      intro x hx
      linarith [show l ≤ 2*x+y from h ⟨x,hx,rfl⟩])
    linarith

theorem exercise_2_4_9_a :
    (∀ x ∈ Ioo (0 : ℝ) 1, IsGreatest ((fun y => if x < y then (0 : ℝ) else 1) '' Ioo 0 1) 1) ∧
    IsGLB ((fun _ => (1 : ℝ)) '' Ioo (0 : ℝ) 1) 1 := by
  refine ⟨fun x hx => ⟨⟨x,hx,by simp⟩,?_⟩,IsLeast.isGLB ⟨⟨1/2,by norm_num,rfl⟩,?_⟩⟩
  · rintro _ ⟨y,_,rfl⟩; dsimp only; split <;> norm_num
  · rintro _ ⟨_,_,rfl⟩; exact le_rfl

theorem exercise_2_4_9_b :
    (∀ y ∈ Ioo (0 : ℝ) 1, IsLeast ((fun x => if x < y then (0 : ℝ) else 1) '' Ioo 0 1) 0) ∧
    IsLUB ((fun _ => (0 : ℝ)) '' Ioo (0 : ℝ) 1) 0 ∧ (0 : ℝ) < 1 := by
  refine ⟨fun y hy => ⟨⟨y/2,⟨half_pos hy.1,(half_lt_self hy.1).trans hy.2⟩,
    if_pos (half_lt_self hy.1)⟩,?_⟩,IsGreatest.isLUB ⟨⟨1/2,by norm_num,rfl⟩,?_⟩,zero_lt_one⟩
  · rintro _ ⟨x,_,rfl⟩; dsimp only; split <;> norm_num
  · rintro _ ⟨_,_,rfl⟩; exact le_rfl

private theorem rowBound (h : X → Y → ℝ)
    (b : BddAbove (range fun p : X × Y => h p.1 p.2)) (x : X) :
    BddAbove (range (h x)) := by
  apply b.mono
  rintro _ ⟨y,rfl⟩
  exact ⟨(x,y),rfl⟩

theorem exercise_2_4_10 (h : X → Y → ℝ) (b : p051_l34 (fun p : X × Y => h p.1 p.2)) :
    sSup (range fun y => sInf (range fun x => h x y)) ≤
    sInf (range fun x => sSup (range (h x))) := by
  refine (example_2_4_1_b _ _ (range_nonempty _) (range_nonempty _) ?_).2.2
  rintro _ ⟨y,rfl⟩ _ ⟨x,rfl⟩
  have hb : BddBelow (range fun z => h z y) := by
    apply b.2.mono
    rintro _ ⟨z,rfl⟩
    exact ⟨(z,y),rfl⟩
  exact (csInf_le hb (mem_range_self x)).trans (le_csSup (rowBound h b.1 x) (mem_range_self y))

private theorem rows (h : X → Y → ℝ) (u : ℝ)
    (hu : IsLUB (range fun p : X × Y => h p.1 p.2) u) :
    IsLUB (range fun x => sSup (range (h x))) u := by
  constructor
  · rintro _ ⟨x,rfl⟩
    apply csSup_le (range_nonempty _)
    rintro _ ⟨y,rfl⟩
    exact hu.1 ⟨(x,y),rfl⟩
  · intro v hv
    apply hu.2
    rintro _ ⟨⟨x,y⟩,rfl⟩
    exact (le_csSup (rowBound h hu.bddAbove x) (mem_range_self y)).trans (hv (mem_range_self x))

theorem exercise_2_4_11 (h : X → Y → ℝ) (b : p051_l34 (fun p : X × Y => h p.1 p.2)) :
    let u := sSup (range fun p : X × Y => h p.1 p.2)
    IsLUB (range fun x => sSup (range (h x))) u ∧
    IsLUB (range fun y => sSup (range fun x => h x y)) u := by
  have hu := isLUB_csSup (range_nonempty _) b.1
  refine ⟨rows h _ hu,rows (fun y x => h x y) _ ?_⟩
  have e : (range fun p : Y × X => h p.2 p.1) = range fun p : X × Y => h p.1 p.2 := by
    ext z
    constructor <;> rintro ⟨⟨i,j⟩,rfl⟩ <;> exact ⟨(j,i),rfl⟩
  rw [e]; exact hu

theorem hint_2_4_11 (h : X → Y → ℝ) (b : p051_l34 (fun p : X × Y => h p.1 p.2))
    (w : ℝ) (hw : w < sSup (range fun x => sSup (range (h x)))) :
    ∃ x y, w < h x y := by
  have hu := (exercise_2_4_11 h b).1
  rw [hu.csSup_eq (range_nonempty _)] at hw
  obtain ⟨_,⟨x,rfl⟩,hx⟩ := (lt_isLUB_iff hu).mp hw
  obtain ⟨_,⟨y,rfl⟩,hy⟩ := (lt_isLUB_iff (isLUB_csSup (range_nonempty _) (rowBound h b.1 x))).mp hx
  exact ⟨x,y,hy⟩

abbrev PointwiseSumBounds := @hint_2_4_7
abbrev CoupledSums := @exercise_2_4_7
abbrev SumEquality := @exercise_2_4_7_equal
abbrev SumStrict := @exercise_2_4_7_strict
abbrev LinearRowSup := @exercise_2_4_8_a
abbrev LinearColumnInf := @exercise_2_4_8_b
abbrev StepRowSup := @exercise_2_4_9_a
abbrev StepColumnInf := @exercise_2_4_9_b
abbrev Minimax := @exercise_2_4_10
abbrev IteratedSuprema := @exercise_2_4_11
abbrev JointWitness := @hint_2_4_11

end

end Bartle.RealAnalysis.Chapter02
