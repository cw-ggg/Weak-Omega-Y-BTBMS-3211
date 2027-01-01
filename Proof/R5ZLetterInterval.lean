import R5ZLetterFive

/-! 由投影极大性把实词夹在校正分列与直接像接 5 之间。 -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace R5Z.Letter
open OmegaY.Normalization Scale Table R5Series
open OmegaY.Expansion Dynamics
variable {s t r v w : Expr} {x p : ℕ}

theorem ExactCopy.common (b : ExactCopy s t x) (z : Split (code s) (code v) 0 G x) :
    Same (code t) (code v) (x+1) := by
  have d := (z.division (code_order _) (b.source.tall z.cut (by rw [b.left];omega))).slide
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero z.cut.ne'
  exact slide_same (b.slide.restrict (Nat.le_succ _)) d (Nat.zero_le _) (b.pre z)

theorem ExactCopy.bounds (b : ExactCopy s t x) (h : Project w s) :
    ¬ Earlier w.val (t.val ++ [5]) → False := by
  obtain ⟨r,v,f,k,y,z⟩ := b.append_five
  have l : Dynamics.Lex s r := prefix_strict ⟨_,f.symm⟩ (by rw [f];simp)
  intro t'
  exact h.2.2 _ (roof_of (Nat.zero_lt_of_lt k.wide) k.single k.high) l
    (.inr ⟨k,_,y,by change ¬Earlier w.val v.val;rw [z];exact t'⟩)

structure Interval (s t v w : Expr) (x : ℕ) : Prop extends ExactCopy s t x where
  floor : Split (code s) (code v) 0 G x
  left_bound : ¬ Dynamics.Lex w v
  right_bound : Earlier w.val (t.val ++ [5])
  room : x+1 < len w
  initial : Same (code w) (code t) (x+1)

theorem sandwich {a b c d : Word} (l : ¬ Earlier a (b ++ c)) (u : Earlier a (b ++ d)) : b <+: a := by
  induction b generalizing a with
  | nil => exact List.nil_prefix
  | cons i b ih =>
    cases a with
    | nil => exact (l .nil).elim
    | cons j a =>
      have k : j :: a < i :: (b ++ d) := u
      rcases List.cons_lt_cons_iff.mp k with k|⟨rfl,k⟩
      · exact (l (.rel k)).elim
      obtain ⟨t,rfl⟩ := ih (fun v => l (.cons v)) (List.lex_cons_iff.mp u)
      exact ⟨_,rfl⟩

theorem ExactCopy.interval (b : ExactCopy s t x) (h : Project w s) : ∃ v, Interval s t v w x := by
  have d := b.source.wide
  obtain ⟨_,v,⟨j,z⟩,a⟩ := h.2.1.resolve_left (by intro e;unfold len at d;rw [e] at d;contradiction)
  have l := b.left
  have y := b.right
  obtain rfl := Nat.succ.inj (z.left.symm.trans ((code_n _).trans l))
  have f := b.common z
  have n := (code_n _).symm.trans z.width
  have eq : t.val.take (j+1) = v.val.take (j+1) := by
    have q : Dynamics.take t (j+1) = Dynamics.take v (j+1) := code_injective (by
      rw [code_take,code_take];exact f.cuts (by rw [code_n];omega) (by rw [code_n];omega))
    exact congrArg Subtype.val q
  have high := Classical.byContradiction (b.bounds h)
  have m : t.val.take (j+1) <+: w.val := by
    apply sandwich (c:=v.val.drop (j+1)) (d:=t.val.drop (j+1) ++ [5])
    · rw [eq,List.take_append_drop];exact a
    rw [←List.append_assoc,List.take_append_drop];exact high
  obtain ⟨r,g⟩ := m
  have w' : (t.val.take (j+1)).length = j+1 := List.length_take.trans
    (min_eq_left (by change j+1 ≤ len t;omega))
  refine ⟨_,b,z,a,high,?_,?_⟩
  · have l : j+1 < len v := by omega
    have y : j+1 ≤ len w := by unfold len;rw [←g,List.length_append,w'];omega
    refine y.lt_of_ne (fun d => a (prefix_strict (List.prefix_iff_eq_take.mpr ?_) (by change len w < len v;omega)))
    have e : r = [] := List.eq_nil_of_length_eq_zero (by unfold len at d;rw [←g,List.length_append,w'] at d;omega)
    rw [←g,e,List.append_nil,w',eq]
  have k := code_front g.symm (List.take_append_drop (j+1) t.val).symm (s:=w) (t:=t)
  rwa [w'] at k
end R5Z.Letter
