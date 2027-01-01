import R5ZLetterWindow

/-! 原生逐列冠的快速停止条件穷尽。 -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace R5Z.Letter
open OmegaY.Normalization Scale Table R5Series
open OmegaY.Expansion Dynamics
variable {s t r v w : Expr} {x p j : ℕ}

theorem ExactCopy.high (g : ExactCopy s t x) : AllHigh t := by
  refine ⟨g.target,?_⟩
  intro j l w
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  have y : i < x+1 := Nat.lt_of_succ_lt_succ (w.trans_eq g.right)
  have c := g.source.tall (i:=i) (by omega) (y.trans_eq g.left.symm)
  refine (g.target.high l w).lt_of_ne (fun m => ?_)
  obtain ⟨k,h,z,d,rfl|⟨_,r⟩⟩ := c
  · exact four_forbid g.target l w m.symm (g.slide.carry y z) le_rfl (.inr (Addr.strict g.slide.strict d))
  exact four_forbid g.target l w m.symm (g.slide.carry y r) (Nat.succ_pos _) (.inl (Nat.succ_lt_succ (lt z)))

theorem ExactCopy.no_low (g : ExactCopy s t x) (b : 1 < j) (w : j < len t)
    (h : (code t).Child p j) : ¬ Slot (code t) p j (some G) := by
  intro k
  have a : 0 < p := by
    obtain ⟨_,_,y,l,_⟩ := g.target.upper b (w.trans_eq (code_n _).symm)
    exact l.trans (le_of_not_gt fun z => h.last z (touch y))
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero a.ne'
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  have c := Nat.lt_of_succ_lt_succ (w.trans_eq g.right)
  have m := Nat.lt_of_succ_lt_succ (lt k.1)
  obtain ⟨_,b,_⟩ := (g.slide.back c m (Scale.Group.last g.slide.strict i) k.1).2
  exact gap.not_ge ((Addr.strict g.slide.strict).monotone (minG b) |>.trans (k.2 _ (g.slide.carry c b)))

theorem ExactCopy.truncate (b : ExactCopy s t x) (y : 0 < j) (l : j ≤ x) :
    ExactCopy (Dynamics.take s (j+1)) (Dynamics.take t (j+1+1)) j := by
  have a := b.left
  have d := b.right
  have n : len (Dynamics.take s (j+1)) = j+1 := List.length_take.trans (min_eq_left (by change j+1 ≤ len s;omega))
  have m : len (Dynamics.take t (j+1+1)) = j+1+1 := List.length_take.trans (min_eq_left (by change j+1+1 ≤ len t;omega))
  refine ⟨⟨by omega,?_,?_⟩,b.target.take (by omega) (by omega),n,m,?_⟩
  · intro z;apply b.source.single
    change 1 ∈ (s.val.take (j+1)).tail at z
    cases m : s.val with
    | nil => rw [m] at z;contradiction
    | cons r a => rw [m,List.take_succ_cons,List.tail_cons] at z;exact List.mem_of_mem_take z
  · exact fun z => b.source.high (List.mem_of_mem_take z)
  rw [code_take,code_take]
  exact ((b.slide.restrict (by omega : j+1 ≤ x+1)).source (take_same _ _)).target (take_same (code t) (j+1+1)).symm (fun _ h => Nat.succ_lt_succ h)

def Exit (w : Expr) := (∃ a, w.val = 1 :: 2 :: 4 :: a) ∨
  (∃ s x, ExactCopy s w x) ∨ (∃ s t x a, ExactCopy s t x ∧ w.val = t.val ++ 4 :: a) ∨
    ∃ s t x p, Pause s t w x p

theorem Interval.pause (g : Interval s t v w x) (u : Strong w)
    (z : (code w).Short (x+1) (code t) (x+1) (x+1)) : Exit w := by
  obtain ⟨p,l,b⟩ := g.peak z
  obtain ⟨c,f⟩ := g.parent u l b z
  have h := b.left
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : x ≠ 0)
  have k := g.toExactCopy.truncate (show 0 < j by omega) (Nat.le_succ _)
  refine .inr (.inr (.inr ⟨_,_,_,_,k,l,by rw [k.left];exact h,?_,?_,?_,?_⟩))
  · rw [k.right];exact g.room
  · rw [k.right]
    have q : Dynamics.take w (j+1+1) = Dynamics.take t (j+1+1) := code_injective (by
      rw [code_take,code_take];exact g.initial.cuts (by rw [code_n];exact g.room.le) (by rw [code_n,g.right];omega))
    exact congrArg Subtype.val q
  · rw [k.right];exact c
  rw [k.right];exact f

theorem exit_total (u : Strong w) (q : Relative w) : Exit w := by
  obtain ⟨s,g,h⟩ := crown_normal u q
  rcases g.1.cases with y|y
  · left
    have e : normal w = w := by
      rcases h with ⟨⟨x,j⟩,_⟩|⟨_,d⟩
      · have a := (code_n _).symm.trans j.left
        have c := j.cut
        unfold len at a;rw [y,List.length_singleton] at a;omega
      apply Subtype.ext;rw [d,y];obtain ⟨_,e⟩ := u.start;rw [e];rfl
    exact ⟨w.val.drop 3,(List.take_append_drop 3 w.val).symm.trans (by rw [(crown_four_iff u q).mp e];rfl)⟩
  obtain ⟨t,x,b⟩ := open_copy y (g.standard u q)
  obtain ⟨v,m⟩ := b.interval g
  rcases m.exact_or with z|z
  · rcases m.extend u z with rfl|⟨a,f⟩
    · exact .inr (.inl ⟨_,_,b⟩)
    exact .inr (.inr (.inl ⟨_,_,_,_,b,f⟩))
  exact m.pause u z
end R5Z.Letter
