import R5ZLetterGap

/-! 补位的校正分列不超过实列，直接像在底父处严格高于实列。 -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace R5Z.Letter
open OmegaY.Normalization Scale Table R5Series
open OmegaY.Expansion Dynamics
open OneY.Normalization (push)
variable {s t r v w : Expr} {x p : ℕ} {a b : ℕ}

theorem Pause.word (g : Pause s t w x p) :
    w.val = t.val ++ w.val[len t]'g.fresh :: w.val.drop (len t+1) := by
  conv => rhs;lhs;rw [←g.front]
  exact (List.take_append_drop (len t) w.val).symm.trans (by rw [List.drop_eq_getElem_cons g.fresh])

theorem Pause.more (g : Pause s t w x p) : t.val[p+1]'g.parent.path.lt < w.val[len t]'g.fresh := by
  obtain ⟨r,b,d⟩ := under_copy g.under g.parent.path.lt
  have a : Same (code r) (code t) (len t) := code_front b (tail':=[]) (List.append_nil _).symm
  have f : (code r).Short (len t) (code w) (len t) (len t) := by
    unfold Short;rw [d]
    constructor
    · intro i h l y v
      have z : i < p+1 := lt y
      exact ⟨p+1,G,z,g.parent.path.lt,g.low.1,fun v => lt_irrefl _ (lt v)⟩
    intro e
    exact lt_irrefl _ (lt ((e g.parent.path.lt).mpr g.low.1))
  have v : Dynamics.Lex r w := short_lex (by unfold len;rw [b];simp) g.fresh (a.trans g.before.symm) f
  by_contra! k
  have y := List.take_succ_eq_append_getElem g.fresh
  rw [g.front] at y
  have h : (code r).Same (code w) (len t+1) := by
    rcases k.eq_or_lt with e|l
    · rw [e,←b] at y
      have z : Dynamics.take w (len t+1) = r := Subtype.ext y
      rw [←z,code_take];exact take_same _ _
    have z : Dynamics.Lex w r := by
      generalize ha : w.val[len t]'g.fresh = i at l
      have e := g.word
      rw [ha] at e
      change Earlier w.val r.val
      rw [e,b]
      exact (append_iff _).mpr (.rel l)
    exact (lex_asymm z v).elim
  exact f.2 (h.match_col (Nat.lt_succ_self _) _)

theorem Pause.large (g : Pause s t w x p) (b : (code r).Peak (len s) G p)
    (m : (code r).Slide (code v) 0 1 (len s+1)) (pr : Same (code w) (code v) (len t)) :
    (code w).Short (len t) (code v) (len t) (len t) := by
  have n : len t = len s+1 := by rw [g.left,g.right]
  have k : (code v) second (p+1) (len t) := by rw [n];exact m.carry (Nat.lt_succ_self _) b.bit
  have low : ¬(code w) second (p+1) (len t) := fun e => gap.not_ge (g.low.2 _ e)
  refine ⟨?_,fun h => low ((h g.parent.path.lt).mpr k)⟩
  intro i h l y z
  rcases lt_trichotomy i (p+1) with t'|rfl|t'
  · exact ⟨_,_,t',g.parent.path.lt,k,low⟩
  · exact (z (lower k ((pr.loc g.parent.path.lt).mp (loc y)) ((g.low.2 _ y).trans gap.le))).elim
  exact (g.parent.last t' (touch y)).elim

theorem Pause.lower_ok (g : Pause s t w x p) (y : v.val = t.val ++ [t.val[p+1]'g.parent.path.lt + 1]) :
    ¬ Dynamics.Lex w v := by
  have e := g.word
  have r := g.more
  generalize z : w.val[len t]'g.fresh = i at e r
  generalize h : w.val.drop (len t+1) = l at e
  intro b
  change Earlier w.val v.val at b
  rw [e,y] at b
  have k : i :: l < [t.val[p+1]'g.parent.path.lt+1] := (append_iff _).mp b
  rcases List.cons_lt_cons_iff.mp k with k|⟨_,k⟩
  · omega
  exact (show ∀ w : Word, ¬Earlier w [] from fun _ f => by cases f) _ k
end R5Z.Letter
