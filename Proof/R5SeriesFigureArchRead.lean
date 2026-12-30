import R5SeriesFigureArchUnique

/-! 从末段的 ε 点恢复相邻段内的幂指数。 -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace R5Series.Figure.Gate.Arch
open Fall (Mark Read four project marked)
open Wave (Real row row_zero row_succ row_len row_width)
open Nest (Matched)
open R5Translator (EqualRank)
variable {K j r i n m : ℕ} {p q s t a b c d z : Data} {ls : List Data} {δ : Bool}
open Fall (unY whole raise)

def backY (δ : Bool) (s t : List ℕ) := if δ then Fall.undoY s.length t else unY s.length t

def backB (s t : BTBMS.Forest) := pullB s.cols.length 0 t

def restore (δ : Bool) (s t : Data) : Data := (backY δ s.1 t.1,backB s.2 t.2)

namespace Seat
variable (v : Seat K j r p q ls z)
include v

theorem restore_project (δ : Bool) (d : Index K c) (u : c.2 < (four (row z n)).2) :
    restore δ (row z n) (project δ (row z n) c) = c := by
  obtain ⟨g,l,h⟩ := v.bounds δ d u
  have a0 := (Wave.legY (g.lower (v.floor n).matched.1 l.le) (g.upper (v.floor n).matched.2 h)).1
  have w := (Zero.lower (v.short n)).1
  have b0 := (v.short n).1.positive
  rw [Nest.Floor.wide] at b0
  have m0 : Short K c := ⟨d,u.trans (v.cap_four n)⟩
  have e := (Zero.lower (v.short n)).2.2.1.trans (Zero.lower m0).2.2.1.symm
  simp only [restore,backY,backB]
  cases δ
  · rw [if_neg (by decide),unY,a0,project,if_neg (by decide : ¬false = true),whole,Fall.enter,Fall.unpower _ _ b0]
    split
    · rw [if_pos (Zero.under m0 _),List.take_append_of_le_length w.le,e,List.drop_left,List.take_append_drop]
    rfl
  rw [if_pos rfl,Fall.undoY,project,if_pos rfl,raise,Fall.unpower _ _ b0,List.take_append_of_le_length w.le,
    e,List.drop_left,List.map_map,show Nat.pred ∘ Nat.succ = id from rfl,List.map_id,List.take_append_drop]
theorem sizes (δ : Bool) (d : Index K c) (u : c.2 < (four (row z n)).2) :
    let t := project δ (row z n) c
    (row z n).1.length < t.1.length ∧ width t = width (row z n) + width c ∧
      (δ = true → c.1.length < t.1.length) ∧ width c < width t := by
  have w := (Zero.lower (v.short n)).1
  have h : width (project δ (row z n) c) = width (row z n) + width c := by
    rw [Nest.Floor.wide,Nest.Floor.wide,Nest.Floor.wide]
    cases δ <;> exact Fall.power_cols _ _
  have r := (v.short n).1.positive
  refine ⟨?_,h,?_,by omega⟩
  · obtain ⟨e,l,g⟩ := v.bounds δ d u
    have a := (Wave.legY (e.lower (v.floor n).matched.1 l.le) (e.upper (v.floor n).matched.2 g)).1
    apply lt_of_not_ge;intro z
    have f := a.symm.trans (List.take_of_length_le z)
    rcases e with e|e
    · exact l.ne (((v.floor n).matched.1.rank.identify e).mp f)
    exact l.ne (((v.short n).1.equal e).mp f)
  intro e;subst δ;rw [project,if_pos rfl,raise,List.length_append,List.length_map,List.length_drop];omega

end Seat
end R5Series.Figure.Gate.Arch
