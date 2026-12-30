import R5SeriesFigureWaveSegment

/-! 先截原单出口，再越过有限个 4 或双零父号列，按本侧的长度读取内部指数。 -/
set_option autoImplicit false
set_option maxHeartbeats 1450000
namespace R5Series.Figure.Gate.Wave
open Fall (Mark Read four project raise whole unY undoY)
open Nest (Matched)
open R5Translator (EqualRank)
open BTBMS (Forest)
variable {K j r n m : ℕ} {p q s t : Data} {δ : Bool}

def backY (δ : Bool) (y : List ℕ) :=
  let i := spanY y + countY y
  if δ then Fall.undoY i y else unY i y

def backB (x : Forest) := pullB (spanB x + countB x) 0 x

def restore (δ : Bool) (t : Data) : Data := (backY δ t.1,backB t.2)

theorem bounds (δ : Bool) (b : Mark K j r p s) (d : Index K q) (u : q.2 < (four (row s n)).2) :
    let t := project δ (row s n) q
    Real K t ∧ (row s n).2 < t.2 ∧ t.2 < (four (row s n)).2 := by
  cases δ
  · obtain ⟨e,_,v,f⟩ := Fall.point (floor b n) (cap b n) d u;exact ⟨.inl e,v,f⟩
  obtain ⟨e,v,f⟩ := Fall.raised (floor b n) d u;exact ⟨.inr e,v,f⟩

theorem locate (δ : Bool) (b : Mark K j r p s) (d : Index K q) (u : q.2 < (four (row s n)).2) :
    Position j n p s (project δ (row s n) q) := by
  obtain ⟨e,l,h⟩ := bounds δ b d u;exact position b e l.le h

theorem restore_project (δ : Bool) (b : Mark K j r p s) (d : Index K q) (u : q.2 < (four (row s n)).2) :
    restore δ (project δ (row s n) q) = q := by
  have a := locate δ b d u
  have w := (Zero.lower (row_short b n)).1
  have z := (row_short b n).1.positive
  rw [Nest.Floor.wide] at z
  have m : Short K q := ⟨d,u.trans (cap b n)⟩
  have e := (Zero.lower (row_short b n)).2.2.1.trans (Zero.lower m).2.2.1.symm
  simp only [restore,backY,backB,a.first_len,a.second_len,a.left_count,a.right_count,
    ← row_len,← row_width]
  rw [Nest.Floor.wide]
  cases δ
  · rw [if_neg (by decide),unY,a.first_pre,project,if_neg (by decide : ¬false = true),whole,Fall.enter,Fall.unpower _ _ z]
    split
    · rw [if_pos (Zero.under m _),List.take_append_of_le_length w.le,e,List.drop_left,List.take_append_drop]
    rfl
  rw [if_pos rfl,Fall.undoY,project,if_pos rfl,raise,Fall.unpower _ _ z,List.take_append_of_le_length w.le,
    e,List.drop_left,List.map_map,show Nat.pred ∘ Nat.succ = id from rfl,List.map_id,List.take_append_drop]

theorem sizes (δ : Bool) (b : Mark K j r p s) (d : Index K q) (u : q.2 < (four (row s n)).2) :
    let t := project δ (row s n) q
    (row s n).1.length < t.1.length ∧ width t = width (row s n) + width q ∧
      (δ = true → q.1.length < t.1.length) ∧ width q < width t := by
  have w := (Zero.lower (row_short b n)).1
  have h : width (project δ (row s n) q) = width (row s n) + width q := by
    rw [Nest.Floor.wide,Nest.Floor.wide,Nest.Floor.wide]
    cases δ <;> exact Fall.power_cols _ _
  have r := (row_short b n).1.positive
  refine ⟨?_,h,?_,by omega⟩
  · have a := (locate δ b d u).first_pre
    obtain ⟨e,l,_⟩ := bounds δ b d u
    apply lt_of_not_ge;intro z
    have f := a.symm.trans (List.take_of_length_le z)
    rcases e with e|e
    · exact l.ne (((floor b n).matched.1.rank.identify e).mp f)
    exact l.ne (((row_short b n).1.equal e).mp f)
  intro e;subst δ;rw [project,if_pos rfl,raise,List.length_append,List.length_map,List.length_drop];omega

end R5Series.Figure.Gate.Wave
