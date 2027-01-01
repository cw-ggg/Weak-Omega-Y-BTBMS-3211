import R5ZRaisedYDescent
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace R5ZRaisedY
open OmegaY.Normalization Scale Table Machine
open OmegaY.Expansion Dynamics
open R5Z R5Z.Letter R5Z.StrongRun R5Z.LetterRun R5ZZoneYRun
variable {s t : Expr} {x d u v w : Word} {xs ds : Blocks}

theorem front_grid (a : s.val = base x) (b : t.val = base v) :
    (grid s.val).take 3 = (grid t.val).take 3 := by
  have c : Same (code s) (code t) 3 := code_front (front:=anchor) (tail:=x) (tail':=v) a b
  apply List.ext_getElem?
  intro j
  rw [List.getElem?_take,List.getElem?_take]
  split
  · next k =>
      have l : j < len s := by simp [len,a,base,anchor];omega
      have r : j < len t := by simp [len,b,base,anchor];omega
      rw [row_at s l,row_at t r,row,row]
      apply congrArg some
      apply List.map_congr_left
      intro i _
      apply slot_unique (mark_ok s l i)
      have y := mark_ok t r i
      change Letter.Slot (code s) i j (mark t i j)
      cases g : mark t i j with
      | none => rw [g] at y;exact fun h z => y _ ((c k).mp z)
      | some => rw [g] at y;exact ⟨(c k).mpr y.1,fun h z => y.2 _ ((c k).mp z)⟩
  rfl

/-- 非公共行，按式 (2) 重复第二格。 -/
def Rows (x d : Word) := (grid (base x)).drop 3 = ((grid (fullHead d)).drop 2).map upRow

theorem pair_iff (a : Seven x) : Pair x d ↔ Rows x d ∧ R5ZYZone.Internal d := by
  refine ⟨fun p => ⟨p.1.2.2,p.2⟩,?_⟩
  rintro ⟨p,k⟩
  obtain ⟨v,rfl,g⟩ := a
  obtain ⟨s,b,_⟩ := R5Z.Thin.head_of_high (l:=4::7::v) (by
    simp only [List.forall_mem_cons];exact ⟨by decide,by decide,fun _ h => le_trans (by decide : 4 ≤ 7) (g _ h).le⟩)
  refine ⟨⟨⟨s,b⟩,?_,p⟩,k⟩
  obtain ⟨⟨w,rfl,_⟩,t,e,_⟩ := k
  have h := front_grid (x:=7::v) (v:=w) b e
  rw [b,e] at h;exact h

theorem local_pairs (a : Sevens xs) (k : ∀ x ∈ xs, ∃ d, Rows x d ∧ R5ZYZone.Internal d) :
    ∃ ds, Pairs xs ds := by
  induction xs with
  | nil => exact ⟨[],.nil⟩
  | cons x xs ih =>
    obtain ⟨d,g⟩ := k _ List.mem_cons_self
    obtain ⟨ds,p⟩ := ih (fun _ y => a _ (.tail _ y)) (fun _ y => k _ (.tail _ y))
    exact ⟨d :: ds,.cons ((pair_iff (a _ List.mem_cons_self)).mpr g) p⟩

theorem lower_iff (a : Seven x) (k : ∃ d, Rows x d ∧ R5ZYZone.Internal d) :
    lowerY x = some d ↔ Rows x d ∧ R5ZYZone.Internal d := by
  refine ⟨fun e => ?_,fun h => (grid_spec ((pair_iff a).mpr h).1 h.2).1⟩
  obtain ⟨w,h⟩ := k
  obtain rfl := Option.some.inj (e.symm.trans (grid_spec ((pair_iff a).mpr h).1 h.2).1)
  exact h
end R5ZRaisedY
