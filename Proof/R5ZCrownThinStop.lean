import R5ZCrownThinAppend

/-! 强前段后还有 3 时，重新核实第一个停点、逆搬和输出。 -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace R5Z.CrownThin
open OmegaY.Normalization Scale Table R5Series
open OmegaY.Expansion Dynamics
open Letter
variable {s t r v w : Expr} {a d : List ℕ} {i x p : ℕ}

/-- `last_parent` 取最右非空格。单块中每个可能被访问的列均通过 `need(p > 0)`。 -/
theorem last_parent (b : R5Z.Thin.Block w) (h : 1 < i) (l : i < len w) :
    ∃! p, 0 < p ∧ (code w).Child p i := by
  have y := b.link h (l.trans_eq (code_n _).symm)
  letI : DecidablePred (fun p => (code w).Touch p i) := Classical.decPred _
  have e : 1 ≤ Nat.findGreatest (fun p => (code w).Touch p i) i :=
    Nat.le_findGreatest h.le (touch y)
  have z : (code w).Child (Nat.findGreatest (fun p => (code w).Touch p i) i) i :=
    ⟨Nat.findGreatest_spec (P:=fun p => (code w).Touch p i) h.le (touch y),
      fun f v => f.not_ge (Nat.le_findGreatest v.lt.le v)⟩
  refine ⟨_,⟨e,z⟩,?_⟩
  rintro p ⟨_,u⟩
  exact le_antisymm (le_of_not_gt (fun f => z.last f u.path))
    (le_of_not_gt (fun f => u.last f z.path))

theorem trim (h : 2 ∉ a) (f : d = [] ∨ ∃ l, d = 2 :: l) : front (a ++ d) = a := by
  have z : ∀ j ∈ a, (j != 2) = true := by
    intro j m;exact bne_iff_ne.mpr (fun y => h (y ▸ m))
  rw [front,List.takeWhile_append_of_pos z]
  rcases f with rfl|⟨_,rfl⟩ <;> simp

theorem small_first (y : w.val = 1 :: 2 :: i :: a) (b : i ≤ 4) (e : r = w) : Loop w r := by
  subst r
  have l : 2 < len w := by rw [len,y];simp
  let o := Dynamics.take w 1
  have z : o.val = [1] := by change w.val.take 1 = _;rw [y];rfl
  have c := congrArg (fun v => v[2]?) y
  rw [List.getElem?_eq_getElem l] at c
  have g : w.val[2] ≤ 4 := (show w.val[2] = i from Option.some.inj c).le.trans b
  rw [Loop,if_neg l.ne']
  exact ⟨2,o,⟨le_rfl,.inr ⟨l,.inl g⟩,fun _ k m => (m.not_ge k).elim⟩,
    by rw [Segment,if_pos rfl];exact z,.inr (.inl ⟨l,g,by rw [z,y];rfl⟩)⟩

theorem small_later (g : ExactCopy s t x) (y : w.val = t.val ++ i :: a) (b : i ≤ 4)
    (e : r.val = s.val ++ w.val.tail) : Loop w r := by
  have l : len t < len w := by unfold len;rw [y];simp
  have h : w.val.take (len t) = t.val := by rw [y];exact List.take_left
  have v := congrArg (List.drop (len t)) y
  rw [List.drop_eq_getElem_cons l] at v
  conv at v => rhs;unfold len;rw [List.drop_left]
  have c := (List.cons.inj v).1.le.trans b
  rw [Loop,if_neg (g.target.wide.trans l).ne']
  exact ⟨_,_,g.halt h l.le (.inr ⟨l,.inl c⟩),g.segment h,.inr (.inl ⟨l,c,e⟩)⟩

/-- 早先只付最低行的列仍是停点，但已不可能是末列。 -/
theorem low_later (g : Pause s t v x p) (y : w.val = v.val ++ 3 :: a)
    (e : r.val = (s.val ++ [s.val[p]'g.old + 1]) ++ w.val.tail) : Loop w r := by
  have l : len v < len w := by unfold len;rw [y];simp
  have k := g.fresh.trans l
  have h : w.val.take (len t) = t.val := by
    rw [y,List.take_append_of_le_length g.fresh.le,g.front]
  have m : Same (code v) (code w) (len v) := code_front (tail:=[]) (List.append_nil _).symm y
  have z : LowParent w (len t) (p+1) := by
    refine ⟨⟨touch ((m g.fresh).mp g.low.1),?_⟩,(m g.fresh).mp g.low.1,
      fun _ f => g.low.2 _ ((m g.fresh).mpr f)⟩
    rintro j b ⟨_,f⟩;exact g.parent.last b (touch ((m g.fresh).mpr f))
  have o : 4 < w.val[len t] := by
    have c := congrArg (fun u => u[len t]?) y
    rw [List.getElem?_eq_getElem k,List.getElem?_append_left g.fresh,List.getElem?_eq_getElem g.fresh] at c
    exact g.over_four.trans_eq (Option.some.inj c).symm
  rw [Loop,if_neg (g.target.wide.trans k).ne']
  refine ⟨_,_,g.halt h k.le (.inr ⟨k,.inr ⟨_,z⟩⟩),g.segment h,
    .inr (.inr ⟨k,o,_,z,g.old,?_⟩)⟩
  rw [if_neg (fun u => (Nat.succ_le_of_lt g.fresh).not_gt (l.trans_eq u.1))]
  exact e

end R5Z.CrownThin
