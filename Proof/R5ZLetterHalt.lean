import R5ZLetterBackward

/-! 从输入表直接读首个停点，在其前逐格逆搬，不把直接像或成功回写当作输入条件。 -/
set_option autoImplicit false
set_option maxHeartbeats 1700000
namespace R5Z.Letter
open OmegaY.Normalization Scale Table R5Series
open OmegaY.Expansion Dynamics
variable {s t r v w : Expr} {x p j i n m : ℕ}

def LowParent (w : Expr) (j i : ℕ) :=
  (code w).Child i j ∧ Slot (code w) i j (some G)

def Stop (w : Expr) (j : ℕ) := j = len w ∨ ∃ a : j < len w,
  w.val[j] ≤ 4 ∨ ∃ p, LowParent w j p

def Halt (w : Expr) (n : ℕ) := 2 ≤ n ∧ Stop w n ∧ ∀ j, 2 ≤ j → j < n → ¬Stop w j

theorem Halt.unique (g : Halt w n) (b : Halt w m) : n = m :=
  le_antisymm (le_of_not_gt (fun h => g.2.2 _ b.1 h b.2.1)) (le_of_not_gt (fun h => b.2.2 _ g.1 h g.2.1))

theorem LowParent.unique (a : LowParent w n i) (b : LowParent w n j) : i = j :=
  le_antisymm (le_of_not_gt (fun h => b.1.last h a.1.path)) (le_of_not_gt (fun h => a.1.last h b.1.path))

theorem ExactCopy.halt (g : ExactCopy s t x) (e : w.val.take (len t) = t.val) (l : len t ≤ len w)
    (z : Stop w (len t)) : Halt w (len t) := by
  refine ⟨g.target.wide.le,z,?_⟩
  intro j k y b
  have f : Dynamics.take w (len t) = t := Subtype.ext e
  have pre : Same (code t) (code w) (len t) := by
    have r := take_same (code w) (len t);rwa [←code_take,f] at r
  have h := y.trans_le l
  obtain ⟨_,v|⟨p,a,r⟩⟩ := b.resolve_left h.ne
  · have u := g.high.strict k y
    have d := congrArg (fun b => b[j]?) e
    simp only [List.getElem?_take,if_pos y,List.getElem?_eq_getElem h,List.getElem?_eq_getElem y] at d
    exact u.not_ge ((Option.some.inj d).symm.le.trans v)
  apply g.no_low k y (p:=p)
  · refine ⟨touch ((pre y).mpr r.1),?_⟩
    rintro i m ⟨_,t⟩
    exact a.last m (touch ((pre y).mp t))
  exact ⟨(pre y).mpr r.1,fun _ v => r.2 _ ((pre y).mp v)⟩

def Segment (w : Expr) (n : ℕ) (s : Expr) :=
  if n = 2 then s.val = [1] else ReverseRows s (Dynamics.take w n) (n-2)

theorem Segment.unique (a : Segment w n s) (b : Segment w n t) : s = t := by
  unfold Segment at a b
  split at a <;> rename_i h
  · rw [if_pos h] at b;exact Subtype.ext (a.trans b.symm)
  rw [if_neg h] at b;exact a.unique b

theorem ExactCopy.segment (g : ExactCopy s t x) (e : w.val.take (len t) = t.val) : Segment w (len t) s := by
  have f : Dynamics.take w (len t) = t := Subtype.ext e
  rw [Segment,if_neg g.target.wide.ne',f,show len t - 2 = x by have := g.right;omega]
  exact g.reverse

theorem Strong.parent (g : Strong w) (b : 1 < j) (l : j < len w) :
    ∃ p, 0 < p ∧ (code w).Child p j := by
  obtain ⟨k,i,v,h,_⟩ := g.upper b (l.trans_eq (code_n _).symm)
  have u : ∀ p, (code w).Touch p j → p ≤ j := fun _ z => z.lt.le
  letI : DecidablePred (fun p => (code w).Touch p j) := Classical.decPred _
  have e : i ≤ Nat.findGreatest (fun p => (code w).Touch p j) j := Nat.le_findGreatest (lt v).le (touch v)
  exact ⟨_,h.trans e,Nat.findGreatest_spec (P:=fun p => (code w).Touch p j) (lt v).le (touch v),
    fun f z => f.not_ge (Nat.le_findGreatest (u _ z) z)⟩
end R5Z.Letter
