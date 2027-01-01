import R5ZLetterSplit

/-! 修正末列仍通过内部返回，并给出精确输入输出数词。 -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace R5Z.Letter
open OmegaY.Normalization Scale Table R5Series
open OmegaY.Expansion Dynamics
open R5Z.Failure (Local)
variable {A B C : Table} {a x i j : ℕ} {J h g : Addr} {s t : Expr}

theorem last_valid (v : Local C a) (r : Same B C x) (w : B.n = x+1)
    (f : AtMost B C x) : Local B a := by
  intro q d k l z
  have u := z.bound_end
  rw [w] at u
  rcases (Nat.le_of_lt_succ u).eq_or_lt with rfl|b
  · obtain ⟨X,h,y,b⟩ := z.failed
    have m := z.width
    exact v l ⟨m,z.start,X,h.source (r.symm.restrict (by omega)),y.trans r,b.trans_dom f⟩
  exact v l (z.change (r.symm.restrict b))

theorem Split.ceiling (u : Split A B a J x) (o : A.Ordered) (h : TallAt A a J x) :
    ∃ C, A.Moved B C a 1 x ∧ AtMost B C (x+1) := by
  obtain ⟨_,_,_,_,p,q,f⟩ := u.lower
  have y := (u.division o h).slide
  obtain ⟨C,v⟩ := move_last y u.cut
  refine ⟨C,v,?_⟩
  rcases v.pre.symm.tri with e|e|e
  · exact e.1
  · exact e.dom
  have z := q.no_between v.pre (v.ordered o u.ordered) e
  have l := Slide.strict_lt f v.slide u.cut (q.down_same.trans v.pre.symm) p.lt_down
  exact (l.not_ge z).elim

theorem Split.local_copy (u : Split A B a J x) (o : A.Ordered) (h : TallAt A a J x)
    (v : Local A a) : Local B (a+1) := by
  obtain ⟨C,r,k⟩ := u.ceiling o h
  exact last_valid (v.copy r.slide r.width.le) r.pre.symm u.width k

theorem Split.digits (u : Split (code s) (code t) a J x) :
    ∃ (m n : ℕ) (r v : Expr),
      s.val = s.val.take x ++ [m+2] ∧ r.val = s.val.take x ++ [m+1] ∧
      (code r).Slide (code v) a 1 (x+1) ∧
      v.val = t.val.take (x+1) ++ [n+1] ∧ t.val = t.val.take (x+1) ++ [n+2] := by
  obtain ⟨_,_,_,_,p,q,h⟩ := u.lower
  obtain ⟨r,m,b,z,f⟩ := R5Global.last_peak ((code_n _).symm.trans u.left) p
  obtain ⟨v,n,c,y,e⟩ := R5Global.last_peak ((code_n _).symm.trans u.width) q
  rw [b,c] at h
  exact ⟨m,n,r,v,f,z,h,y,e⟩

theorem Split.rank (u : Split (code s) (code t) a J x) (h : TallAt (code s) a J x) :
    OmegaY.Normalization.rank t = OmegaY.Normalization.rank s :=
  same_rank (u.division (code_order _) h).rank
end R5Z.Letter
