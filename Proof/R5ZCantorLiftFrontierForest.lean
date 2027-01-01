import R5ZCantorLiftFrontierTrace
/-! Compare two actual presentations using an order book for this pair only.
    The second forest may have been computed in the opposite direction. -/
set_option autoImplicit false
set_option maxHeartbeats 3300000
namespace R5Z.Cantor.Queries.LiftRun.Frontier
open R5ZTipOrder (Book Local Preserves All forestLT Same)
open R5ZTipStruct (Scope forest Law read_forest fresh)
variable {α β : Type} [LinearOrder α] [LinearOrder β] [SizeOf α] [SizeOf β]
  {A : Book α} {B : Book β} {G : α → β → Prop} {f : R5ZTipStruct.Pass α β}
  {g : R5ZTipStruct.Pass β α} {l t : Trees α} {r u : Trees β}

/-- A local witness at the actual starting index. The log and the two
budgets are independent of those of any other occurrence. -/
def Moved (A : Book α) (B : Book β) (G : α → β → Prop) (f : R5ZTipStruct.Pass α β)
    (l : Trees α) (r : Trees β) : Prop :=
  ∃ p m n log, Local A B G f p m ∧ All p.tree l ∧ forest A.code B.code f m n l = some (log,r)

theorem Moved.compare (p : R5ZTipOrder.Preserves (· < ·) (· < ·) G)
    (a : Moved A B G f l r) (b : Moved A B G f t u) :
    Same (forestLT A.side) (forestLT B.side) l t r u := by
  obtain ⟨_,_,_,_,h,v,e⟩ := a
  obtain ⟨_,_,_,_,k,w,d⟩ := b
  exact R5ZTipOrder.forests h k p v w e d

theorem Moved.reverse {m n : ℕ} {log : List (β × α)} {p : Scope β} {q : Scope α}
    (h : Law B.code A.code g f p q m) (v : All p.tree u)
    (e : forest B.code A.code g m n u = some (log,t))
    (a : Local A B G f q m) (w : All q.tree t) : Moved A B G f t u := by
  let k := max n (sizeOf u + 1)
  have lt : sizeOf u < k := Nat.lt_of_succ_le (le_max_right _ _)
  exact ⟨q,m,k,_,a,w,(read_forest h v e (le_max_left _ _) lt).1⟩

variable {x z : α} {y w : β}

def Compared (x z : α) (y w : β) (l t : Trees α) (r u : Trees β) :=
  ∃ (A : Book α) (B : Book β) (G : α → β → Prop) (f : R5ZTipStruct.Pass α β),
    Same (· < ·) (forestLT A.side) x z l t ∧ Same (· < ·) (forestLT B.side) y w r u ∧
    R5ZTipOrder.Preserves (· < ·) (· < ·) G ∧ Moved A B G f l r ∧ Moved A B G f t u

theorem Compared.order (c : Compared x z y w l t r u) : Same (· < ·) (· < ·) x z y w := by
  obtain ⟨_,_,_,_,a,b,p,e,d⟩ := c
  have i := e.compare p d
  exact ⟨a.1.trans (i.1.trans b.1.symm),a.2.trans (i.2.trans b.2.symm)⟩

theorem opposite {m n : ℕ} {log : List (β × α)} {p : Scope β} {q : Scope α}
    (src : Same (· < ·) (forestLT A.side) x z l t)
    (dst : Same (· < ·) (forestLT B.side) y w r u)
    (pres : R5ZTipOrder.Preserves (· < ·) (· < ·) G) (first : Moved A B G f l r)
    (h : Law B.code A.code g f p q m) (v : All p.tree u)
    (e : forest B.code A.code g m n u = some (log,t))
    (a : Local A B G f q m) (b : All q.tree t) : Compared x z y w l t r u :=
  ⟨A,B,G,f,src,dst,pres,first,Moved.reverse h v e a b⟩
end R5Z.Cantor.Queries.LiftRun.Frontier
