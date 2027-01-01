import R5ZTipRoom

namespace R5ZTipRoom
open R5Z.Cantor R5Z.Cantor.Queries R5Z.Cantor.Queries.LiftRun
open R5ZTipStruct (Pass Scope Tree forest grows)
open R5ZTipOrder (Book Local All Same forestLT)
open R5ZHullDescent (U)
open R5ZTipDepth (Machine limit)
set_option maxHeartbeats 2300000
variable {X Z : Type} [LinearOrder X] {A : LiftRun X} {D : LiftRun Z} {F : Face X}
  {P : Machine X Z} {d b : X}

theorem widen (l : d ≤ b) {x : X} (i : Domain A F d x) : Domain A F b x := by
  obtain ⟨n,j⟩ := i
  refine ⟨n,R5ZHullDescent.extend_layer ?_ j⟩
  rintro h ⟨v,t,y,k,z⟩
  exact ⟨v,t,y,k,z.trans_le l⟩

variable [SizeOf X] [LinearOrder Z] [SizeOf Z] {E : Book X} {J : Book Z}
  {f g : Pass X Z} {p q : Scope X} {m n : ℕ}

/-- 一侧已验证的局部程序只需改变结论图。压名和程序均保留原起点。 -/
theorem larger (l : d ≤ b) (k : Local E J (Graph A D F d P) f p m) :
    Local E J (Graph A D F b P) f p m where
  small := k.small
  tail := k.tail
  tree := k.tree
  kids := k.kids
  fees := k.fees
  high := k.high
  atom := k.atom
  even := by
    intro _ _ _ j _ _ _ _ _ _ _ _ read go run write
    have u := k.even j read go run write
    refine ⟨u.src,u.pool,u.names,u.values,u.back,u.dst,?_⟩
    intro a c l₁ l₂ o r len M w π s h z left right
    obtain ⟨i,t⟩ := u.natural a c l₁ l₂ o r len M w π s h z left right
    exact ⟨widen l i,t⟩

/-- 两次程序可用不同头预算、不同稳定扩表、不同起点、不同结构预算。
比较的上界只取两个压紧代表中较大的一枚。 -/
theorem forests {l r : List (Tree X)} {u v : List (Tree Z)} {s t : ℕ} {log log' : List (X × Z)}
    {G : Face Z} {W : Z → Prop}
    (seg : Segment F G (Domain A F (max d b)) W (limit A D P))
    (a : Local E J (Graph A D F d P) f p m) (k : Local E J (Graph A D F b P) g q n)
    (i : All p.tree l) (j : All q.tree r)
    (left : forest E.code J.code f m s l = some (log,u))
    (right : forest E.code J.code g n t r = some (log',v)) :
    Same (forestLT E.side) (forestLT J.side) l r u v := by
  have w := R5ZTipExtend.preserves seg
  exact Same.list
    (R5ZTipOrder.change_forest w (larger (le_max_left d b) a) i
      ((grows (le_max_left s t)).tree.batch _ _ left))
    (R5ZTipOrder.change_forest w (larger (le_max_right d b) k) j
      ((grows (le_max_right s t)).tree.batch _ _ right))
    (R5ZTipOrder.preserves E J w _).tree
end R5ZTipRoom
