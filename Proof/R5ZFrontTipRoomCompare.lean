import R5ZFrontTipRoomLocal

/-! 两次运行可以方向相反。转置已成功的关系证据，不调用候选父头。 -/
set_option autoImplicit false
set_option maxHeartbeats 2900000
namespace R5ZFrontTipRoom
open R5Z.Cantor R5Z.Cantor.Queries R5Z.Cantor.Queries.LiftRun
open R5ZFrontBound (J)
open R5ZTipStruct (Tip Packet Tree Pass Scope forest grows)
open R5ZTipOrder (Book Repaint Local Preserves All Same forestLT trace Head Branch Piece Cost)
open R5ZTipExtend (Below)
variable {X Z : Type} [LinearOrder X] [SizeOf X] [LinearOrder Z] [SizeOf Z]
  {A : Book X} {B : Book Z} {F : Face X} {D : Face Z} {h : Option X} {k : Option Z}
  {f : X → Option Z} {g : Z → Option X} {G : X → Z → Prop} {H : Z → X → Prop} {m n : ℕ}
  {as : List (Tip X)} {bs : List (Tip Z)}

theorem reverse {x : X} {y : Z} {w : List (Packet X)} {v : List (Packet Z)}
    (e : Repaint A B G m x w y v as bs) (rev : ∀ x y, G x y → H y x) :
    Repaint B A H m y v x w bs as := by
  refine ⟨e.dst,e.src,e.right,e.left,?_⟩
  intro t l j i len ext M large z u r s
  refine rev _ _ (e.natural l t i j len.symm ?_ M large u z s r)
  intro d a b p q
  obtain ⟨o,r',s'⟩ := ext d b a q p
  exact ⟨o,s',r'⟩

theorem transpose {U V : Type} {R : U → V → Prop} {S : V → U → Prop} {l : List U} {t : List V}
    (e : List.Forall₂ R l t) (r : ∀ x y, R x y → S y x) : List.Forall₂ S t l := by
  induction e with
  | nil => exact .nil
  | cons i _ ih => exact .cons (r _ _ i) ih

/-- 反向偶头只交换 Image 和共同表两列，无需给它的像父头任何界。 -/
theorem turn (A : Book X) (B : Book Z) (rev : ∀ x y, G x y → H y x) (n : ℕ) :
    (∀ x y, (trace A B G n).tip x y → (trace B A H n).tip y x) ∧
    (∀ x y, (trace A B G n).tree x y → (trace B A H n).tree y x) ∧
    (∀ x y, (trace A B G n).packet x y → (trace B A H n).packet y x) := by
  induction n with
  | zero => refine ⟨?_,?_,?_⟩ <;> intro _ _ i <;> exact False.elim i
  | succ n ih =>
    obtain ⟨tip,tree,packet⟩ := ih
    refine ⟨?_,?_,?_⟩ <;> intro x y i
    · cases i with
      | dual => exact Head.dual
      | odd j a b =>
        exact Head.odd j (transpose a (fun _ _ p => ⟨p.1.symm,packet _ _ p.2⟩)) (transpose b tree)
      | even j a b => exact Head.even j (reverse a rev) (transpose b tip)
    · cases i with
      | mk a b => exact Branch.mk (tip _ _ a) (packet _ _ b)
    cases i with
    | mk a b e =>
      obtain ⟨_,p,q,t,_⟩ := R5ZTipTails.change A.native.ready B.native.ready b
      obtain rfl := Option.some.inj (e.symm.trans p)
      exact Piece.mk (transpose a tree) t q

variable {l t : List (Tree X)} {r u : List (Tree Z)} {i j : ℕ}
  {s : Pass X Z} {p : Scope X} {log : List (X × Z)}

/-- 同向时也允许两种不同的头预算。 -/
theorem together {q : Scope X} {s' : Pass X Z} {log' : List (X × Z)}
    (pres : Preserves (· < ·) (· < ·) G) (a : Local A B G s p m) (b : Local A B G s' q n)
    (left : All p.tree l) (right : All q.tree t)
    (e : forest A.code B.code s m i l = some (log,r))
    (d : forest A.code B.code s' n j t = some (log',u)) : Same (forestLT A.side) (forestLT B.side) l t r u :=
  Same.list (R5ZTipOrder.change_forest pres a left ((grows (le_max_left i j)).tree.batch _ _ e))
    (R5ZTipOrder.change_forest pres b right ((grows (le_max_right i j)).tree.batch _ _ d))
    (R5ZTipOrder.preserves A B pres _).tree

/-- 两个实际程序各自在本侧检查 Local。共有的图只用于比较归纳。 -/
theorem opposite {q : Scope Z} {s' : Pass Z X} {log' : List (Z × X)}
    (pair : Frontier.Pair F D F.Fin D.Fin f g (J F h) (J D k))
    (a : Local A B (Below (J F h) f) s p m) (b : Local B A (Below (J D k) g) s' q n)
    (left : All p.tree l) (right : All q.tree u)
    (e : forest A.code B.code s m i l = some (log,r))
    (d : forest B.code A.code s' n j u = some (log',t)) : Same (forestLT A.side) (forestLT B.side) l t r u := by
  have pres := R5ZTipExtend.preserves pair.send
  have rev := R5ZTipExtend.preserves pair.back
  have back (y x) (k : Below (J D k) g y x) : Below (J F h) f x y :=
    ⟨(pair.back.result k.1 k.2).1,pair.redo _ k.1 _ k.2⟩
  exact Same.list (R5ZTipOrder.change_forest pres a left ((grows (le_max_left i j)).tree.batch _ _ e))
    (transpose (R5ZTipOrder.change_forest rev b right ((grows (le_max_right i j)).tree.batch _ _ d))
      (turn B A back _).2.1) (R5ZTipOrder.preserves A B pres _).tree
end R5ZFrontTipRoom
