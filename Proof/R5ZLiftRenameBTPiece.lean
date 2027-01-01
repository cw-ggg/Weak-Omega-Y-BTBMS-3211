import R5ZLiftRenameBTAppend

/-! 把双裸孩子的对齐搬入不同宽度的父栈。 -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace R5ZLiftRenameBT
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.Phys R5ZFan R5ZSupportBT R5ZBTZone
open R5ZZoneBTRun R5ZRenameBT
open R5ZRenameBTFull (Move colsUp relocate)
open R5ZBTMaterial (paintAll)
variable {R : Forest → Forest → Prop} {s t u v : Forward} {f g : ℕ → ℕ} {n p q m i j : ℕ}
  {cs ds as bs : List Column}
open R5ZTreeBT (put_exit)
variable {x y : Forest} {a b : Layer}

theorem slide (l : Live s 0) (k : f 0 = 0) (h : 0 < t.length) :
    Move [some 0,some 1] [some 0,some 1] (extend [some 0] [some 0] id)
      (s ++ [some n]) (t ++ [some n]) (extend s t f) 1 1 (s.length-1) (t.length-1) := by
  have j := l.lt
  refine ⟨by decide,by decide,by simp;omega,by simp;omega,?_,?_⟩
  · intro p g
    have z : p < 2 := g.lt
    rcases (show p = 0 ∨ p = 1 by omega) with rfl|rfl
    · exact l.append _
    rw [show shiftVal 1 (s.length-1) 1 = s.length by simp [shiftVal];omega]
    exact ⟨n,List.getElem?_concat_length⟩
  intro p g
  have z : p < 2 := g.lt
  rcases (show p = 0 ∨ p = 1 by omega) with rfl|rfl
  · change extend s t f 0 = 0;rw [extend,if_pos j,k]
  change extend s t f _ = shiftVal 1 (t.length-1) 1
  rw [show shiftVal 1 (s.length-1) 1 = s.length by simp [shiftVal];omega,extend,if_neg (lt_irrefl _)]
  simp [shiftVal];omega

theorem after_pair (l : Live s p) (z : Live s 0) (k : f 0 = 0)
    (a : Align R (s ++ [some n]) (t ++ [some n]) (extend s t f) (n+1) cs ds) :
    Align R s t f n (pair p::cs) (pair (f p)::ds) := by
  let es : Slots := [(p,.empty,.empty),(0,.empty,.empty)]
  have eq : dst f es = pair (f p) := by simp [dst,es,k,pair,bare,lowRoot]
  rw [←eq]
  exact .keep es rfl rfl (by simp [es,l,z]) (by simp [es];exact .nil) a

theorem prepend (hx : DoubleBlock x) (hy : DoubleBlock y)
    (w : Align R [some 0,some 1] [some 0,some 1] (extend [some 0] [some 0] id) 2 x.cols.tail y.cols.tail)
    (j : Piece R a b) : Piece R ⟨x::a.kids,a.val⟩ ⟨y::b.kids,b.val⟩ := by
  refine ⟨⟨j.1.1,List.forall_mem_cons.mpr ⟨hx,j.1.2⟩⟩,
    ⟨j.2.1.1,List.forall_mem_cons.mpr ⟨hy,j.2.1.2⟩⟩,?_⟩
  intro s t f n p l r z k
  have e := relocate w (slide (n:=n) z k (Nat.zero_le _ |>.trans_lt r)) (n+1)
  have up (a : Forest) (i : ℕ) : colsUp 1 i a.cols.tail = (shift 1 i (.node a.cols.tail)).cols := by
    rw [ker_shift_node,Tree.cols]
  rw [up,up] at e
  rw [put_cons,put_cons,List.cons_append,List.cons_append]
  apply after_pair l z k
  refine splice e (fun i m => of_decide_eq_true (R5ZTreeBT.high_shift l.lt hx (bare i) m))
    (fun i m => of_decide_eq_true (R5ZTreeBT.high_shift r hy (bare i) m))
    (put_exit j.1.1 _ _) (put_exit j.2.1.1 _ _) ?_
  have len {d : Forest} (h : DoubleBlock d) (s : Forward) :
      (skip (s ++ [some n]) (colsUp 1 (s.length-1) d.cols.tail).length).length = s.length + d.cols.length := by
    have y : 0 < d.cols.length := R5ZTreeBT.pos h
    simp [skip,colsUp];omega
  have q := j.2.2 (n:=n+1) (p:=p) (f:=extend s t f)
    (s:=skip (s ++ [some n]) (colsUp 1 (s.length-1) x.cols.tail).length)
    (t:=skip (t ++ [some n]) (colsUp 1 (t.length-1) y.cols.tail).length)
    ((l.append _).append _) (by rw [len hy,extend,if_pos l.lt];omega)
    ((z.append _).append _) (by rw [extend,if_pos z.lt,k])
  rw [len hx,len hy,show extend s t f p = f p by rw [extend,if_pos l.lt]] at q
  rw [←up,←up]
  exact q
end R5ZLiftRenameBT
