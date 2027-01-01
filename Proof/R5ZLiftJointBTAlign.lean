import R5ZLiftJointBTOrder

/-! 在位置 1 后接普通片。两侧的列数独立改变，零位和根位始终活动。 -/
set_option autoImplicit false
set_option maxHeartbeats 2100000
namespace R5ZLiftJointBT
open BTBMS BTBMS.Closure R5Z.Phys R5ZFan R5ZSupportBT R5ZBTZone
open R5ZZoneBTRun R5ZTreeBT R5ZRenameBT
open R5ZRenameBTFull (Move relocate colsUp)
open R5ZRaiseImageBT (TailAlign tail_align)
open R5ZBTMaterial (paintAll)
variable {s t : Forward} {f : ℕ → ℕ} {n : ℕ} {R : Forest → Forest → Prop}
  {cs ds as bs : List Column} {S : List Forest} {g : Map} {x y : Forest} {a b u v : Layer}

structure Roots (s t : Forward) (f : ℕ → ℕ) : Prop where
  link : Link s t f
  zero : Live s 0
  one : Live s 1
  base : f 0 = 0
  root : f 1 = 1

theorem start : Roots [some 0,some 1] [some 0,some 1] (extend [some 0] [some 0] id) :=
  ⟨root_link.push 1,⟨0,rfl⟩,⟨1,rfl⟩,rfl,rfl⟩

theorem Roots.right (h : Roots s t f) : 1 < t.length := h.root ▸ (h.link.live h.one).lt

theorem Roots.next (h : Roots s t f) (n : ℕ) :
    Roots (s ++ [some n]) (t ++ [some n]) (extend s t f) :=
  ⟨h.link.push n,h.zero.append _,h.one.append _,by rw [extend,if_pos h.zero.lt,h.base],
    by rw [extend,if_pos h.one.lt,h.root]⟩

/-- 把联合计价中的拼接论证移到根位 1。每个裸口必须严格高于接缝。 -/
theorem append (a : Align R s t f n cs ds) (w : Roots s t f)
    (hi : ∀ p, bare p ∈ cs → 1 < p) (i : Exit 2 as) (j : Exit 2 bs)
    (k : ∀ {u v f' n'}, Roots u v f' → u.length = s.length + cs.length →
      v.length = t.length + ds.length → Align R u v f' n' as bs) :
    Align R s t f n (cs ++ as) (ds ++ bs) := by
  induction a with
  | nil => exact k w rfl rfl
  | keep es a b c d _ _ ih =>
    exact .keep es a b c d (ih (w.next _) (fun p m => hi p (.tail _ m))
      (fun h m v => k h (by simp at m ⊢;omega) (by simp at v ⊢;omega)))
  | @gap s t f n cs ds p us vs l r x y _ ih =>
    have m := hi p (.head _)
    have q : 1 < f p := w.root.symm.trans_lt (w.link.lt _ _ w.one l m)
    rw [List.cons_append,List.cons_append,List.append_assoc,List.append_assoc]
    apply Align.gap l r (R5ZRaiseJointBT.exit_more x (i.mono m)) (R5ZRaiseJointBT.exit_more y (j.mono q))
    apply ih ⟨w.link.skip _ _,w.zero.append _,w.one.append _,w.base,w.root⟩
      (fun p h => hi p (.tail _ (List.mem_append_right _ h)))
    intro u v g n h a b
    exact k h (by simp [skip,paintAll] at a ⊢;omega) (by simp [skip,paintAll] at b ⊢;omega)

def Placed (S : List Forest) (g : Map) (a b : Layer) :=
  ∀ {s t f n}, Roots s t f → Align (Related S g) s t f n (putLayer s.length 1 a) (putLayer t.length 1 b)

theorem join_tail (h : RealHead x) (k : RealHead y) (r : R5ZRenameBT.Result S g x y)
    (i : Blocks a) (j : Blocks b) (p : Placed S g a b) :
    TailAlign S g (join x a).cols.tail (join y b).cols.tail := by
  have l := pos h.1.1
  have m := pos k.1.1
  rw [join,join,Tree.cols,Tree.cols,List.tail_append_of_ne_nil (List.length_pos_iff.mp l),
    List.tail_append_of_ne_nil (List.length_pos_iff.mp m)]
  apply append (tail_align h.1.1 r) start _ (put_exit i.1 _ 1) (put_exit j.1 _ 1)
  · intro s t f n z e d
    unfold width at *
    simp only [List.length_cons,List.length_nil,List.length_tail] at e d
    rw [show x.cols.length+1 = s.length by omega,show y.cols.length+1 = t.length by omega]
    exact p z
  intro q o
  have le : 1 ≤ q := of_decide_eq_true (h.1.1.2 _ o)
  exact le.lt_of_ne fun e => h.2.1 (e.symm ▸ o)

theorem Roots.move (h : Roots s t f) (n : ℕ) :
    Move [some 0,some 1] [some 0,some 1] (extend [some 0] [some 0] id)
      (s ++ [some n]) (t ++ [some n]) (extend s t f) 1 1 (s.length-1) (t.length-1) := by
  have l := h.one.lt
  have m := h.right
  have two (i) (a : Live [some 0,some 1] i) : i = 0 ∨ i = 1 := by have : i < 2 := a.lt;omega
  refine ⟨by decide,by decide,by simp;omega,by simp;omega,?_,?_⟩
  · intro i a
    rcases two i a with rfl|rfl
    · exact h.zero.append _
    rw [shiftVal,if_pos le_rfl,Nat.add_sub_of_le l.le]
    exact ⟨n,List.getElem?_concat_length⟩
  intro i a
  rcases two i a with rfl|rfl
  · exact (h.next n).base
  change extend s t f (shiftVal 1 (s.length-1) 1) = shiftVal 1 (t.length-1) 1
  simp [shiftVal,Nat.add_sub_of_le l.le,Nat.add_sub_of_le m.le,extend]

/-- 先装双根，再按两个当前栈长分别平移孩子；余下兄弟从各自的新栈顶开始。 -/
theorem cons (h : DoubleBlock x) (k : DoubleBlock y)
    (r : TailAlign S g x.cols.tail y.cols.tail) (i : Blocks a) (j : Blocks b) (q : Placed S g a b) :
    Placed S g ⟨x::a.kids,a.val⟩ ⟨y::b.kids,b.val⟩ := by
  intro s t f n w
  let es : Slots := [(1,.empty,.empty),(0,.empty,.empty)]
  have eq : dst f es = pair 1 := by simp [dst,es,pair,bare,lowRoot,w.root,w.base]
  rw [put_cons,put_cons,List.cons_append,List.cons_append]
  rw [show pair 1 = src es from rfl]
  have a' : src es = dst f es := eq.symm
  nth_rw 2 [a']
  refine .keep es rfl rfl (by simp [es,w.one,w.zero]) ?_ ?_
  · intro e m
    simp [es] at m
    rcases m with rfl|rfl <;> exact .nil
  have c := relocate r (w.move n) (n+1)
  have high := high_shift w.one.lt h
  simp only [ker_shift_node] at high ⊢
  apply append c (w.next n) _ (put_exit (w:=a) i.1 _ 1) (put_exit (w:=b) j.1 _ 1)
  · intro u v f' n' z l m
    have lx := pos h
    have ly := pos k
    simp only [colsUp,List.length_append,List.length_singleton,List.length_map,List.length_tail] at l m
    unfold width at *
    rw [show s.length+x.cols.length = u.length by omega,show t.length+y.cols.length = v.length by omega]
    exact q z
  intro p o
  exact of_decide_eq_true (high (bare p) o)

end R5ZLiftJointBT
