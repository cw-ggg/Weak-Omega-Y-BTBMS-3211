import R5ZLiftRenameBTStable

/-! 在普通换名对齐的两列尾部续接。被跳过的区间与递归推进的区间长度可不同。 -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace R5ZLiftRenameBT
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.Phys R5ZFan R5ZSupportBT R5ZBTZone
open R5ZZoneBTRun R5ZRenameBT
open R5ZRenameBTFull (Move colsUp relocate)
open R5ZBTMaterial (paintAll)
variable {R : Forest → Forest → Prop} {s t u v : Forward} {f g : ℕ → ℕ} {n p q m i j : ℕ}
  {cs ds as bs : List Column}

theorem restack (a : Align R (skip s i) (skip t j) f n cs ds)
    (l : u.length = s.length+i) (r : v.length = t.length+j)
    (h : ∀ p, Live s p → Live u p) (k : ∀ p, Live s p → g p = f p) : Align R u v g m cs ds := by
  have z : Move (skip s i) (skip t j) f u v g 0 0 0 0 := by
    refine ⟨Nat.zero_le _,Nat.zero_le _,by simp [skip,l],by simp [skip,r],?_,?_⟩
    · intro p b;rw [shiftVal_zero];exact h p (unskip b)
    intro p b;rw [shiftVal_zero,shiftVal_zero];exact k p (unskip b)
  have b := relocate a z m
  rw [colsUp,show shiftVal 0 0 = id from funext (shiftVal_zero 0),
    show Tree.mapCol (α:=ℕ) id = id from funext treeMapCol_id,List.map_id,List.map_id] at b
  exact b

theorem exit_more (e : Exit q cs) (a : Exit p as) (b : p ≤ q) : Exit q (cs ++ as) := by
  cases cs with
  | nil => exact a.mono b
  | cons => exact e

theorem splice (a : Align R s t f n cs ds)
    (h : ∀ i, bare i ∈ cs → p ≤ i) (k : ∀ i, bare i ∈ ds → q ≤ i)
    (x : Exit p as) (y : Exit q bs)
    (b : Align R (skip s cs.length) (skip t ds.length) f n as bs) :
    Align R s t f n (cs ++ as) (ds ++ bs) := by
  induction a with
  | nil => simpa [skip] using b
  | @keep s t f n cs ds es z w l ir _ _ it =>
    refine .keep es z w l ir (it (fun _ j => h _ (.tail _ j)) (fun _ j => k _ (.tail _ j)) ?_)
    exact restack b (by simp [skip]) (by simp [skip])
      (fun _ j => (j.append _).append _) (fun _ j => by rw [extend,if_pos j.lt])
  | @gap s t f n cs ds i ls rs l r ex ey _ ih =>
    simp only [List.cons_append,List.append_assoc]
    refine .gap l r (exit_more ex x (h _ (.head _))) (exit_more ey y (k _ (.head _)))
      (ih (fun _ j => h _ (.tail _ (List.mem_append_right _ j)))
        (fun _ j => k _ (.tail _ (List.mem_append_right _ j))) ?_)
    exact restack b (by simp [skip,paintAll];omega) (by simp [skip,paintAll];omega)
      (fun _ j => (j.append _).append _) (fun _ _ => rfl)

open R5ZTreeBT (join Blocks put_exit join_double)

theorem tall {x : Forest} (a : RealHead x) : ∀ i, bare i ∈ x.cols.tail → 2 ≤ i := by
  intro i m
  have z : 1 ≤ i := of_decide_eq_true (a.1.1.2 _ m)
  exact z.lt_of_ne (fun e => a.2.1 (e ▸ m))

/-- 整片在任意栈位展开时，旧父号按栈对应，高头的孩子递归展开。 -/
def Piece (R : Forest → Forest → Prop) (a b : Layer) : Prop :=
  Blocks a ∧ Blocks b ∧ ∀ {s t : Forward} {f : ℕ → ℕ} {n p : ℕ},
    Live s p → f p < t.length → Live s 0 → f 0 = 0 →
    Align R s t f n (putLayer s.length p a) (putLayer t.length (f p) b)

variable {x y : Forest} {a b : Layer}

theorem join_align (hx : RealHead x) (hy : RealHead y)
    (r : Align R [some 0,some 1] [some 0,some 1] (extend [some 0] [some 0] id) 2 x.cols.tail y.cols.tail)
    (z : Piece R a b) :
    Align R [some 0,some 1] [some 0,some 1] (extend [some 0] [some 0] id) 2
      (join x a).cols.tail (join y b).cols.tail := by
  rw [join,join,Tree.cols,Tree.cols,List.tail_append_of_ne_nil (List.length_pos_iff.mp (R5ZTreeBT.pos hx.1.1)),
    List.tail_append_of_ne_nil (List.length_pos_iff.mp (R5ZTreeBT.pos hy.1.1))]
  refine splice r (tall hx) (tall hy) (put_exit z.1.1 _ _) (put_exit z.2.1.1 _ _) ?_
  have len {d : Forest} (h : RealHead d) : (skip [some 0,some 1] d.cols.tail.length).length = d.cols.length+1 := by
    have j : 0 < d.cols.length := R5ZTreeBT.pos h.1.1
    simp [skip];omega
  have w := z.2.2 (n:=2) (s:=skip [some 0,some 1] x.cols.tail.length)
    (t:=skip [some 0,some 1] y.cols.tail.length) (f:=extend [some 0] [some 0] id)
    (p:=1) ((show Live [some 0,some 1] 1 from ⟨1,rfl⟩).append _)
    (by change 1 < _;rw [len hy];exact Nat.succ_lt_succ (R5ZTreeBT.pos hy.1.1))
    ((show Live [some 0,some 1] 0 from ⟨0,rfl⟩).append _) rfl
  rw [len hx,len hy] at w;exact w
end R5ZLiftRenameBT
