import R5ZRaiseNativeBTLead
set_option maxHeartbeats 2200000
namespace R5ZRaiseNativeBT
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5ZFan R5ZSupportBT R5ZBTZone R5ZZoneBTRun
open R5ZBTMaterial hiding pair no_port
open R5ZRaisedBT hiding outer
open R5ZRenameBTFull (Move cursorAt Law Ticket col_mem)
variable {R : Layer → Forest → Prop} {s t u v : Forward} {f g : ℕ → ℕ} {n m i j r d a b p q k : ℕ}
  {cs ds as bs : List Column} {es us : Slots} {E F X Y : Forest} {c o z w : ColAddr}

theorem up_end (h : IsUpward E c k 0) : k = (parents E c).length := by
  obtain ⟨_,l,t⟩ := isUpward_iff_parents_D7.mp h
  exact l.eq_or_lt.resolve_right fun a => Nat.not_lt_zero _ (t _ (List.getElem?_eq_getElem a))

/-- 保留列向新零付款时，旧查询已耗尽首双裸。 -/
theorem cut_root (l : Place R E F c z s t f n es) (a : Law E) (e : Entry R E F c z s t f)
    (off : port (dst f es) = none) (endk : k = (parents E c).length) :
    (R5Z.Phys.raw E (outer 1)).drop (cursorAt E c (outer 1) k) = [] := by
  have pos : 0 < k := by
    obtain ⟨q,h⟩ := a.nonempty c (col_mem l.source) (l.pos.trans_eq l.old.symm)
    rw [endk];exact (List.getElem?_eq_some_iff.mp h).1
  by_contra ne
  have lt := not_le.mp (mt List.drop_eq_nil_iff.mpr ne)
  have r : cursorAt E c (outer 1) k < (parents E (outer 1)).length := by
    simpa only [parents,R5Z.Phys.raw,List.length_map] using lt
  have q := zero_send (query_nonempty pos endk.le) (p:=0) e.anchor.oldcol
    (by rw [read_g];exact List.getElem?_eq_getElem r)
  obtain ⟨rfl,p,v,b⟩ := bare_query pos endk.le q.2
  rw [parents,b] at endk
  obtain rfl : v = [] := by simpa using endk.symm
  have g := Option.some.inj (l.source.symm.trans b)
  cases es with
  | nil => contradiction
  | cons u es =>
    have j := (Prod.mk.inj (List.cons.inj g).1).2
    have h := l.high u (.head _)
    have k := h.same.empty.mpr (by rw [j];rfl)
    have y : u.2.2 = Tree.empty := by rw [← R5ZPaste.node_cols u.2.2,k];rfl
    obtain rfl : es = [] := by simpa [src] using (List.cons.inj g).2
    rw [dst,List.map_cons,y] at off;contradiction

/-- 两个根的余列都空，只需比较变阈值后对齐的两份正文。 -/
theorem anchor_pay (l : Place R E F c z s t f n es) (ord : Preserves R) (a : Law E)
    (e : Entry R E F c z s t f) (off : port (dst f es) = none)
    (up : IsUpward F z k 0) (tkt : Ticket E c (outer 1) k 1) : Ticket F z (outer 0) k 0 := by
  have endk := up_end up
  have oldk := endk.trans l.len.symm
  have blank := cut_root l a e off oldk
  have mov : Move [none,some 0] [some 0] (·-1) (s ++ [some n]) (t ++ [some n])
      (extend s t f) 1 0 (s.length-1) t.length := by
    have q := l.pos
    have one (p) (h : Live [none,some 0] p) : p = 1 := by
      have t : p < 2 := h.lt;cases p with
      | zero => obtain ⟨_,h⟩ := h;simp at h
      | succ => omega
    refine ⟨by decide,by decide,by simp;omega,by simp;omega,?_,?_⟩
    · intro p h;rw [one _ h,shiftVal,if_pos le_rfl,Nat.add_sub_of_le q];exact ⟨_,List.getElem?_concat_length⟩
    intro p h;rw [one _ h,shiftVal,if_pos le_rfl,Nat.add_sub_of_le q,extend,if_neg (lt_irrefl _)]
    simp [shiftVal]
  have cmp := (compare_all ord l.next (l.link.push _) (relocate e.anchor.tail mov (n+1) (by decide))).lt
  have dropE : (R5Z.Phys.raw E c).drop k = [] := List.drop_eq_nil_iff.mpr (by simp [oldk,parents,R5Z.Phys.raw])
  have dropF : (R5Z.Phys.raw F z).drop k = [] := List.drop_eq_nil_iff.mpr (by simp [endk,parents,R5Z.Phys.raw])
  rw [Ticket,suffix,suffix,blank,dropE,l.old,ker_shift_node,List.map_cons,board_lt] at tkt
  rw [Ticket,suffix,suffix,dropF,R5Z.Phys.raw,e.anchor.newcol,Option.getD_some,List.drop_nil,l.new,
    Nat.sub_zero,ker_shift_node,List.map_cons,board_lt]
  exact List.Lex.cons (cmp.mp ((List.cons_lt_cons_iff.mp tkt).resolve_left (lt_irrefl _)).2)
end R5ZRaiseNativeBT
