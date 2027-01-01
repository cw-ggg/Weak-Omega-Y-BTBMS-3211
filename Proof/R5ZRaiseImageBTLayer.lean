import R5ZRaiseImageBTNext
set_option maxHeartbeats 2300000
namespace R5ZRaiseImageBT
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5ZFan R5ZSupportBT R5ZBTZone R5ZZoneBTRun
open R5ZBTMaterial hiding pair no_port
open R5ZRaisedBT hiding outer
open R5ZRaiseNativeBT (Place Height Bank key_cmp forest_cmp cursor_at suffix_cmp)
open R5ZRenameBTFull (Before cursorAt Trail Ticket Rule Law Head Lead Above Cover past past_num col_mem in_height in_return high_ticket base_step)
variable {R : Layer → Forest → Prop} {s t u v : Forward} {f g : ℕ → ℕ} {n m i j r a p q k : ℕ}
  {cs ds as bs : List Column} {es us : Slots} {E F X Y : Forest} {c o z w : ColAddr}
open R5ZBTAdmit (spot ren off Present spot_col spot_resolve spot_mem spot_eq first_col first_spot)
open R5ZTreeBT (rem width)
open R5ZRenameBTFull (next_cols past_cols past_slot drop_col)
open R5WReselectReview (Cut)
variable {A d D : Forest} {x : Cut} {b u0 : ColAddr} {C : Column}
variable {ls : List Forest} {l : Layer} {e : Forest}

theorem layer_cover (root : E.colAt (outer 0) = some []) (head : follow E (outer 1) = (rem 1 D).cols)
    (u : DoubleBlock D) (v : R5ZGraftBT.Prepared l) (lt : ∀ d ∈ l.kids, d < D) (lv : Live s p) (pos : 0 < p)
    (k : p < c.num 0) (act : Active E c s) (start : Head E c p → Start E c p)
    (t : (localSuffix E c).cols = putLayer (c.num 0) p l ++ cs) (ex : Exit p cs) :
    Cover E c (putLayer (c.num 0) p l) := by
  obtain ⟨ls,Y⟩ := l
  induction ls generalizing c with
  | nil =>
    rw [put_nil] at t ⊢
    rcases R5ZGraftBT.base v.2.1 with h|⟨as,h⟩
    · change Y = _ at h;subst Y;exact R5ZRenameBTFull.nil_cover _ _
    obtain ⟨x,e⟩ := v.2.1
    apply weak_cover act lv k _ ex t (show IsStd Y from by change Y = _ at e;rw [e];exact x.val.property)
    rw [h,paintAll,List.map_cons,paint_nil,List.cons_append] at t
    exact start (by rw [Head,parents,drop_col t];rfl)
  | cons d ls ih =>
    have a := v.2.2 _ (.head _)
    have b : R5ZGraftBT.Prepared ⟨ls,Y⟩ := ⟨(List.pairwise_cons.mp v.1).2,v.2.1,fun _ m => v.2.2 _ (.tail _ m)⟩
    rw [put_cons,List.append_assoc] at t
    have h := branch_cover root head u a (lt _ (.head _)) lv pos k act
      (start (by rw [Head,parents,drop_col t];rfl)) t (siblings_exit (l:=⟨ls,Y⟩) ex (R5ZGraftBT.base b.2.1) _)
    rw [put_cons];apply R5ZRenameBTFull.append_cover h
    have len : (branch (c.num 0) p d).length = d.cols.length := branch_len a.1 _ _
    change Cover E (past c (branch (c.num 0) p d).length) _
    rw [len,← past_num]
    exact ih (by rw [past_num];omega) (act.after _) (next_start k v ex t h) b (fun _ m => lt _ (.tail _ m))
      (by rw [past_cols,t,← len,List.drop_left,len,past_num])

theorem layer_heads (u : R5ZGraftBT.Prepared l) (h : p < r) :
    ∀ C ∈ putLayer r p l, ∃ q, C.head?.map Prod.fst = some q ∧ (q = p ∨ r ≤ q) := by
  obtain ⟨ls,Y⟩ := l
  induction ls generalizing r with
  | nil =>
    rw [put_nil];intro C m;obtain ⟨b,_,rfl⟩ := List.mem_map.mp m
    cases b with
    | nil => exact ⟨p,rfl,.inl rfl⟩
    | cons x xs => exact ⟨x.1+r,rfl,.inr (Nat.le_add_left r _)⟩
  | cons d ls ih =>
    rw [put_cons];intro C m
    rcases List.mem_append.mp m with m|m
    · rcases List.mem_cons.mp m with rfl|m
      · exact ⟨p,rfl,.inl rfl⟩
      obtain ⟨q,y,z⟩ := high_rem (u.2.2 _ (.head _)).1 (by omega : 0 < r) m;exact ⟨q,y,.inr z⟩
    obtain ⟨q,y,z⟩ := ih (r:=r+d.cols.length) (by omega) ⟨(List.pairwise_cons.mp u.1).2,u.2.1,fun _ m => u.2.2 _ (.tail _ m)⟩
      C m
    exact ⟨q,y,by omega⟩
end R5ZRaiseImageBT
