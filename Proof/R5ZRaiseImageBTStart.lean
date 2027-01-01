import R5ZRaiseImageBTActive
set_option maxHeartbeats 2300000
namespace R5ZRaiseImageBT
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5ZFan R5ZSupportBT R5ZBTZone R5ZZoneBTRun
open R5ZBTMaterial hiding pair no_port
open R5ZRaisedBT hiding outer
open R5ZRaiseNativeBT (Place Height Bank key_cmp forest_cmp cursor_at suffix_cmp)
open R5ZRenameBTFull (Before cursorAt Trail Ticket Rule Law Head Lead Above Cover past past_num col_mem in_height in_return high_ticket base_step)
variable {R : Layer → Forest → Prop} {s t u v : Forward} {f g : ℕ → ℕ} {n m i j r a p q k : ℕ}
  {cs ds as bs : List Column} {es us : Slots} {E F X Y : Forest} {c o z w : ColAddr}
open R5ZRenameBTFull (drop_col next_cols past_cols past_slot)

/-- 下一整片或下一个孩子的首父可达且所有零槽切口已严格通过。 -/
structure Start (E : Forest) (c : ColAddr) (p : ℕ) : Prop where
  reach : Base E c (c.num 0-1) p
  cuts : CondV E → ∀ i w, Base E c (c.num 0-1) i → c.resolve 0 i = some w → p < i → Ticket E c w 0 i

theorem Route.start_piece (e : Route R E F c z s t f) (a : Law F) (act : Active E c s)
    (l : Live s p) (pos : 0 < p) (tgt : Head F z (f p)) {C : Column}
    (x : E.colAt c = some C) (tr : trigger true C = some p) : Start E c p := by
  have j := e.first a.legal l tgt
  have h : Head E c p := by rw [Head,parents,x];rcases trigger_iff.mp tr with rfl|⟨_,rfl⟩ <;> rfl
  refine ⟨j,?_⟩
  intro ve i w path r lt
  rcases e.back ve h path r with u|⟨m,_⟩
  · exact high_ticket h u _
  obtain ⟨o,D,b,v,_,g,_⟩ := act.above i m (by omega)
  obtain rfl := Option.some.inj (r.symm.trans b)
  obtain ⟨q,y,k⟩ := R5ZRenameBTFull.middle ve j path lt b
  rcases k.eq_or_lt with rfl|hi
  · rw [Head,parents,v] at y
    cases D with
    | nil => contradiction
    | cons d ds =>
      obtain ⟨q,Y⟩ := d;obtain rfl := Option.some.inj y
      rw [Ticket,suffix,suffix,ker_shift_node,List.map_cons,board_lt,R5Z.Phys.raw,R5Z.Phys.raw,x,v]
      simp only [cursorAt,R5Z.BT.pos,query,cutQuery_zero,cursor_nil_right,Option.getD_some,List.drop_zero]
      apply List.Lex.rel
      have t := R5ZRaiseNativeBT.no_trigger _ g (by omega : 0 < i) (c.num 0-i)
      rw [treeMapCol_eq_map,List.map_cons] at t ⊢
      simp only [shiftVal,if_neg lt.not_ge] at t ⊢;exact entry_lt tr t
  exact high_ticket h ⟨_,y,hi⟩ _

theorem head_lead (l : p < c.num 0) (h : 0 < as.length)
    (x : (localSuffix E c).cols = as ++ cs)
    (heads : ∀ C ∈ as, ∃ q, C.head?.map Prod.fst = some q ∧ (q = p ∨ c.num 0 ≤ q))
    (ok : Cover E c as) : Lead E (past c as.length) p := by
  apply (R5ZRenameBTFull.band_lead (r:=c.num 0) (by rw [past_num];omega) _ l).1
  intro i m v
  rw [past_num] at v
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le m
  have n : k < as.length := by omega
  have eq : E.colAt (past c k) = some as[k] :=
    past_slot (by rw [x,List.getElem?_append_left n,List.getElem?_eq_getElem n])
  obtain ⟨q,e,hq⟩ := heads _ (List.getElem_mem n)
  have u : Head E (past c k) q := by
    rw [Head,parents,eq,Option.getD_some,List.getElem?_map,← List.head?_eq_getElem?];exact e
  refine ⟨past c k,q,?_,u,?_,hq⟩
  · rw [← past_num];exact same_resolve _ (Nat.add_lt_add_left n c.col)
  have r := ok (outer k) (col_mem (show (Tree.node as : Forest).colAt (outer k) = _ from List.getElem?_eq_getElem n))
  rw [Head,parents,eq,Option.getD_some,List.getElem?_map] at u
  obtain ⟨⟨i,G⟩,t,rfl⟩ := Option.map_eq_some_iff.mp u
  rw [← past_num];exact r.vis 0 i G (by rw [Tree.entryAt,eq];exact t)

theorem Route.skip (e : Route R E F c z s t f) (l : Live s p) (b : InL Y)
    (x : (localSuffix E c).cols = as ++ cs)
    (heads : ∀ C ∈ as, ∃ q, C.head?.map Prod.fst = some q ∧ (q = p ∨ c.num 0 ≤ q))
    (y : (localSuffix F z).cols = paintAll (z.num 0) (f p) Y.cols ++ ds)
    (hx : 0 < as.length) (hy : 0 < Y.cols.length) (ex : Exit p cs) (ey : Exit (f p) ds)
    (ok : Cover E c as) :
    Route R E F (past c as.length) (past z Y.cols.length) (skip s as.length) (skip t Y.cols.length) f ∧
    (localSuffix E (past c as.length)).cols = cs ∧ (localSuffix F (past z Y.cols.length)).cols = ds := by
  have v : (localSuffix E (past c as.length)).cols = cs := by rw [past_cols,x,List.drop_left]
  have w : (localSuffix F (past z Y.cols.length)).cols = ds := by
    rw [past_cols,y];simp [paintAll]
  have j := head_lead (l.lt.trans_eq e.old.symm) hx x heads ok
  refine ⟨⟨e.bank.skip _ _,e.link.skip _ _,by simp [past_num,e.old,R5ZZoneBTRun.skip],
    by simp [past_num,e.new,R5ZZoneBTRun.skip],e.zero.append _,e.fix,e.one.append _,e.same,p,l.append _,j,
    (R5ZRenameBTFull.zone_lead b ((e.link.live l).lt.trans_eq e.new.symm) y hy le_rfl).1.path,?_,?_⟩,v,w⟩
  · intro q h;exact (ey _ (w ▸ R5ZRenameBTFull.head_front h)).le
  intro i o q h path r
  exact (j.split _ _ path r).imp_right fun ⟨a,g,t⟩ => ⟨a,g,(ex _ (v ▸ R5ZRenameBTFull.head_front h)).trans_le t⟩
end R5ZRaiseImageBT
