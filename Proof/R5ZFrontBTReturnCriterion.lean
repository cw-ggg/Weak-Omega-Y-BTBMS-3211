import R5ZFrontBTReturnAddress

/-! 反向核对原生判据。字数严格减小在双裸列本身就已发生。 -/
set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace R5ZFrontBTReturn
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.Phys R5Z.BT R5ZFan R5ZSupportBT R5ZFrontBTGate
open R5Z.Cantor R5Z.Cantor.Queries R5ZPaste
open R5ZStableBT (decodeHead)
open R5ZBTMaterial (mat)
open R5ZZoneBTRun (supportLeaves)
variable {H E : Forest} {c : ColAddr} {u p : ℕ}

theorem smaller (h : E.colAt c = some (duo u p)) : mu (mat E c) < mu E := by
  have m := (Tree.mem_colAddrs_iff _ _).mpr (by rw [h];rfl)
  have e : mu (removeBase (c.num 0) (after E c)) ≤ mu (after E c) := by
    rw [mu_eq_length_gword,word_remove,R5ZSupportBT.shrink,List.length_map,List.length_take,mu_eq_length_gword];omega
  have t : mu (localSuffix E c) ≤ mu E := by
    obtain ⟨L,R,a,_⟩ := wordDecomp_E5 m
    rw [mu,mu,a,List.length_append,List.length_append,List.length_map];omega
  apply lt_of_lt_of_le _ t
  rw [mat,material,rooted,show ∀ r : List Column, []::r = [[]] ++ r from fun _ => rfl,
    mu_app,R5ZBTAdmit.suffix_split m,show R5Z.Phys.raw E c :: follow E c =
      [R5Z.Phys.raw E c] ++ follow E c from rfl,mu_app,R5Z.Phys.raw,h,Option.getD_some,node_cols]
  exact Nat.add_lt_add_of_lt_of_le (show mu (.node [[]]) < mu (.node [duo u p]) from Nat.lt_succ_self 1) e

theorem Paid.bound (s : Provisional H) (a : Paid (decodeHead H) c u p) (d : Deferred H) :
    outlet (decodeHead H) c < tail (decodeHead H) := by
  let E := decodeHead H
  have m := (Tree.mem_colAddrs_iff _ _).mpr (by rw [a.get];rfl)
  have up : IsUpward E c 2 0 := by
    apply isUpward_iff_parents_D7.mpr
    refine ⟨m,by rw [parents,a.get];exact le_rfl,?_⟩
    intro q g;rw [parents,a.get] at g;contradiction
  have q : query E c 2 = two := by rw [query,row,R5Z.Phys.raw,a.get];rfl
  have path := of_along (p:=0) q (by rw [show cutStart E c 2 = p by rw [cutStart,parents,a.get];rfl];exact a.path)
  have pos : 0 < c.num 0 := (Nat.zero_le p).trans_lt (parent_lt (k:=1) s.legal.1 (by rw [parents,a.get];rfl))
  have b := d up (by simp [InLevel]) path (root_resolve pos) ⟨rfl,.inr q⟩
  have j : R5Z.Phys.raw E (outer 0) = [] := rfl
  have y : follow E (outer 0) = E.cols.tail := by rw [←List.drop_one];rfl
  rw [suffix,suffix,R5Z.Phys.raw,a.get,Option.getD_some,j,List.drop_nil,y,Nat.sub_zero,ker_shift_node,List.map_cons,board_le] at b
  have l : mat E c ≤ E := by
    rw [mat,material_le rfl,after,ker_shift_node,board_le]
    exact ((cons_cases b).resolve_left (lt_irrefl _)).2
  have k : mat E c < E := l.lt_of_ne (fun e => (smaller a.get).ne (congrArg mu e))
  exact (top_before _).le.trans_lt (rooted_lt.mp (show rooted _ < rooted (tail E) from k))

theorem criterion (s : Provisional H) (t : Tagged Codec.forests (supportLeaves H)) :
    Deferred H ↔ ∀ c, Entrance (decodeHead H) c → outlet (decodeHead H) c < tail (decodeHead H) := by
  constructor
  · rintro h _ ⟨_,_,a,_⟩;exact a.bound s h
  rintro e c o k p up _ path r ⟨rfl,q|q⟩
  · exact one s t up path r q
  obtain ⟨_,_,a⟩ := paid_of_two up q path
  obtain ⟨_,b,h⟩ := first_entry s a
  exact (budget up r (h.trans_lt (back s.toShape (e _ b)))).le
end R5ZFrontBTReturn
