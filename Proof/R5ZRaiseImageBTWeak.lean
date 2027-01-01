import R5ZRaiseImageBTStart
set_option maxHeartbeats 2300000
namespace R5ZRaiseImageBT
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5ZFan R5ZSupportBT R5ZBTZone R5ZZoneBTRun
open R5ZBTMaterial hiding pair no_port
open R5ZRaisedBT hiding outer
open R5ZRaiseNativeBT (Place Height Bank key_cmp forest_cmp cursor_at suffix_cmp)
open R5ZRenameBTFull (Before cursorAt Trail Ticket Rule Law Head Lead Above Cover past past_num col_mem in_height in_return high_ticket base_step)
variable {R : Layer → Forest → Prop} {s t u v : Forward} {f g : ℕ → ℕ} {n m i j r a p q k : ℕ}
  {cs ds as bs : List Column} {es us : Slots} {E F X Y : Forest} {c o z w : ColAddr}
open R5ZRenameBTFull (owner_large inner_strict zone_lead internal paint_mem)

theorem at_bare (act : Active E c s) (l : Live s p) (e : E.colAt c = some (bare p))
    (lt : p < c.num 0) (start : Start E c p) : Rule E c := by
  have slot {i q X} (r : E.entryAt ⟨c,i⟩ = some (q,X)) : q = p ∧ X = Tree.empty := by
    rw [Tree.entryAt,e,Option.bind_some] at r
    exact Prod.mk.inj (List.mem_singleton.mp (List.mem_of_getElem? r))
  constructor
  · intro i q H r;rw [(slot r).1];exact lt
  · intro i q H r;rw [(slot r).2];simp [Tree.empty,Tree.cols]
  · intro i x y _ d;simp [R5Z.Phys.raw,e,bare] at d
  · intro i q r
    rw [parents,e] at r
    cases i with
    | zero => obtain rfl := Option.some.inj r;exact start.reach
    | succ i => simp [bare] at r
  · intro i q H w j d G r _ k u;rw [(slot r).2];exact owner_large (col_mem e) k u
  intro v w k i pos up t r
  obtain ⟨_,n,u⟩ := isUpward_iff_parents_D7.mp up
  rw [parents,e] at n;change k ≤ 1 at n
  rcases (show k = 0 ∨ k = 1 by omega) with rfl|rfl
  · exact start.cuts v _ _ t r (u p (by rw [parents,e];rfl))
  have y : query E c 1 = unitQ := by rw [query,R5Z.Phys.row,R5Z.Phys.raw,e];rfl
  have m := to_along t y
  rw [show cutStart E c 1 = p by rw [cutStart,parents,e];rfl] at m
  exact R5ZRenameBTFull.bare_one e (act.atPositive (act.walk l pos m v) pos r) _

theorem weak_cover (act : Active E c s) (l : Live s p) (lt : p < c.num 0) (start : Start E c p)
    (ex : Exit p cs) (y : (localSuffix E c).cols = paintAll (c.num 0) p Y.cols ++ cs)
    (std : IsStd Y) : Cover E c (paintAll (c.num 0) p Y.cols) := by
  have h : R5ZBTMaterial.Frame E c p Y := ⟨lt,by rw [y];exact (split_paint lt _ ex).1⟩
  intro w m
  have v := paint_mem _ _ m
  by_cases n : R5Z.Phys.raw Y w = []
  · obtain ⟨C,b⟩ := Option.isSome_iff_exists.mp ((Tree.mem_colAddrs_iff _ _).mp v)
    rw [R5Z.Phys.raw,b,Option.getD_some] at n;subst C
    have d : w.path = [] := by_contra fun t => inside_ne (std_inL std).2.1 b t rfl
    obtain ⟨π,j⟩ := w;change π = [] at d;subst π
    have r : E.colAt (past c j) = some (bare p) := h.outer (i:=j) b
    refine at_bare (act.after _) l r (by change p < (past c j).num 0;rw [past_num];omega) ?_
    cases j with
    | zero => exact start
    | succ j =>
      obtain ⟨t,k⟩ := zone_lead (std_inL std) lt y (Nat.succ_pos j) (List.getElem?_eq_some_iff.mp
        (show Y.cols[j+1]? = some [] from b)).1.le
      refine ⟨t.path,?_⟩
      intro ve i w path res hi
      have lo : c.num 0 ≤ i := not_lt.mp (fun u => hi.not_ge (path_le ve (k _ _ path res u)))
      have up : IsUpward E (past c (j+1)) 0 i := isUpward_iff_parents_D7.mpr
        ⟨col_mem r,Nat.zero_le _,fun _ f => by rw [parents,r] at f;obtain rfl := Option.some.inj f;exact hi⟩
      exact inner_strict h std ve v lo (Nat.zero_le _) up path res
  exact internal h std v n
end R5ZRaiseImageBT
