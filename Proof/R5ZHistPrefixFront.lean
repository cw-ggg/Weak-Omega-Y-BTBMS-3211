import R5ZHistPrefixReceipt
set_option autoImplicit false
namespace R5Z.HistPrefix
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History R5Z.HistRun R5Z.HistLocal R5Z.HistStart R5Z.HistGrowth R5Z.Guard R5Z.Phys.Protect
variable {w x z n k i p q d : ℕ} {A B P R T U : Stack} {a b c l : Column} {D E F G H J K V : Forest}
  {s Q : List Key} {g j : Port} {m v : Scope}

/-- 账单上的整件即使改到更晚位置，其内部仍无旧号。 -/
theorem noBillHit (h : Sync w 1 g j m v) (hit : Hit w H J) (k : relKey v.z H ∈ j.s) : False := by
  rw [h.same] at k
  obtain ⟨D,r⟩ := h.early _ k
  have u := h.baseZ
  have t : H = shift w 1 (mount m.z (relKey w D)) := by
    apply relKey_injective v.z
    rw [shiftKey h,key_remount u,kappa_fix _ _ _ _ le_rfl,r]
  rw [t] at hit
  exact disjoint hit

theorem frontPart (h : Sync w 1 g j m v)
    (last : q = w ∧ p = w ∧ J = Tree.empty ∨ q = shiftVal w 1 p ∧ Hit w H J)
    (pref : bill j.x j.s <+: priceRow v.z (move w 1 l ++ (q,H)::c)) :
    bill j.x j.s <+: priceRow v.z (move w 1 l) := by
  have len : (move w 1 l).length = l.length := by simp [move,mapCol_eq_map]
  have y : j.s.length ≤ l.length := by
    by_contra! short
    obtain ⟨T,t⟩ := pref
    have f := congrArg (fun u => u[l.length]?) t
    rw [List.getElem?_append_left (by simp [bill,short] : l.length < (bill j.x j.s).length),
      bill,List.getElem?_map,List.getElem?_eq_getElem short,priceRow,List.getElem?_map,
      List.getElem?_append_right (by omega),len,Nat.sub_self,List.getElem?_cons_zero] at f
    have u : (j.x,j.s[l.length]) = (q,relKey v.z H) := Option.some.inj f
    rcases last with ⟨rfl,_,_⟩|⟨_,hit⟩
    · have := (Prod.mk.inj u).1;have := h.pos;have := h.base;omega
    apply noBillHit h hit
    rw [← (Prod.mk.inj u).2];exact List.getElem_mem short
  apply List.prefix_iff_eq_take.mpr
  have u := List.prefix_iff_eq_take.mp pref
  rw [priceRow,List.map_append,List.take_append_of_le_length (by simpa [bill,len] using y)] at u
  exact u

theorem hitAhead (h : Sync w 1 g j m v)
    (last : q = w ∧ p = w ∧ J = Tree.empty ∨ q = shiftVal w 1 p ∧ Hit w H J)
    (fin : Finish A J K) (c : Column)
    (new : ahead g m (tokens (l ++ [(p,K)]))) : ahead j v (tokens (move w 1 l ++ (q,H)::c)) := by
  have eq (a b : Column) : single a ≤ single b ↔ tokens a ≤ tokens b := (board_le [a] [b]).trans singleton_le
  have high : tokens (receipt j v j.s) < tokens (move w 1 l ++ (q,H)::c) := by
    rw [receiptShift h]
    exact lt_of_not_ge fun le => new.1.not_ge ((eq _ _).mp (hitReceipt h last fin ((eq _ _).mpr le)))
  have un (a : Column) : Protect.unpack (tokens a) = a := by simp [Protect.unpack,tokens,Function.comp_def]
  have f := Protect.high_iff (Y := tokens (move w 1 l ++ (q,H)::c)) h.right (by
    rw [un,← receipt_row h.right (List.prefix_refl _),price_lt];exact high)
  rw [un] at f
  apply f.mpr
  intro pref
  have b := frontPart h last pref
  obtain ⟨T,t⟩ := b
  apply ((aheadShift h _).mpr new).2
  have z : tokens (receipt j v j.s) <+: tokens (move w 1 l) := by
    refine ⟨tokens (rebuild v.z T),?_⟩
    rw [← tokens_append,receipt,← show rebuild v.z (bill j.x j.s ++ T) =
      rebuild v.z (bill j.x j.s) ++ rebuild v.z T from List.map_append,t,rebuild_relative]
  rw [move_end_many,tokens_append]
  exact z.trans (List.prefix_append _ _)
end R5Z.HistPrefix
