import R5ZHistLocalLift
/-! 只在仍须结算的真实目标上使用原冠界。等于旧根首欠而未豁免的目标由实付上限和 Needed 排除。 -/
set_option autoImplicit false
namespace R5Z.HistLocal
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History R5Z.HistRun
variable {w d x y z i j p q : ℕ} {A B P R T U X Y : Stack} {a b c l r : Column}
  {D E F G H J K V : Forest} {s Q : List Key} {t u : Patch} {L : List Patch} {o : ColAddr}

theorem target_clear (cost : Costs A.length G H) (cap : ActualCap A.length b H)
    (n : Rows (A.length+1) G) (v : Place (A ++ [b]).length G B c F)
    (e : Exit (A ++ [b] ++ B) c i A.length) (t : Needed (A ++ [b] ++ B) c i A.length)
    (k : Eligible A.length (A ++ [b] ++ B) c i) :
    Cleared (priceRow A.length b) (due (priceRow (A ++ [b] ++ B).length c) i) := by
  have cov : Covers A.length H (A ++ [b] ++ B) c := by
    intro p lo hi j g
    obtain ⟨P,a,K,q,r,u⟩ := slot_place v (by simp;omega) hi
    rw [PhysBT.read,u,Option.getD_some,r,List.length_append,List.length_singleton] at g ⊢
    rw [List.length_append,List.length_singleton] at q
    obtain ⟨_,f,l⟩ := cost _ _ _ q _ g
    exact first_actual f l
  have ord : Noninc (tokens (priceRow (A ++ [b] ++ B).length c)) := by
    simp only [List.length_append,List.length_singleton] at v ⊢
    exact (n _ _ _ v).2
  have y := (clear_or_pending (H := H) ord e t cov (by rw [read_prefix (List.prefix_append _ _)];exact cap)).resolve_right
    ((eligible_iff ord e).mp k)
  rw [PhysBT.read,read_prefix (List.prefix_append _ _)] at y;exact y

theorem reply_clear (er : Early x s) (n : Noninc s) (l : s ≤ Q)
    (ok : Cleared (priceRow x b) Q) :
    Cleared (priceRow (x+1) (headColumn x (x+1) b s)) (fees x 1 Q) := by
  let R := priceRow x b
  rw [head_relative (by omega) _ er]
  have a : amount (bill x s) = s := by rw [amount,keys_bill,nu_of_noninc n]
  have h := rest_rebase R (bill x s) n a.le
  rw [a] at h
  have clear : Cleared (reply x R s) s := by
    intro j m
    have t := mark_after_bill er _ m
    have len := (mark_spec m).1
    have lt := cutQuery_strictMono (Nat.lt_succ_of_le t) (by rwa [keys_length] :
      j < (keys (reply x R s)).length)
    rw [reply,cutQuery,keys_append,keys_bill,List.take_left,nu_of_noninc n] at lt
    rw [due,reply,keys_append,keys_bill];exact lt
  intro j m
  obtain ⟨i,g,d,_⟩ := resumed_match n (show rest (reply x R s) s = rest R s from h) clear
    (fun _ k => l.trans_lt (ok _ k)) m
  rw [← d,← show fees x 1 (due R i) = due R i from early_fixed _ le_rfl (due_early _),fees_lt];exact ok _ g

theorem margin_window {M : Log} (acc : Account A b D M H) (w : Write A b t) (g : Action A b t.fee t.read t.new)
    (book : Booked A.length A.length t.fee t.new M) (old : Before A b D M t)
    (own : Margin (A ++ [b]) (headColumn A.length (A.length+1) b t.fee) t.read)
    (shield : Masks A b t.fee t.read t.new)
    (new : Place (A ++ [b]).length t.new B c F) (ne : F ≠ Tree.empty) (r : Aligned A.length B U)
    (y : Tied A.length (A ++ [b]).length B U c F)
    (v : Place (A ++ [b]).length.succ t.read U (move A.length 1 c) J)
    (e : Exit (A ++ [b] ++ B) c i A.length)
    (clear : Cleared (priceRow A.length b) (due (priceRow (A ++ [b] ++ B).length c) i)) :
    J ≤ shift A.length 1 (Window A.length D M (A ++ [b] ++ B) c i) := by
  rw [show (A ++ [b]).length.succ = (receive A b t.fee).length by simp [receive]] at v
  have u := pull_exit (root_stack _ g.base g.early g.noninc g.high) le_rfl e r (shield _ _ _ _ _ _ new ne r y v)
  have k := moved_inner 1 (by simp : A.length ≤ (A ++ [b] ++ B).length) c
  unfold PhysBT.row at k
  rw [dest] at u
  split at u
  · rename_i z
    apply own_window r b t.fee g.close (stored acc.steps book z.1 z.2) v
    refine ⟨[],?_⟩
    rw [List.append_nil,unpack]
    have f : ReturnAt (A ++ [b]).length (headColumn A.length (A.length+1) b t.fee) (receive A b t.fee ++ U)
        (move A.length 1 c) i := by
      rw [List.length_append,List.length_singleton]
      refine ⟨u,?_⟩
      rw [outgoing A B U b t.fee r,k,moved_due]
      exact ⟨by rw [← fees_two A.length 1,fees_lt];exact g.high.trans_le z.2,reply_clear g.early g.noninc z.2 clear⟩
    have q := own _ _ _ _ v f
    rw [List.length_append (as := A),List.length_singleton] at q
    exact q
  rename_i bad
  apply early_window le_rfl acc.steps.early r b t.fee (old _ _ _ _ v u ?_)
  rw [outgoing A B U b t.fee r,k,moved_due,← show fees A.length 1 t.fee = t.fee from early_fixed _ le_rfl w.key.1,fees_lt]
  exact lt_of_not_ge fun a => bad ⟨rfl,a⟩

end R5Z.HistLocal
