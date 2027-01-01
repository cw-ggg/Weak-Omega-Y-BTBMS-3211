import R5ZStableManyBTClock
set_option maxHeartbeats 1800000
namespace R5ZStableManyBT
open R5Z BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History R5Z.HistRun
open R5Z.HistLocal R5Z.HistStart R5Z.HistPrefix R5Z.HistEntry R5ZStableCrownBT
variable {w x z i p q d j : ℕ} {A B P R T U S X Y : Stack} {a b c l : Column} {D E F G H J K V : Forest}
  {s Q : List Key} {t u : Patch} {M : Menu} {L : List Patch} {o : ColAddr}

def PriorAt (A : Stack) (b : Column) (D : Forest) (L : List Patch) (t : Patch) :=
  ∀ U c J i, Place (receive A b t.fee).length t.read U c J →
    Exit (receive A b t.fee ++ U) c i A.length → due (priceRow (receive A b t.fee ++ U).length c) i < t.fee →
    Tracked A.length b L t.fee (due (priceRow (receive A b t.fee ++ U).length c) i) →
    PhysBT.Bound A.length D (log A.length L) (receive A b t.fee ++ U) c i J

theorem clock_window (acc : Account A b D (log A.length L) H) (w : Write A b t) (g : Action A b t.fee t.read t.new)
    (book : Booked A.length A.length t.fee t.new (log A.length L)) (old : PriorAt A b D L t)
    (own : Fourth (A ++ [b]) (headColumn A.length (A.length+1) b t.fee) t.read)
    (shield : Masks A b t.fee t.read t.new)
    (new : Place (A ++ [b]).length t.new B c F) (ne : F ≠ Tree.empty) (r : Aligned A.length B U)
    (y : Tied A.length (A ++ [b]).length B U c F)
    (v : Place (A ++ [b]).length.succ t.read U (move A.length 1 c) J)
    (e : Exit (A ++ [b] ++ B) c i A.length)
    (tr : Tracked A.length b L t.fee (due (priceRow (A ++ [b] ++ B).length c) i))
    (clear : Cleared (priceRow A.length b) (due (priceRow (A ++ [b] ++ B).length c) i)) :
    J ≤ shift A.length 1 (Window A.length D (log A.length L) (A ++ [b] ++ B) c i) := by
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
    have q := own _ _ _ _ v f (by
      change Ordinary _ _ (due (priceRow (receive A b t.fee ++ U).length _ ) i)
      rw [List.length_append (as := A),List.length_singleton,outgoing A B U b t.fee r,k,moved_due]
      exact crown_ordinary g.early g.noninc (cutQuery_noninc _ _) z.2
        (tr.2.elim Or.inr fun a => Or.inl (le_antisymm a.1 z.2)))
    rw [List.length_append (as := A),List.length_singleton] at q
    exact q
  rename_i bad
  apply early_window le_rfl acc.steps.early r b t.fee (old _ _ _ _ v u ?_ (by rw [outgoing A B U b t.fee r,k,moved_due,tracked_move le_rfl];exact tr))
  rw [outgoing A B U b t.fee r,k,moved_due,← show fees A.length 1 t.fee = t.fee from early_fixed _ le_rfl w.key.1,fees_lt]
  exact lt_of_not_ge fun a => bad ⟨rfl,a⟩

theorem settle_clock (h : Host A b) (f : Finished A b D L) (m : t ∈ L) (st : Store A b t.new)
    (old : PriorAt A b D L t)
    (own : Fourth (A ++ [b]) (headColumn A.length (A.length+1) b t.fee) t.read) :
    Settled A b D L t := by
  obtain ⟨w,o,n,_⟩ := f.trace.each _ m
  have g : Action A b t.fee t.read t.new :=
    ⟨h.sound,w.key.1,w.key.2.1,w.key.2.2,w.read.formed o.fit.1,w.close⟩
  have book : Booked A.length A.length t.fee t.new (log A.length L) :=
    fun _ => ⟨_,List.mem_map.mpr ⟨_,m,rfl⟩,t.starts _⟩
  intro B c F i v e need k tr
  have y := survey (by simp : A.length < (A ++ [b]).length) g.form (.inr g.close) _ _ _ v
  exact reduce_at f.account (List.prefix_refl _) (charge_checks h f m st) v y e need k tr
    (fun _ _ _ _ _ a b r s t e q k tr => clock_window f.account w g book old own
      (masks_of_limits _ _ (by simpa using f.limits _ m)) a b r s t e tr
      (target_clear (actual_costs h f m st) f.account.cap n.2 a e q k))

theorem clock_prior (h : Host A b) (current : Current A b u.before) (w : Write A b u)
    (existsPay : FirstPay A.length u.before u.fee) (inside : Within (anchor A.length u) (area A.length u))
    (n : Rows (A.length+1) t.new) (sel : Selection A b u.fee u.kept u.read t.new)
    (early : ∀ e ∈ log A.length L, Early A.length e.1)
    (prev : ∀ v ∈ L, v.fee < u.fee → v.fee ≤ t.fee) (done : Settled A b D L t) : PriorAt A b D L u := by
  intro U c F i v e l tr
  have f := w.key.1
  have pi := place_space v u.kept
  have len := anchor_len A b u
  change Place (aboard A b u).length _ _ _ _ at pi
  rw [len] at pi
  have gap := push_exit h.sound f u.kept e
  rw [shiftVal,if_neg (by omega)] at gap
  have small := push_due f u.kept l
  obtain ⟨H,loc,le⟩ := selected_place sel v
  let R := U.map (move (A.length+1) u.kept.length)
  let d := move (A.length+1) u.kept.length c
  have eq : A ++ [b] ++ (u.kept ++ [crown A.length b u.fee u.kept] ++ R) = aboard A b u ++ R := by
    simp [aboard,installed]
  have sound := column_sound h.sound (by simpa using n) loc
  have old := done _ _ _ i loc
  rw [eq] at old sound
  have need := mark_needed len (by unfold HistRun.anchor;omega) inside (w.area_fit current.fit).2 pi sound
    (crown_over f w.key.2.1 small)
  have el : Eligible A.length (aboard A b u ++ R) d i := by
    intro _ j m y
    have pre : A ++ [b] <+: aboard A b u ++ R := ⟨u.kept ++ [crown A.length b u.fee u.kept] ++ R,by simp [aboard,installed]⟩
    rw [PhysBT.read,read_prefix pre] at m y
    exact (gate_clear current.cap existsPay w.read.openGate.1 j m).not_ge (y.le.trans small.le)
  have tr0 : Tracked A.length b L t.fee (due (priceRow (receive A b u.fee ++ U).length c) i) := by
    refine ⟨tr.1,tr.2.imp_right ?_⟩
    rintro ⟨_,v,m,eq0⟩
    exact ⟨eq0.ge.trans (prev _ m (eq0.trans_lt l)),v,m,eq0⟩
  have tr1 : Tracked A.length b L t.fee (due (priceRow (aboard A b u ++ R).length d) i) := by
    have mv := moved_inner u.kept.length (show A.length+1 ≤ (receive A b u.fee ++ U).length by simp [receive]) c
    unfold PhysBT.row at mv
    unfold aboard R d
    rw [List.length_append,space_size,List.length_map,Nat.add_right_comm,← List.length_append,mv,moved_due,
      tracked_move (Nat.le_succ _)]
    exact tr0
  exact strip_space h.sound f le_rfl early (le.trans (old gap need el tr1))

end R5ZStableManyBT
