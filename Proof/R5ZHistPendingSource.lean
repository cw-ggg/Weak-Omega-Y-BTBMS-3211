import R5ZHistPendingLadder
set_option autoImplicit false
namespace R5Z.HistPending
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History R5Z.HistRun R5Z.HistLocal R5Z.HistStart R5Z.HistGrowth R5Z.HistPrefix R5Z.Phys.Protect
variable {w x z n k i p q d : ℕ} {A B P R T U S : Stack} {a b c l : Column} {D E F G H J K V : Forest}
  {s Q : List Key} {g j : Port} {t : Patch} {M : Menu}

theorem sourceRaw (h : Host A b) (o : Current A b t.before) (w : Write A b t) (lo : Low A.length t)
    (cur : Current A b (t.result A.length)) (min : forest (closeLevel A.length b) ≤ t.result A.length)
    (lt : t.fee < s) (k : KeyOK A.length s) (old : Law (receive A b t.fee) t.read s)
    (u : Draw A.length b s (t.result A.length) P R V)
    (fin : Closes (A ++ [b]) (project A.length V) G) (gt : forest P < G) :
    Raw (A ++ [b]) (headColumn A.length (A.length+1) b t.fee) t.read s := by
  obtain ⟨W,r⟩ := higher_part lo lt k u.layout u.earlier
  rw [List.append_assoc,List.cons_append] at r
  rcases afterCrown (by simp) (w.read.formed o.fit.1) w.close r.symm
    (first_crown k.2.2 k.2.1 b P) with z|⟨T,y,t0⟩
  · exact (gt.not_ge (lastFlat h k cur u fin min (List.prefix_append _ _) z)).elim
  have v := old [] (A.length+1) _ _ T (by simp [receive]) y
  rw [List.append_nil] at v
  have ins := insertion h.sound w.key.1 w.key.2.1 w.key.2.2
  have gap : Gap A.length 1 (A ++ [b]) (receive A b t.fee) := ⟨ins.size.le,ins.len,ins.active⟩
  have f : Formed (forest P) := shorter_formed cur.fit.1 (by
    rw [u.layout];exact fun _ m => List.mem_append.mpr (.inl m))
  have c0 := cur.closed
  rw [← HistRun.unpack (t.result A.length)] at c0
  have se : Sealed (A ++ [b]) (forest P) := by rw [u.first];exact high_closed c0 (by simp) s
  have q := highGrowth h cur k u fin gt
  have high := q.trans_le (forest_prefix (D := forest _) (H := forest _) (List.prefix_append _ W))
  have bound := shiftedPrefix h k P cur.closed
  have p := v.source gap le_rfl k.2.2 u.earlier (Bill.crown h.ear k _) f (shiftedPrefix h k _ se)
    bound (minimumCrown h k cur u.openGate.1 u.layout u.earlier min)
    (lt_of_not_ge fun l => high.not_ge (t0.safe _ bound l))
  have cut := splitGate (R := T) (scanShift k.2.2 le_rfl u.earlier 1) (crownUpLow h.ear h.sorted k P)
  rw [← y] at cut
  unfold Raw
  rw [List.length_append,List.length_singleton]
  intro B U J a
  obtain rfl := a.first.trans cut.1.symm
  obtain rfl := (List.cons.inj (a.low.symm.trans cut.2)).2
  obtain ⟨g,x,e⟩ := port_exists k
  obtain ⟨j,z,l⟩ := raisePort g (1+1+(P.map (move A.length 1)).length)
  rw [x,← Nat.add_assoc,← Nat.add_assoc] at z
  rw [e] at l
  exact ⟨p.1,j,z,l,(beta_mono j (forest_prefix (D := forest _) (H := forest _) (read_high _ _ _ _).1)).trans (p.2 _ z l)⟩
end R5Z.HistPending
