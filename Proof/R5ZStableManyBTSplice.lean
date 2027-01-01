import R5ZStableManyBTRows
set_option maxHeartbeats 1800000
namespace R5ZStableManyBT
open R5Z BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History R5Z.HistRun
open R5Z.HistLocal R5Z.HistStart R5Z.HistPrefix R5Z.HistEntry R5ZStableCrownBT
variable {w x z i p q d j : ℕ} {A B P R T U S X Y : Stack} {a b c l : Column} {D E F G H J K V : Forest}
  {s Q : List Key} {t u : Patch} {M : Menu} {L : List Patch} {o : ColAddr}

theorem RowsOK.inside (h : RowsOK A (forest (b::R))) :
    RowsOK (A ++ [b]) (PhysBT.body A.length R) :=
  h.tail.part (List.takeWhile_prefix _) (seal_section h.tail.sealed (by simp))

theorem RowsOK.enter (h : RowsOK A (forest (b::R))) (pub : Public (A ++ [b]) A.length) :
    let D := PhysBT.body A.length R
    Start A b D ∧ Entrance A b D ∧ Store A b D ∧ FourthRows A (b::D.cols) := by
  let D := PhysBT.body A.length R
  have se := seal_enter h.sealed
  have loc : Local A (b::D.cols) := by cases se with | node v _ => exact v
  have k := (fit_cons.mp h.legal.1).1
  have u : Upper A b D.cols := by
    obtain ⟨T,y⟩ := show D.cols <+: R from List.takeWhile_prefix _
    exact (ceilings_cons.mp (ceilings_take (P:=b::D.cols) (R:=T) (by rw [List.cons_append,y];exact h.upper))).1
  have v := h.inside
  have f : Fit (A.length+1) D := by simpa using v.legal.1
  exact ⟨⟨⟨v.sound,k.ord,pub,(seal_cons.mp se).1⟩,⟨f,v.sealed,(upper_checks u pub k.ear f.2).1⟩,
      loc,by simpa using v.paid⟩,⟨v.upper,by simpa using v.shape⟩,
    ⟨front_prefix ((ledger_cons.mp h.ledger).1 pub) (List.takeWhile_prefix _),v.ledger⟩,
    fourths_prefix h.old (List.cons_prefix_cons.mpr ⟨rfl,List.takeWhile_prefix _⟩)⟩

theorem RowsOK.after (h : RowsOK A (forest (P ++ (shift A.length P.length F).cols))) (pos : 0 < A.length) :
    RowsOK A F := by
  have v := h.drop
  rw [unpack] at v
  exact v.unshift (gap_insert h.sound pos P) h.sound

theorem ear_shift (fit : Fit z F) (f : (shift z d F).cols.head? = some c) : Earlier z c := by
  rw [PhysBT.shift_cols,List.head?_map] at f
  obtain ⟨a,y,rfl⟩ := Option.map_eq_some_iff.mp f
  obtain ⟨T,rfl⟩ := first_of y
  intro v m
  rw [move,mapCol_eq_map] at m
  obtain ⟨g,u,rfl⟩ := List.mem_map.mp m
  have l := (fit_cons.mp fit).1.ear _ u
  change shiftVal z d g.1 < _
  rw [shiftVal,if_neg l.not_ge];exact l

theorem RowsOK.splice (u : RowsOK A D) (v : RowsOK A F) (pos : 0 < A.length)
    (legal : Legal A.length (forest (D.cols ++ (shift A.length D.cols.length F).cols))) :
    RowsOK A (forest (D.cols ++ (shift A.length D.cols.length F).cols)) := by
  have g := gap_insert u.sound pos D.cols
  refine ⟨u.sound,legal,seal_join (by rw [unpack];exact u.sealed) (by rw [unpack];exact g.seal.mpr v.sealed),
    join_ceilings u.upper (by rw [PhysBT.shift_cols,ceilings_move g];exact v.upper)
      (fun _ m => ear_shift v.legal.1 m),?_,?_,join_ledger u.sound pos u.ledger v.ledger,
    join_fourths u.sound pos u.old v.old v.legal.1⟩
  · rw [nested_append,unpack,unpack,nested_move le_rfl];exact ⟨u.shape,v.shape⟩
  rw [paid_append,unpack,unpack];exact ⟨u.paid,(paid_shift (M:=[]) le_rfl).mpr v.paid⟩

theorem RowsOK.change (h : Host A b) (o : Current A b t.before) (w : Write A b t)
    (rows : RowsOK (A ++ [b]) t.before) : RowsOK (A ++ [b]) (t.result A.length) := by
  have en : Entrance A b t.before := ⟨rows.upper,by simpa using rows.shape⟩
  obtain ⟨ch,e,_,_⟩ := en.advance h o w
  obtain ⟨_,u,n⟩ := w.step h o ch
  have rank : Ranked (A.length+1) t.before.cols := by simpa using rows.legal.2.2
  obtain ⟨p,v⟩ := w.paid (by simpa using rows.paid) o.fit.1 ch.weak
  have right := rows
  rw [← unpack t.before,w.tail,← show (A ++ [b]).length=A.length+1 by simp] at right
  have out := right.after (by simp)
  have st : Ledger (A ++ [b]) t.new.cols := by
    have y := (ledger_cons.mp (read_ledger h w.read.selection w.key.1 rows.ledger)).2
    have g := insertion h.sound w.key.1 w.key.2.1 w.key.2.2
    exact project_ledger ⟨g.size.le,g.len,g.active⟩ (by simp) (w.read.formed o.fit.1) y w.close
      (w.read.seal_projection h.sound w.key.1 w.key.2.1 w.key.2.2 o.closed o.fit.1 ch.weak w.close)
      (by simpa using n)
  have full : FourthRows (A ++ [b]) t.new.cols := by
    have y := (fourths_cons.mp (read_fourths h w.read.selection w.key.1 rows.old)).2
    have g := insertion h.sound w.key.1 w.key.2.1 w.key.2.2
    exact project_fourths ⟨g.size.le,g.len,g.active⟩ h.sound (w.read.formed o.fit.1) y w.close
      (w.read.seal_projection h.sound w.key.1 w.key.2.1 w.key.2.2 o.closed o.fit.1 ch.weak w.close)
      (by simpa using n) (by simpa using p) st
  have ord : Orderly (A.length+1) t.before := by simpa using rows.legal.2.1
  have ok : Legal (A.length+1) (t.result A.length) :=
    ⟨u.fit,resultOrder h o ord w n,result_ranked h w o n ch rank⟩
  have r := join_ledger h.sound (by simp) st out.ledger
  have q := join_fourths h.sound (by simp) full out.old out.legal.1
  simp only [List.length_append,List.length_singleton] at r q
  exact ⟨h.sound,by simpa using ok,u.closed,e.upper,by simpa using e.shape,by simpa using v,r,q⟩
end R5ZStableManyBT
