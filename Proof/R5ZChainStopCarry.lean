import R5ZChainStopOld

/-! 第 n 道接缝的地址根均在原标记以前。跨多份搬运不增加新地址。 -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace R5ZChainStop
open OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table R5Series
open R5ZChain.HZY.Segment R5ZChainContinue R5ZChainBill
open R5ZChainNested (Sources high_back row_up)
open R5ZChainArms (unmoved)
open OneY.Normalization (push)
variable {T : Table} {r p n s i j : ℕ} {g : Addr} {q : T.Peak p (bare r 0) r}

theorem short {U : Table} (b : U g i j) (m : g.q < r) : g < bare r 0 :=
  Addr.lt_tip (valid b) (by rw [Addr.size_eq (Table.pos b)];exact m) (Addr.lt_sky (Table.pos b)) 0

theorem capped (o : Sources T) (f : Grove r (T.take p)) (l : 4 ≤ r)
    (b : term q (n+1) g i (border p r n)) : g < bare r 0 := by
  rcases lt_or_ge i r with e|e
  · exact short b ((Table.le b).trans_lt e)
  have m := (R5Series.tiles q (n+1)).block n (Nat.le_succ _)
  have z := (take_bit.mp b).2
  rw [border,← push_right q.left.le] at z
  obtain ⟨k,b',y⟩ := Span.push_range q.left (Table.lt z)
  have c : r ≤ k := le_of_not_gt fun t => (e.trans y.cap).not_gt ((push_left t).trans_lt t)
  obtain ⟨_,_,v,u⟩ := m.back (Nat.lt_succ_self p) b' y z
  obtain ⟨d,h⟩ := (q.right_iff c).mp v
  rw [map_left (valid d) (by rw [Addr.size_eq (Table.pos d)];exact old_address o q f l d h)] at u
  exact u.trans_lt h

theorem unchanged (o : Sources T) (w : T.n = p+1) (f : Grove r (T.take p)) (l : 4 ≤ r)
    (b : term q (n+1) g i (border p r n)) : g.q < r := by
  have u := capped o f l b
  have k := (l.trans q.left.le).trans (border_ge p r n)
  rcases (carry_sources o w q l (n+1)).layer.kinds k b with rfl|⟨s,_,rfl⟩|⟨s,_,rfl⟩|⟨s,t,y,m,rfl⟩
  · exact (show 0 < r by omega)
  · exact lt_of_not_ge fun v => (v.eq_or_lt.elim (fun e => (by rw [e] at u;exact lt_irrefl _ u))
      (fun k => u.asymm (Addr.tip_left .sky k 0 0)))
  · exact lt_of_not_ge fun v => v.eq_or_lt.elim (fun e => by rw [e] at u;exact u.not_ge (bare_mono _ (by decide : 0 < 1)).le)
      (fun k => u.asymm (Addr.tip_left .sky k 0 1))
  have z : s < r := by
    by_contra! h
    have e : bare r 0 < bare s 1 := h.eq_or_lt.elim (fun e => by rw [e];exact bare_mono _ (by decide : 0 < 1))
      (fun k => Addr.tip_left .sky k 0 1)
    exact u.asymm (Addr.lt_tip (by exact ⟨trivial,Nat.zero_le _,trivial⟩) (h.trans_lt m) e 0)
  change t < r
  by_contra! h
  obtain ⟨k,j,m',e,rfl⟩ := R5ZChainNested.col_form q (take_bit.mp (row_up b)).1
  obtain ⟨s',_,u,_,d⟩ := high_back o l (R5Series.tiles q _) m' y e (take_bit.mp (row_up b)).2
  have e' : r ≤ j := le_of_not_gt fun t => h.not_gt ((push_left t).trans_lt t)
  have g' : s' < r := (pushMono r (k*(p-r))).id_le s' |>.trans_lt (u.symm.trans_lt z)
  exact old_high o q f (unmoved l (u ▸ y)) g' e' e (Table.root d)

theorem back (o : Sources T) (w : T.n = p+1) (f : Grove r (T.take p)) (l : 4 ≤ r)
    (b : term q (n+1) g i (border p r n)) : T g g.q r := by
  have m := (R5Series.tiles q (n+1)).block n (Nat.le_succ _)
  have k := unchanged o w f l b
  exact (q.left_iff k).mp ((m.late (Nat.lt_succ_self p) q.left.le k).mp (take_bit.mp (Table.root b)).2)

theorem forward (q : T.Peak p (bare r 0) r) (n : ℕ) (b : T g i r) :
    term q (n+1) g (rootAt r p n) (border p r n) := by
  have m := (R5Series.tiles q (n+1)).block n (Nat.le_succ _)
  have s := (Table.le b).trans_lt (Table.lt b)
  have k := q.edge_iff.mpr ⟨Loc.of_bit (Table.root b),short b s⟩
  have v := m.carry (Nat.lt_succ_self p) k
  rw [push_at,push_right q.left.le,map_left (valid b) (by rw [Addr.size_eq (Table.pos b)];exact s)] at v
  exact take_bit.mpr ⟨border_strict q.left (Nat.lt_succ_self _),v⟩

theorem carry_peak (q : T.Peak p (bare r 0) r) (o : Sources T) (w : T.n = p+1)
    (f : Grove r (T.take p)) (l : 4 ≤ r) (b : T.Peak r g i) (n : ℕ) :
    ∃ a, rootAt r p n ≤ a ∧ (term q (n+1)).Peak (border p r n) g a := by
  have k := forward q n b.bit
  obtain ⟨h,a,m⟩ := (split_last _ _).resolve_left (fun z => z k)
  obtain rfl := (m.high k).1.antisymm (b.high (back o w f l m.bit)).1
  exact ⟨_,(m.high k).2 rfl,m⟩
end R5ZChainStop
