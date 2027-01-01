import R5ZFeeStrip
/-! 直接从严格记录字辨认副列的第一真出口。 -/
set_option autoImplicit false
set_option maxHeartbeats 1700000
namespace R5Z.Fee
open OY OmegaY.Normalization.Scale Table Failure Outer
open OneY.Normalization (push)
noncomputable section
variable {A : Table} {q r d j x i m : ℕ} {H h g t : Addr}

theorem ground_le (v : h.Valid) : ground ≤ h := by
  induction h with
  | sky => exact Addr.le_sky _
  | tip H i n ih =>
    by_cases z : H = .sky
    · subst H
      cases i with
      | zero => cases n with
        | zero => exact le_rfl
        | succ n => exact (Addr.tip_right _ _ (Nat.succ_pos _)).le
      | succ i => exact (Addr.tip_left _ (Nat.succ_pos _) _ _).le
    have p := (Addr.permits_iff z).mp v.2.2
    have a := lt_of_le_of_ne (ih v.1) (fun e => by rw [← e] at p;exact (Nat.not_lt_zero _ p))
    exact (Addr.lt_tip (show ground.Valid from ⟨trivial,le_rfl,trivial⟩)
      (show ground.size ≤ i from (show 1 ≤ H.q+1 by omega).trans ((Addr.size_eq z).symm.trans_le v.2.1)) a _).le

theorem ground_gap (y : A H m r) (p : 0 < H.deg) : ground < H.tip r 0 := by
  have e : ground < H := lt_of_le_of_ne (ground_le (Table.valid y)) (by
    intro v;rw [← v] at p;exact (Nat.not_lt_zero _ p))
  exact Addr.lt_tip (show ground.Valid from ⟨trivial,le_rfl,trivial⟩) ((Nat.zero_le m).trans_lt (Table.lt y)) e _

theorem start_lt (H : Addr) (r : ℕ) : H.tip r 0 < initial H r := by
  rw [initial];split
  · exact Addr.tip_lt _ _ _
  exact Addr.tip_right _ _ (by decide)

theorem initial_gap (p : LastPaid A r m H) (a : A h r x) (k : h < initial H r) : h ≤ H.tip r 0 := by
  have v : h < H := k.trans_le (by rw [initial];split;exact le_rfl;exact (Addr.tip_lt _ _ _).le)
  by_contra! b
  obtain ⟨t,z⟩ := group_tip p a b.le v
  cases e : h.deg with
  | zero => rw [e] at t;exact b.ne t.symm
  | succ n =>
    rw [initial,if_neg (by omega)] at k
    rw [e] at t
    exact k.not_ge (t ▸ ((show 1 ≤ n+1 by omega).eq_or_lt.elim (fun i => (congrArg (Addr.tip H r) i).le)
      (fun i => (Addr.tip_right _ _ i).le)))

def sep (H : Addr) (r : ℕ) : Symbol := [entry (r+1) ground,entry r (initial H r)]

theorem sep_move (p : Entry A q d j r m H) :
    (sep H r).map (moved q d) = sep H (r+d) := by
  have u := p.fromQ
  simp only [sep,List.map_cons,List.map_nil,moved,entry,ofLex_toLex,push_right u,
    push_right (by omega : q ≤ r+1),ground_fixed p,initial_shift p,Nat.add_right_comm r 1 d]

theorem sep_front (c : records A x < sep H r) (y : A h i x) :
    i ≤ r+1 ∧ (i = r+1 → h ≤ ground) := by
  obtain ⟨a,t,b⟩ := record_above y
  have k : entry i h ≤ entry (r+1) ground := by
    cases e : records A x with
    | nil => rw [e] at t;contradiction
    | cons z Z =>
      have l := sorted A x
      rw [e] at l t c
      have u : a ≤ z := (List.mem_cons.mp t).elim Eq.le
        (fun h => ((List.pairwise_cons.mp l).1 _ h).le)
      exact b.trans (u.trans ((List.cons_lt_cons_iff.mp c).elim le_of_lt (fun p => p.1.le)))
  exact (Prod.Lex.le_iff.mp k).elim (fun v => ⟨v.le,fun h => (v.ne h).elim⟩)
      (fun v => ⟨v.1.le,fun _ => v.2⟩)

theorem sep_low (p : LastPaid A r m H) (a : 0 < H.deg) (c : records A x < sep H r)
    (y : A ground (r+1) x) : LowExit A r x H ground := by
  refine ⟨fun ⦃_ _⦄ f => (sep_front c f).1,fun ⦃_⦄ b => (sep_front c b).2 rfl,?_⟩
  intro h b
  apply initial_gap p b
  by_contra! z
  have u : ground < h := ((ground_gap p.paid.1 a).trans (start_lt H r)).trans_le z
  have v : entry (r+1) ground ∈ records A x := (has _).mpr
    ⟨y,fun ⦃_⦄ y => (sep_front c y).2 rfl,fun ⦃_ _⦄ e y => ((sep_front c y).1.not_gt e).elim⟩
  obtain ⟨g,d,k⟩ := slotMax (show A.BelowCol r x from ⟨_,b⟩)
  have w : entry r g ∈ records A x := (has _).mpr ⟨d,k,by
    intro i t e y
    have i' : i = r+1 := le_antisymm (sep_front c y).1 e
    exact ((sep_front c y).2 i').trans_lt (u.trans_le (k b))⟩
  apply c.not_ge
  have l := sorted A x
  obtain ⟨j,Z,e⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_mem v)
  rw [e] at v w l ⊢
  have nj : j = entry (r+1) ground := by
    by_contra n
    have t := (List.pairwise_cons.mp l).1 _ ((List.mem_cons.mp v).resolve_left (Ne.symm n))
    have f := sep_front c ((has j).mp (e.symm ▸ List.mem_cons_self)).bit
    exact t.not_ge (Prod.Lex.le_iff.mpr (f.1.lt_or_eq.imp_right fun u => ⟨u,f.2 u⟩))
  subst j
  have t : entry r g ∈ Z := (List.mem_cons.mp w).resolve_left (by simp [entry])
  have u : entry r (initial H r) ≤ entry r g := Prod.Lex.le_iff.mpr (.inr ⟨rfl,z.trans (k b)⟩)
  cases Z with
  | nil => contradiction
  | cons y L =>
    have h : entry r g ≤ y := (List.mem_cons.mp t).elim Eq.le
      (fun n => ((List.pairwise_cons.mp (List.pairwise_cons.mp l).2).1 _ n).le)
    exact List.cons_le_cons _ (Pieces.from_single.mpr (u.trans h))

theorem LowLink.under (v : Quiet A q r ground (initial H r)) (o : A.Ordered)
    (w : LowLink A r x H t) : t = ground ∧ records A x < sep H r := by
  have f := w.lowest.bit
  have l := Table.lt f
  have t' : A t (r+1) (r+2) := by
    rcases (show r+2 ≤ x from l).eq_or_lt with u|u
    · exact (u.symm ▸ f)
    by_contra n
    obtain ⟨j,_,a,b,_⟩ := o u (Nat.lt_succ_self _) f n
    omega
  have eq := le_antisymm (v.bottom t') (ground_le (Table.valid f))
  subst t
  refine ⟨rfl,?_⟩
  apply sorted_lt (a:=entry r (initial H r)) (sorted _ _)
  · exact (List.pairwise_cons.mpr ⟨fun z m => by
      obtain rfl := List.mem_singleton.mp m
      exact Prod.Lex.lt_iff.mpr (.inl (Nat.lt_succ_self _)),by simp⟩)
  · exact fun n => (start_lt H r).not_ge (w.atRoot.high ((has _).mp n).bit)
  · exact List.mem_cons_of_mem _ List.mem_cons_self
  intro a b c
  have y := ((has _).mp b).bit
  rcases Prod.Lex.lt_iff.mp c with e|⟨e,u⟩
  · have u : (ofLex a).1 = r+1 := le_antisymm (w.direct.2 ⟨_,y⟩) e
    rw [u] at y
    have z := le_antisymm (w.lowest.high y) (ground_le (Table.valid y))
    exact List.mem_cons.mpr (.inl (by rw [← toLex_ofLex a,entry,← u,← z]))
  change r = _ at e
  rw [← e] at y
  exact ((start_lt H r).trans u).not_ge (w.atRoot.high y) |>.elim
end
end R5Z.Fee
