import R5ZFeeStarBody
/-! 当前自由位的直接门。用 z 的实发出者和星号片的实际收款者分别核价。 -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace R5Z.Failure.FeeStar
open OY OY.Projection Fee OmegaY.Normalization.Scale Table
open OneY.Normalization (push)
variable {α : Type} [LinearOrder α] [OrderBot α] {M : Sheet α}
  {A B : Table} {q d x i m j t : ℕ} {g h P G H : Addr} {a b : Row}

theorem main_rises (r : Direct B q i) (v : Loc B q (P.tip q t))
    (s : B g q i) (b : P.tip q t < g) :
    ∃ H, main B i (P.tip q 0) = some H ∧ t < H.deg := by
  have z : ∀ U, Issued B i (P.tip q 0) U → P.tip q t < U → t < U.deg := by
    intro U u y
    rcases issued_cases u with e|e
    · have n := Table.pos u.1.1
      subst U
      exact (Addr.permits_iff n).mp v.valid.2.2
    exact lt_of_not_ge fun k => y.not_ge (e.trans_le
      (k.eq_or_lt.elim (fun e => (congrArg (Addr.tip P q) e).le) (fun e => (Addr.tip_right _ _ e).le)))
  have u : ∃ U, Issued B i (P.tip q 0) U ∧ P.tip q t < U := by
    rcases le_or_gt P g with w|w
    · have n : P ≠ .sky := fun e => (Addr.lt_sky (Table.pos s)).not_ge (e ▸ w)
      have e := v.prefix.resolve_left n
      have m := Table.lower s (Loc.of_bit e) w
      exact ⟨P,⟨⟨m,fun ⦃_⦄ y => r.2 ⟨_,y⟩⟩,
        Nat.zero_lt_of_lt ((Addr.permits_iff n).mp v.valid.2.2),
        by rw [Addr.q_tip,Fee.low.eq_def,if_pos (Table.lt e)]⟩,Addr.tip_lt _ _ _⟩
    rcases (Table.loc s).atCol with e|⟨R,k,e,_⟩
    · have l : g.size ≤ q := (Addr.size_eq (Table.pos e)).trans_le (Table.lt e)
      exact ((Addr.lt_tip (Table.valid e) l w t).not_ge b.le).elim
    subst g
    have f := Table.valid s
    have y := Addr.base_mono f.1 f.2.1 b.le
    obtain rfl := le_antisymm y (le_of_not_gt fun z =>
      (Addr.lt_tip v.valid.1 v.valid.2.1 z k).not_ge w.le)
    have u : t < k := lt_of_not_ge fun h => b.not_ge (h.eq_or_lt.elim
      (fun e => (congrArg (Addr.tip _ _) e).le) (fun e => (Addr.tip_right _ _ e).le))
    exact ⟨_,⟨⟨s,fun ⦃_⦄ y => r.2 ⟨_,y⟩⟩,Nat.zero_lt_of_lt u,
      by rw [Addr.q_tip,Fee.low.eq_def,Addr.q_tip,if_neg (lt_irrefl _)]⟩,b⟩
  obtain ⟨U,f,l⟩ := u
  obtain ⟨H,e,k⟩ := issued_max ⟨_,f⟩
  exact ⟨_,main_some.mpr ⟨e,k⟩,z H e (l.trans_le (k _ f))⟩

theorem low_base (r : GroupAt A B x q d a b P G) (c : CopyAt A B q d x)
    (M : Sheet α) (v : B.BelowCol (q+d) (x+d)) :
    posted M B (x+d) (P.tip q 0,a.2) = [M.old B (q+d) (P.tip q 0)] := by
  have n : ¬ LastPaid B (x+d) a.2 (P.tip q 0) := fun z =>
    (r.bounds.lower.trans_lt r.bound).not_ge (z.high (mem_rows.mp (moved_mem c r.src)).1)
  have k := r.start.trans_lt (Table.lt r.gap)
  have y := M.old_eq (h:=P.tip q 0) k (.inr v)
  simp only [posted,n,if_false,Sheet.nominal,Addr.deg_tip,if_true,y]

theorem direct_price (M : Sheet α) (v : Direct B q (q+d)) (e : SlotMax B (q+d) q (P.tip q t)) :
    M.old B (q+d) (P.tip q 0) ≤ pureFee t := by
  have z : cover B q (q+d) = some (q+d) := cover_some.mpr ⟨v,.inl rfl⟩
  simp only [Sheet.old,Addr.q_tip,z,Sheet.issue]
  cases k : main B (q+d) (P.tip q 0) with
  | none => exact Prod.Lex.le_iff.mpr ((Nat.zero_le t).eq_or_lt.elim
      (fun e => .inr ⟨e,le_rfl⟩) Or.inl)
  | some H =>
    have y := (main_some.mp k).1
    have u := e.high y.1.1
    rcases issued_cases y with r|r
    · exact ((Addr.tip_lt P q t).not_ge (r.symm.trans_le u)).elim
    have f : H.deg ≤ t := le_of_not_gt fun b => (Addr.tip_right P q b).not_ge (r.symm.trans_le u)
    have a := y.2.1
    apply Prod.Lex.le_iff.mpr
    left
    change H.deg-1 < t
    omega

theorem Window.current_main (w : Window A B q d (P.tip q t)) (r : GroupAt A B x q d a b P G)
    (l : x ≤ q+d) (M : Sheet α) :
    ∃ i H, Direct B (q+d) i ∧ main B i (P.tip (q+d) 0) = some H ∧ t < H.deg ∧
      posted M B (x+d) (move q d b) = [M.issue B i (P.tip (q+d) 0)] := by
  have v := Table.loc w.top.bit
  have z : Loc B (q+d) (P.tip (q+d) t) := by
    rcases v.prefix with e|e
    · rw [e];exact Loc.head _ _ _
    exact Loc.after ((w.last.eq (Table.lt e)).mpr e) v.valid.2.2
  obtain ⟨i,g,o,_,e,k⟩ := w.charge r l M
  have u := map_left (d:=d) v.valid.1 v.valid.2.1
  rw [Addr.map_tip,u,push_at] at e
  rw [r.low,Addr.map_tip,u,push_at] at k
  obtain ⟨H,f,y⟩ := main_rises o z ‹B g (q+d) (i+d)› e
  exact ⟨_,_,o,f,y,k⟩

def Live (M : Sheet α) (B : Table) (z : ℕ) : Prop :=
  ∀ ⦃i⦄ ⦃H P : Addr⦄, Direct B z i → main B i (P.tip z 0) = some H →
    ¬ Continued B i H → ¬ M.plus i → ⊥ < M.packet i

theorem Window.direct_current (w : Window A B q d (P.tip q t))
    (v : Direct B q (q+d)) (c : CopyAt A B q d x) (l : x ≤ q+d)
    (r : GroupAt A B x q d a b P G) (u : Live M B (q+d)) (read : α → List ℕ) :
    Current read B q d t M.name (posted M B (x+d)) P G a.2 (move q d b) := by
  refine .inr (.inl ⟨v,?_,?_⟩)
  · rw [low_base r c _ (w.site c.root.left l)]
    intro a e
    obtain rfl := List.mem_singleton.mp e
    exact direct_price M v w.top
  obtain ⟨i,H,m,p,k,e⟩ := w.current_main r l M
  rw [e,Sheet.issue,p]
  have t' : t ≤ H.deg - 1 := by omega
  simp only [Addr.q_tip]
  split
  · exact ⟨_,_,M.pos _,List.mem_cons_self,Prod.Lex.le_iff.mpr
      (t'.eq_or_lt.elim (fun y => .inr ⟨y,le_rfl⟩) Or.inl)⟩
  next z =>
    exact ⟨_,_,u m p (fun a => z (.inl a)) (fun a => z (.inr a)),List.mem_cons_self,
      Prod.Lex.le_iff.mpr (t'.eq_or_lt.elim (fun y => .inr ⟨y,le_rfl⟩) Or.inl)⟩
end R5Z.Failure.FeeStar
