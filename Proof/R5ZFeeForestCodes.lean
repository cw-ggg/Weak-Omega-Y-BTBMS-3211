import R5ZFeeForestMark
/-! 用同一挂点的严格记录比较有无树、第二父和 D/S。移号时只在原片跨过插入名次才改变这枚号。 -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace R5Z.Fee.Pieces.Forest
open Classical OY OmegaY.Normalization.Scale Table Failure Failure.FeeStar Outer
open OneY.Normalization (push)
noncomputable section
variable {A : Table} {x y i j u v m f q d r k n : ℕ} {g h : Addr} {s t : Symbol} {a b : Option ℕ}

theorem mark_le (l : Mark u s a) (r : Mark u t b) (w : s ≤ t) : a ≤ b := by
  cases l with
  | plain | early => exact Option.none_le
  | @named j g S j0 g0 =>
    cases r with
    | plain =>
      have h := ((consLe.mp w).resolve_left (lt_irrefl _)).2
      exact ((List.nil_lt_cons _ _).not_ge h).elim
    | @early k _ _ k0 =>
      have h := ((consLe.mp w).resolve_left (lt_irrefl _)).2
      have f := (consLe.mp h).elim le_of_lt (fun e => e.1.le)
      have : j ≤ k := (Prod.Lex.le_iff.mp f).elim le_of_lt (fun e => e.1.le)
      omega
    | @named k H T k0 H0 =>
      have h := ((consLe.mp w).resolve_left (lt_irrefl _)).2
      have f := (consLe.mp h).elim le_of_lt (fun e => e.1.le)
      apply Option.some_le_some.mpr
      rcases Prod.Lex.le_iff.mp f with e|⟨e,b⟩
      · change j < k at e
        unfold parity;split_ifs <;> omega
      change j = k at e
      change g ≤ H at b
      subst k
      apply Nat.add_le_add_left
      unfold parity
      split
      · exact Nat.zero_le _
      next n =>
        rw [if_neg]
        rintro ⟨rfl,rfl⟩
        obtain rfl := le_antisymm b g0
        exact n ⟨rfl,le_antisymm ((consLe.mp h).resolve_left (lt_irrefl _)).2 (by cases S;exact le_rfl;exact (List.nil_lt_cons _ _).le)⟩

theorem Mark.moved (a0 : Mark u s a) (q0 : 2 ≤ q) (d : ℕ) :
    Mark (push q d u) (s.map (Outer.moved q d)) (a.map (push (2*q) (2*d))) := by
  have z : 0 < q := by omega
  have r (j : ℕ) (h : Addr) : Outer.moved q d (entry j h) = entry (push q d j) (h.map (push q d)) := rfl
  cases a0 with
  | plain => simp only [List.map_singleton,r,ground_map z,Option.map_none];exact .plain
  | @early j h t l =>
    simp only [List.map_cons,r,ground_map z,Option.map_none,push_left (l.trans_le q0)]
    exact .early l
  | @named j h t l k =>
    have e : parity (h.map (push q d)) (t.map (Outer.moved q d)) = parity h t := by
      have b : h.map (push q d) = secondRow ↔ h = secondRow := by
        rw [← (Addr.strict (pushMono q d)).injective.eq_iff (a:=h) (b:=secondRow)]
        simp only [second_fixed q0]
      simp only [parity,b,List.map_eq_nil_iff]
    have c : push (2*q) (2*d) (2*j + parity h t) =
        2*push q d j + parity (h.map (push q d)) (t.map (Outer.moved q d)) := by
      rw [e];unfold push parity;split_ifs <;> omega
    simp only [List.map_cons,r,ground_map z,Option.map_some,c]
    apply Mark.named (by unfold push;split <;> omega)
    exact (second_fixed q0).symm.trans_le ((Addr.strict (pushMono q d)).monotone k)

theorem Place.bound (p : Place A m u v) (r : Direct A u i) (l : i < v)
    (h : absName A m v i = some n) : n < 2*m := by
  unfold absName bodyNumber at h
  split at h
  next =>
    obtain ⟨j,t,rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨L,w⟩ := List.getLast?_eq_some_iff.mp t
    have a := List.mem_filter.mp (show j ∈ bodyNames A m (i-1) by rw [w];simp)
    have b := of_decide_eq_true a.2
    rw [Nat.sub_add_cancel (Nat.zero_lt_of_lt r.1.left)] at b
    have k : j < m := by
      rcases List.mem_append.mp a.1 with v|v
      · exact (path_mem.mp v).1
      obtain rfl := List.mem_singleton.mp v
      exact (first_lt.not_ge (p.weak r.1.left l le_rfl p.before.le b)).elim
    split <;> omega
  contradiction

structure Marked (A : Table) (m u v : ℕ) : Prop extends Place A m u v where
  shape : ∀ ⦃i⦄, Direct A u i → i < v → Mark u (records A i) (absName A m v i)

theorem Marked.compare (z : Marked A m u v) (w : Marked A f x y)
    (a : Direct A u i) (b : i < v) (a' : Direct A x j) (b' : j < y)
    (l : 2 ≤ q) (k : 2 ≤ r) (endR : n = 0 ∨ f ≤ r) (align : push q d u = push r n x)
    (e : (records A i).map (moved q d) ≤ (records A j).map (moved r n)) :
    absName A m v i ≤ absName A f y j := by
  have c := (z.shape a b).moved l d
  rw [align] at c
  have t := mark_le c ((w.shape a' b').moved k n) e
  cases h : absName A m v i with
  | none => exact Option.none_le
  | some p =>
    rw [h,Option.map_some] at t
    cases g : absName A f y j with
    | none => rw [g] at t;contradiction
    | some o =>
      rw [g,Option.map_some,Option.some_le_some] at t
      apply Option.some_le_some.mpr
      have := w.toPlace.bound a' b' g
      unfold push at t;split_ifs at t <;> omega
end
end R5Z.Fee.Pieces.Forest
