import R5ZFeeSibling
/-! §7.3 预支只读三份原清单。分别归约末高以前的费用、首个实父的入列和换父以后的实串。 -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
namespace R5Z.Fee
open OY OY.Projection
noncomputable section
variable {α : Type} [LinearOrder α] [OrderBot α] {n d m : ℕ} {K : α}
  {P X Y W : List (Letter α)} {D : List (Slot α)} {a : Letter α}

/-- 在同父实付中，已经还原的旧行放在 `P`，本组原清单放在 `X`。 -/
def postedRaw (P X : List (Letter α)) (D : List (Slot α)) : Advance α :=
  ⟨reduce P,reduce (P ++ X),reduce D⟩

omit [OrderBot α] in
theorem raw_sum : (postedRaw P X D).incoming = credit (reduce P) (reduce X) := reduce_split P X

omit [OrderBot α] in
theorem raw_change : debit (postedRaw P X D).prior (postedRaw P X D).incoming = reduce X := by
  rw [raw_sum];exact debit_credit _ _

omit [OrderBot α] in
theorem raw_top : (postedRaw P X D).incoming = credit (postedRaw P X D).prior [a] ↔ reduce X = [a] := by
  rw [raw_sum];exact (credit_strict _).injective.eq_iff

/-- 单笔、未到门槛和越过整组共同适用的结算条件。 -/
theorem raw_shape (allowed : X ≠ [] → reduce X ≤ [pureFee d] → Allowed K (reduce X))
    (done : reduce X = [pureFee d] → D = []) : (postedRaw P X D).valid K d := by
  refine ⟨reduce_desc _,fun h k => ?_,fun h => ?_⟩
  · rw [raw_change]
    apply allowed
    · rintro rfl;simp [postedRaw] at h
    rw [raw_sum] at k
    exact (credit_strict _).le_iff_le.mp k
  rw [done (raw_top.mp h)];rfl

theorem raw_single (e : reduce X = [a]) (last : a = pureFee d → D = []) :
    (postedRaw P X D).valid K d := by
  apply raw_shape
  · rw [e];exact fun _ _ => Or.inl rfl
  exact fun h => last (List.singleton_inj.mp (e.symm.trans h))

theorem raw_above (e : [pureFee d] < reduce X) : (postedRaw P X D).valid K d :=
  raw_shape (fun _ h => (e.not_ge h).elim) (fun h => (e.ne' h).elim)

theorem raw_below (e : reduce X ≤ reduce P) :
    (Advance.mk (reduce P) (reduce X) (reduce D)).valid K d := by
  exact ⟨reduce_desc _,fun h => (e.not_gt h).elim,fun h => ((credit_pos (reduce P) (pureFee (α:=α) d)).not_ge (h.symm.trans_le e)).elim⟩

omit [OrderBot α] in
theorem reduce_hit (e : a ∈ X) : ∃ b T, reduce X = b::T ∧ a ≤ b := by
  induction X with
  | nil => contradiction
  | cons b Y ih =>
    rw [reduce]
    rcases List.mem_cons.mp e with rfl|e
    · cases reduce Y with
      | nil => exact ⟨_,_,rfl,le_rfl⟩
      | cons c Q => rw [credit];split
                    · next g => exact ⟨_,_,rfl,g.le⟩
                    exact ⟨_,_,rfl,le_rfl⟩
    obtain ⟨c,T,t,k⟩ := ih e
    rw [t,credit]
    split
    · exact ⟨_,_,rfl,k⟩
    next z => exact ⟨_,_,rfl,k.trans (le_of_not_gt z)⟩

omit [OrderBot α] in
theorem reduce_bound (e : ∀ b ∈ X, b < a) : reduce X < [a] := by
  induction X with
  | nil => exact List.Lex.nil
  | cons b Y ih =>
    rw [reduce]
    have v := ih (fun c t => e _ (List.mem_cons_of_mem _ t))
    cases u : reduce Y with
    | nil => exact List.Lex.rel (e _ List.mem_cons_self)
    | cons c T =>
      rw [credit];split
      · rwa [u] at v
      exact List.Lex.rel (e _ List.mem_cons_self)

omit [OrderBot α] in
theorem reduce_cap (e : ∀ b ∈ X, b < a) : reduce (X ++ [a]) = [a] := by
  rw [reduce_split,reduce_fixed (X:=[a]) (by simp [Desc])]
  have t := reduce_bound e
  cases r : reduce X with
  | nil => rfl
  | cons b Y =>
    rw [credit,if_pos ((List.cons_lt_cons_iff.mp (show b::Y < [a] from r ▸ t)).resolve_right
      (fun v => List.not_lt_nil Y v.2))]

/-- 本组已有本名开价，之后原件都低于纯上端，或恰在最后到达纯上端。 -/
structure Saturated (K : α) (n : ℕ) (X : List (Letter α)) (D : List (Slot α)) : Prop where
  pos : 0 < n
  stamp : lowFee (n-1) K ∈ X
  endAt : (∀ b ∈ X, b < pureFee n) ∨
    ∃ Y, X = Y ++ [pureFee n] ∧ (∀ b ∈ Y, b < pureFee n) ∧ D = []

namespace Saturated
variable (s : Saturated K n X D)
include s

theorem range : [lowFee (n-1) K] ≤ reduce X ∧ reduce X ≤ [pureFee n] ∧
    (reduce X = [pureFee n] → D = []) := by
  constructor
  · obtain ⟨b,T,z,h⟩ := reduce_hit s.stamp
    rw [z]; exact consLe.mpr (h.eq_or_lt.elim (fun e => .inr ⟨e,nilLe _⟩) Or.inl)
  rcases s.endAt with u|⟨Y,rfl,y,e⟩
  · exact ⟨(reduce_bound u).le,fun v => ((reduce_bound u).ne v).elim⟩
  exact ⟨(reduce_cap y).le,fun _ => e⟩

theorem shape (r : n ≤ d) : (postedRaw P X D).valid K d := by
  obtain ⟨l,u,y⟩ := s.range
  rcases u.eq_or_lt with e|e
  · exact raw_single e (fun _ => y e)
  apply raw_shape
  · intro _ _
    cases z : reduce X with
    | nil => rw [z] at l;exact ((List.nil_lt_cons _ _).not_ge l).elim
    | cons b W =>
      right
      rw [z] at l e
      have t := (consLe.mp l).elim le_of_lt (fun v => v.1.le)
      have x := (List.cons_lt_cons_iff.mp e).resolve_right (fun v => List.not_lt_nil _ v.2)
      have a : (ofLex b).1 < n := (Prod.Lex.lt_iff.mp x).resolve_right (fun v => v.2.not_ge bot_le)
      exact ((Prod.Lex.le_iff.mp t).resolve_left (by change ¬ n-1 < (ofLex b).1;omega)).2
  intro v
  have g : [pureFee (α:=α) n] ≤ [pureFee d] := consLe.mpr ((pure_le r).eq_or_lt.elim
    (fun a => .inr ⟨a,le_rfl⟩) Or.inl)
  exact ((e.trans_le g).ne v).elim
end Saturated
end
end R5Z.Fee
