import R5ZChainNestedScore

/-! 在切根之前允许第二分量暂时增加。经过旧见证行之后恢复整对字典序比较。 -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace R5ZChainNested
open OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table R5ZChainArms
open R5Series hiding mv
open OneY.Normalization (push)
variable {A B : Table} {h g : Addr} {r t u i j a x n k : ℕ}
variable {s v : ℕ} {p b : Pair}
open scoped Classical

def Before (A : Table) (r j t : ℕ) (p b : Pair) : Prop :=
  p ≤ b ∨ Row A r j t ∧ Mark A r j t ∧ (ofLex p).1 ≤ (ofLex b).1

theorem Before.finish (w : Before A r j t p b) (f : Row B s v i → Row A r j t)
    (y : Row B s v i → Mark B s v i → Mark A r j t) :
    bump B s v i p ≤ bump A r j t b := by
  have m : (ofLex p).1 ≤ (ofLex b).1 := w.elim (fun e => (Prod.Lex.le_iff'.mp e).1) (·.2.2)
  by_cases h : Row A r j t ∧ Mark A r j t
  · rw [bump,bump,if_pos h.1,if_pos h.2];split_ifs
    · exact Prod.Lex.le_iff'.mpr ⟨Nat.succ_le_succ m,fun _ => le_rfl⟩
    · exact Prod.Lex.le_iff.mpr (.inl (Nat.lt_succ_of_le m))
    exact Prod.Lex.le_iff.mpr (.inl (Nat.lt_succ_of_le m))
  have d : p ≤ b := w.resolve_right fun z => h ⟨z.1,z.2.1⟩
  by_cases g : Row B s v i
  · have e : ¬ Mark A r j t := fun z => h ⟨f g,z⟩
    rw [bump,bump,if_pos g,if_pos (f g),if_neg e,if_neg (fun z => e (y g z))]
    exact Prod.Lex.le_iff'.mpr ⟨m,fun k => Nat.succ_le_succ ((Prod.Lex.le_iff'.mp d).2 k)⟩
  rw [bump,if_neg g]
  by_cases k : Row A r j t
  · rw [bump,if_pos k,if_neg (fun z => h ⟨k,z⟩)]
    exact d.trans (Prod.Lex.le_iff.mpr (.inr ⟨rfl,Nat.le_succ _⟩))
  rwa [bump,if_neg k]

theorem bridge (y : i ≤ u) (w : scan B s v i ≤ b)
    (f : ∀ z, i ≤ z → z < u → Row B s v z → Row A r j t ∧ Mark A r j t ∧ ¬ Mark B s v z) :
    Before A r j t (scan B s v u) b := by
  induction u, y using Nat.le_induction with
  | base => exact .inl w
  | succ u y ih =>
    have m := ih (fun z k h => f z k (Nat.lt_succ_of_lt h))
    rw [scan_succ,bump]
    split
    next g =>
      obtain ⟨c,d,e⟩ := f u y (Nat.lt_succ_self _) g
      rw [if_neg e]
      exact .inr ⟨c,d,m.elim (fun e => (Prod.Lex.le_iff'.mp e).1) (·.2.2)⟩
    exact m

theorem compare_push (D : ℕ)
    (rows : ∀ i, i ≤ t → Row B s v (push a D i) → Row A r j i)
    (marks : ∀ i, i ≤ t → Row B s v (push a D i) → Mark B s v (push a D i) → Mark A r j i)
    (gap : a ≤ t → ∀ z, a ≤ z → z < push a D a → Row B s v z →
        Row A r j a ∧ Mark A r j a ∧ ¬ Mark B s v z) :
    scan B s v (push a D t+1) ≤ scan A r j (t+1) := by
  induction t with
  | zero =>
    rw [scan_succ,scan_succ]
    apply Before.finish _ (rows _ le_rfl) (marks _ le_rfl)
    refine bridge (Nat.zero_le _) (by exact le_rfl) ?_
    intro z _ h
    by_cases w : a = 0
    · subst a;exact gap le_rfl z (Nat.zero_le _) h
    rw [push_left (by omega : 0 < a)] at h;omega
  | succ t ih =>
    have l := Nat.le_succ t
    have y := ih (fun i m => rows i (m.trans l)) (fun i m => marks i (m.trans l)) (fun v => gap (v.trans l))
    rw [scan_succ,scan_succ]
    apply Before.finish _ (rows _ le_rfl) (marks _ le_rfl)
    refine bridge (pushMono a D (Nat.lt_succ_self _)) y ?_
    intro z b c
    have eq : a = t+1 := by unfold push at b c;split_ifs at * <;> omega
    subst a
    rw [push_left (Nat.lt_succ_self t)] at b
    exact gap le_rfl z b c
end R5ZChainNested
