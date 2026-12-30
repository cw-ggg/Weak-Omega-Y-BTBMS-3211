import R5GlobalEnd

/-! 可变长度的有限和。两边独立用自己的输入长度作递归界。 -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace R5Global.Support
open R5Series.Figure (Data raw)
open R5Translator (Translation EqualRank)
open BTBMS (Forest)
variable (f : Support) (g : Translation)

def times (n : ℕ) : Translation := Nat.rec (motive:=fun _ => Translation) g
  (fun _ h => g.merge ((after h).merge (f.prepend h))) n

inductive Domain : Data → Prop
  | final {p : Data} : g.toOrdinary p.1 = some p.2 → Domain p
  | up {p : Data} : Domain p → Domain (succ p)
  | add {p q : Data} : f.Pair p → Domain q → q.1 < p.1 ++ [2] → Domain (join p q)

variable {p : Data} {n : ℕ}

theorem next : (f.times g (n+1)).toOrdinary p.1 = some p.2 ↔
    g.toOrdinary p.1 = some p.2 ∨ Last (f.times g n) 1 [] p ∨ f.Step (f.times g n) p := by
  rw [show f.times g (n+1) = g.merge ((after (f.times g n)).merge (f.prepend (f.times g n))) from rfl,
    Translation.merge_iff,Translation.merge_iff]
  exact or_congr_right (or_congr (endY_iff _ _ _ _ _) (f.forward _ p.1 p.2))

theorem accepts (h : (f.times g n).toOrdinary p.1 = some p.2) : f.Domain g p := by
  induction n generalizing p with
  | zero => exact .final h
  | succ n ih =>
    rcases (f.next g).mp h with b|⟨a,rfl,q⟩|⟨a,b,rfl,e,q,t⟩
    · exact .final b
    · exact .up (ih q)
    exact .add e (ih q) t

theorem complete (h : f.Domain g p) (w : p.1.length ≤ n ∨ p.2.cols.length ≤ n) :
    (f.times g n).toOrdinary p.1 = some p.2 := by
  induction h generalizing n with
  | final e =>
    cases n with
    | zero => exact e
    | succ n => exact (f.next g).mpr (.inl e)
  | @up a _ ih =>
    change (a.1 ++ [1]).length ≤ n ∨ (a.2.cols ++ [[]]).length ≤ n at w
    simp only [List.length_append,List.length_singleton] at w
    cases n with
    | zero => omega
    | succ n => exact (f.next g).mpr (.inr (.inl ⟨a,rfl,ih (by omega)⟩))
  | @add a b u _ l ih =>
    have z := f.size u
    simp only [join,List.length_append,plus_cols] at w
    cases n with
    | zero => omega
    | succ n => exact (f.next g).mpr (.inr (.inr ⟨a,b,rfl,u,ih (by omega),l⟩))

def sum : Translation where
  toOrdinary s := (f.times g s.length).toOrdinary s
  toWeak x := (f.times g x.cols.length).toWeak x
  inverse s x := by
    rw [← (f.times g x.cols.length).inverse]
    exact ⟨fun e => f.complete g (p:=(s,x)) (f.accepts g (p:=(s,x)) e) (.inr le_rfl),
      fun e => f.complete g (p:=(s,x)) (f.accepts g (p:=(s,x)) e) (.inl le_rfl)⟩
  sound := by intro s x e;exact (f.times g s.length).sound e

theorem graph (s : List ℕ) (x : Forest) : (f.sum g).toOrdinary s = some x ↔ f.Domain g (s,x) :=
  ⟨f.accepts g (p:=(s,x)) (n:=s.length),fun h => f.complete g (n:=s.length) h (.inl le_rfl)⟩

theorem pair (h : f.Domain g p) : (f.sum g).toOrdinary p.1 = some p.2 ∧
    (f.sum g).toWeak p.2 = some p.1 ∧ EqualRank p.1 p.2 := by
  have q := (f.graph g p.1 p.2).mpr h
  exact ⟨q,((f.sum g).inverse _ _).mp q,(f.sum g).sound q⟩

end R5Global.Support
