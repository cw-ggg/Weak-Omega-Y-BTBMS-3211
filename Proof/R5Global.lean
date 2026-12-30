import R5GlobalHeads

/-! 有限和、上界和后继的合并入口。 -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace R5Global
open R5Translator (Translation EqualRank peaks figuresPlus)
open R5Series.Figure (Data Reach raw)
open BTBMS (Forest)

def base : Translation := nil.merge ((peaks.merge figuresPlus).merge heads.limit)

def sums := heads.sum base

abbrev Domain := heads.Domain base

variable {p q : Data} {K : ℕ}

theorem graph (s : List ℕ) (x : Forest) : sums.toOrdinary s = some x ↔ Domain (s,x) :=
  heads.graph base s x

theorem inverse (s : List ℕ) (x : Forest) : sums.toOrdinary s = some x ↔ sums.toWeak x = some s :=
  sums.inverse s x

theorem pair (h : Domain p) : sums.toOrdinary p.1 = some p.2 ∧ sums.toWeak p.2 = some p.1 ∧
    EqualRank p.1 p.2 := heads.pair base h

theorem zero : Domain ([],.empty) := .final rfl

theorem old (h : peaks.toOrdinary p.1 = some p.2 ∨ figuresPlus.toOrdinary p.1 = some p.2) : Domain p := by
  apply Support.Domain.final
  rw [base,Translation.merge_iff,Translation.merge_iff,Translation.merge_iff]
  exact .inr (.inl h)

theorem limit (h : heads.Pair p) : Domain (cap p) := by
  apply Support.Domain.final
  rw [base,Translation.merge_iff,Translation.merge_iff]
  exact .inr (.inr ((endY_iff _ _ _ _ _).mpr ⟨p,rfl,h⟩))

theorem seed (K : ℕ) : heads.Pair (stamp K) := (heads_iff _).mpr (.inl ⟨K,rfl⟩)

theorem mark (h : Reach K p) : heads.Pair p := (heads_iff _).mpr (.inr ⟨K,h⟩)

theorem main (h : heads.Pair p) : Domain p := by
  have g : Head p := heads.room h
  obtain ⟨s,b,rfl,r⟩ := g
  have d : ([] : List ℕ) < s.val.val ++ [2] := by
    cases s.val.val <;> exact List.Lex.nil
  have a := Support.Domain.add h zero d
  have q : join (raw s b) ([],.empty) = raw s b := by
    apply Prod.ext
    · exact List.append_nil _
    change plus b.val.val .empty = _
    change BTBMS.Tree.node (b.val.val.cols ++ []) = b.val.val
    rw [List.append_nil];cases b.val.val;rfl
  rw [q] at a;exact a

theorem add (h : heads.Pair p) (u : Domain q) (l : q.1 < p.1 ++ [2]) : Domain (join p q) :=
  .add h u l

theorem up (h : Domain p) : Domain (succ p) := .up h

end R5Global
