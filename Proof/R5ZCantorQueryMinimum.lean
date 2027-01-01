import R5ZCantorQueryIdentity
import R5ZRenameYStrict
import R5ZRenameBTFinite
/-! The first pair of letters has empty support. Its action alone determines
    the entire strict initial segment below the limit of finite epsilon indices. -/
set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace R5Z.Cantor.Queries
open R5Z.Cantor.Small (limit)
open R5ZRenameBT (least)
open Weak (Word)
open BTBMS (Forest)
open R5ZFan (finite)
variable {α β : Type} {N : Names α} {M : Names β} {C : Codec α} {D : Codec β}
variable {q : Queries α} {r : Queries β} {g : BlockMap α β} {x : α} {y : β}

theorem repeat_map {f : α → Option β} (p : f x = some y) (n : ℕ) :
    (List.replicate n x).mapM f = some (List.replicate n y) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ,List.mapM_cons,p,ih,List.replicate_succ];rfl

theorem minimum [LinearOrder α] [LinearOrder β] {read : List β → β} {w : α} {z : β}
    {T : β → Prop} (s : q.Step N) (a : r.Alphabet M T read)
    (v : Fixed N w) (u : Fixed M z) (n : ℕ)
    (l : q.blocks w = List.replicate n x) (k : r.blocks z = List.replicate n y)
    (e : q.support x = []) (p : g x [] = some y) : q.convert g read w = some z := by
  have b : q.applyBlock g (q.convert g read) x = some y := by rw [applyBlock,e];exact p
  rw [s.equation _ _ v,prepare,l,repeat_map b,← k,Option.map_some,a.back z u]

theorem on_small {f : α → Option β} (c : C.Correct N) (d : D.Correct M)
    (p : ∀ i, f (C.tag i) = some (D.tag i)) {a : N.point} (h : N.rank a < limit) :
    ∃ b : M.point, C.move D f (N.raw a) = some (M.raw b) ∧ N.rank a = M.rank b := by
  obtain ⟨t,_,u,v,l⟩ := c.integer h
  obtain ⟨b,_,k,w⟩ := d.realize v
  refine ⟨b,d.apply_move ?_,l.symm.trans k.symm⟩
  apply (u.reverse.compose w).sub
  rintro _ _ ⟨i,rfl,rfl⟩;exact p i

theorem fixedY (i : ℕ) : Fixed Y (Small.weak i) := by rw [Fixed,Small.scoreY];exact Small.epsilon i

theorem fixedB (i : ℕ) : Fixed B (finite i) := by rw [Fixed,Small.scoreB];exact Small.epsilon i

theorem emptyY : weak.support [4] = [] := by decide +kernel

theorem emptyB : ordinary.support least = [] := by decide +kernel

theorem tagY {f : WeakMap} (p : f [4] [] = some least) (i : ℕ) :
    weak.convert f R5ZSupportBT.joinLetters (Small.weak i) = some (finite i) :=
  minimum weak_step forests (fixedY i) (fixedB i) (i+1) (R5ZRenameY.tag_entry i)
    (R5ZRenameBT.finite_scan i) emptyY p

theorem tagB {f : OrdinaryMap} (p : f least [] = some [4]) (i : ℕ) :
    ordinary.convert f YRestore.restoreY (finite i) = some (Small.weak i) :=
  minimum ordinary_step words (fixedB i) (fixedY i) (i+1) (R5ZRenameBT.finite_scan i)
    (R5ZRenameY.tag_entry i) emptyB p

end R5Z.Cantor.Queries
