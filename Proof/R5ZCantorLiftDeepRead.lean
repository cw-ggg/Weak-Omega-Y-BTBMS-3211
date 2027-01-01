import R5ZCantorLiftDeepMove
import R5ZNestPrior
/-! The actual log identifies the unique called child of a guarded read,
even before the recursive run on the parent is known. -/
set_option autoImplicit false
set_option maxHeartbeats 4600000
set_option maxRecDepth 22000
namespace R5Z.Cantor.Queries.LiftRun.Deep
open R5ZTipDepth (inner Machine forward backward)
open R5ZTipStruct (resolveTrees)
open R5ZEvenBody (trees)
open Frontier (Recognizer guarded descends_iff)
open Frontier.Decide (weakTest ordinaryTest)
open R5Z.Cantor.Queries.LiftRun.Even (letter cost)

theorem guarded_one {X Z : Type} [LinearOrder X] {A : LiftRun X} {F : Face X} {N : Names X}
    (f : Recognizer F) (c : F.c.Correct N) {P : Machine X Z} {x u : X} {v : Z}
    {l : Frontier.Trees X} {r : Frontier.Trees Z} (a : R5ZTipStruct.Pass X Z)
    (e : P.read x = some l)
    (b : resolveTrees P.src P.dst a x (P.fuel x l) l = some ([(u,v)],r))
    (p : F.Fin u) (d : u < x) : (guarded A f P).read x = some l := by
  have h : inner P x = [u] := by
    rw [inner,e]
    exact ((R5ZTipDepth.trace P.src P.dst a.small a.head a.head _ _ l).log _ _ b).1.symm
  rw [Frontier.guarded_read,if_pos _ ,e]
  apply (descends_iff A f c P x).mpr
  intro _ z m
  rw [h,List.mem_singleton] at m;subst z;exact ⟨p,d⟩

theorem smaller (k : ℕ) : letter k < letterY k := by
  apply List.Lex.cons;apply List.Lex.cons
  match k with
  | 0 => exact .nil
  | 1 => exact .cons .nil
  | k+2 => exact .cons (.rel (by decide : 13 < 20))

theorem readY (k : ℕ) : send.read (letterY k) = some (weakTrees k) := by
  have u : (forward yRead bRead).read (letterY k) = some (weakTrees k) := by
    have j : (Even.yPort R5ZEvenFamily.readMany).read (letterY k) = none := R5ZNestPrior.earlier k
    simp only [forward,yRead,j];exact R5ZNestGrid.read k
  exact guarded_one (A:=yRun) (P:=forward yRead bRead) weakTest Codec.words_ok (stepY (cost k)) u
    (moveY (k:=k) le_rfl) (Even.all k).native.fin (smaller k)

theorem readB (k : ℕ) : back.read (letterB k) = some (trees k) := by
  have u : (backward bRead yRead).read (letterB k) = some (trees k) := by
    simp only [backward,bRead,letterB,earlier];exact R5ZEvenBody.read_head k
  exact guarded_one (A:=bRun) (P:=backward bRead yRead) ordinaryTest Codec.forests_ok (stepB (cost k)) u
    (moveB (k:=k) le_rfl) (R5ZEvenBT.ready k) (R5ZEvenBody.smaller k).1

theorem writeB (k : ℕ) : send.write (trees k) = some (letterB k) := by
  change (Even.bPort.write (trees k) <|> R5ZEvenBody.write (trees k)) = _
  rw [skipB];exact R5ZEvenBody.write_head k

theorem writeY (k : ℕ) : back.write (weakTrees k) = some (letterY k) := by
  change (Self.yPort.write (weakTrees k) <|> R5ZEvenY.writeY (weakTrees k)) = _
  rw [skipY];exact R5ZNestWrite.written k
end R5Z.Cantor.Queries.LiftRun.Deep
