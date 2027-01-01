import R5ZCantorLiftFullSeed
/-! A pair of single-block fixed points at a specified budget.
    Only the two actual head values are used. No compatibility of ranks is needed. -/
set_option autoImplicit false
set_option maxHeartbeats 2300000
namespace R5Z.Cantor.Queries.LiftRun.Full
open Heads (Forward Backward fromY fromBT letterY letterB)
open Weak (Word)
open BTBMS (Forest)
open R5ZFullPairRank (Single atom)
open R5ZStableSeeds (singleton)
open R5ZHeadWF (bFace)

structure Native (y e : Forest) : Prop where
  fixed : Fixed B y
  blocks : Queries.ordinary.blocks y = [e]
  real : bFace.real e
  stable : bRun.stable e = true
  tree : R5ZTreeBT.tree e = .node e (.tail .empty) (.tail .empty)
  support : Queries.ordinary.support e = []

variable {x d : Word} {y e : Forest} {g : Forward} {j : Backward}

theorem match_blocks (a : Single x d) (b : Native y e)
    (f : g d = some e) (t : j e = some d) :
    Heads.letterY g d [] = some e ∧ Heads.letterB j e [] = some d := by
  constructor
  · apply singleton Site.weak_source Site.ordinary_source Site.weak_empty
      (R5ZYFirst.native_iff.mpr a.fin.1.1) b.real.1 a.tree b.tree
    exact empty_head Heads.weak_model Heads.ordinary_model a.fin.1 b.real a.support b.support f
  apply singleton Site.ordinary_source Site.weak_source Site.ordinary_empty
    b.real.1 (R5ZYFirst.native_iff.mpr a.fin.1.1) b.tree a.tree
  exact empty_head Heads.ordinary_model Heads.weak_model b.real a.fin.1 b.support a.support t

theorem raw (a : Single x d) (b : Native y e) (f : g d = some e) (t : j e = some d) :
    fromY g x = some y ∧ fromBT g j y = some x := by
  obtain ⟨i,l⟩ := match_blocks a b f t
  have u := minimum weak_step forests a.fixed b.fixed 1 a.blocks b.blocks a.support i
  have v := minimum ordinary_step words b.fixed a.fixed 1 b.blocks a.blocks b.support l
  have r : Across (fun w z => weak.convert (Heads.letterY g) R5ZSupportBT.joinLetters w = some z ∧
      Queries.ordinary.convert (Heads.letterB j) R5Z.YRestore.restoreY z = some w)
      (Codec.words.read x).term (Codec.forests.read y).term := by
    rw [atom Codec.words_ok a.fixed,atom Codec.forests_ok b.fixed]
    exact .entry ⟨u,v⟩
  obtain ⟨m,h,_⟩ := Y.fixed a.fixed
  change m.val.val = x at h
  subst x
  obtain ⟨k,h,_⟩ := B.fixed b.fixed
  change k.val.val = y at h
  subst y
  have p : checkY (Heads.letterY g) m.val.val = some k.val.val := by
    rw [checkY,if_pos ((Weak.valid_iff _).mpr ⟨m,rfl⟩)]
    exact Codec.forests_ok.apply_move (z:=k) (r.sub fun _ _ h => h.1)
  exact ⟨p,checked.mpr ⟨Codec.words_ok.apply_move (z:=m) (r.reverse.sub fun _ _ h => h.2),p⟩⟩
end R5Z.Cantor.Queries.LiftRun.Full
