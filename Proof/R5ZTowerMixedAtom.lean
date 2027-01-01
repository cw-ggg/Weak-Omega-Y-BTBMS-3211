import R5ZCantorLiftLineGraph
import R5ZCantorLiftTowerExact
import R5ZSelfTermStrict
/-! 原子写出不要求回调已经保秩。由此可以从实际的整词复查反推出两次回调。 -/
set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 10000
namespace R5ZTowerMixed
open R5Z.Cantor R5Z.Cantor.Queries
open Weak (Word)
open BTBMS (Forest)
open Heads (Forward Backward fromY fromBT)
open R5Translator (EqualRank)
open R5ZSupportBT (Native)

theorem writeY (s : Sized Word) (x : Word) (h : s.term = .atom x) : Codec.words.write s = x := by
  have e : (pieces s).map Sized.term = [.atom x] := by rw [term_parts,h];rfl
  obtain ⟨t,u,v⟩ := List.map_eq_singleton_iff.mp e
  change Weak.expand _ _ s = x
  rw [Weak.expand,u,List.flatMap_cons,v,List.flatMap_nil,List.append_nil]

theorem writeB (s : Sized Forest) (y : Forest) (h : s.term = .atom y) : Codec.forests.write s = y := by
  obtain ⟨_,n,b⟩ := s
  dsimp only at h ⊢
  subst_vars
  cases n with
  | zero => exact (Nat.not_succ_le_zero 0 b).elim
  | succ => rfl

theorem move_atom {α β : Type} {C : Codec α} {D : Codec β} {N : Names α}
    (c : C.Correct N) (d : ∀ (s : Sized β) y, s.term = Form.atom y → D.write s = y)
    {x : α} (h : Fixed N x) (f : α → Option β) : C.move D f x = f x := by
  apply Option.ext
  intro y
  rw [Codec.move,Option.map_eq_some_iff]
  have a := R5ZFullPairRank.atom c h
  have e (z : β) : (∃ s, changeNames f (C.read x) = some s ∧ s.term = .atom z) ↔ f x = some z := by
    rw [change_iff,a]
    have p := (C.read x).bound
    rw [a] at p
    cases k : (C.read x).budget with
    | zero => rw [k] at p;exact (Nat.not_succ_le_zero 0 p).elim
    | succ => simp [leaf]
  constructor
  · rintro ⟨s,k,u⟩
    obtain ⟨z,l⟩ := accepts.mp ⟨s,k⟩ x (by rw [a];exact List.mem_cons_self)
    obtain ⟨t,r,b⟩ := (e z).mpr l
    obtain rfl := Option.some.inj (k.symm.trans r)
    rwa [←u,d _ _ b]
  intro h
  obtain ⟨s,k,b⟩ := (e y).mpr h
  exact ⟨s,k,d _ _ b⟩

def send (a : Forward) := weak.convert (Heads.letterY a) R5ZSupportBT.joinLetters
def back (b : Backward) := ordinary.convert (Heads.letterB b) R5Z.YRestore.restoreY

variable {a f : Forward} {b g : Backward} {x : Word} {y : Forest}

theorem forward_atom (h : Fixed Y x) (a : Forward) : fromY a x = send a x := by
  obtain ⟨s,u,_⟩ := Y.fixed h
  rw [fromY,checkY,if_pos ((Weak.valid_iff _).mpr ⟨s,u⟩)]
  exact move_atom Codec.words_ok writeB h _

theorem backward_atom (h : Fixed B y) (b : Backward) : towardY (Heads.letterB b) y = back b y :=
  move_atom Codec.forests_ok writeY h _

theorem callbacks (p : Fixed Y x) (q : Fixed B y) :
    fromBT a b y = some x ↔ send a x = some y ∧ back b y = some x := by
  rw [fromBT,checked,backward_atom q,←fromY,forward_atom p,and_comm]

/-- 自动预算只需在原生普通输入上等于相应的复查程序。 -/
structure Runs (f : Forward) (g : Backward) (a : Forward) (b : Backward) : Prop where
  forward : ∀ x, f x = fromY a x
  backward : ∀ y, Native y → g y = fromBT a b y
  check : ∀ {x y}, g y = some x → f x = some y

theorem finite (a : Forward) (b : Backward) : Runs (fromY a) (fromBT a b) a b :=
  ⟨fun _ => rfl,fun _ _ => rfl,fun h => (checked.mp h).2⟩

theorem tower : Runs R5ZTowerTerm.decideY R5ZTowerTerm.decideBT
    (R5ZTipDepth.limit LiftRun.yRun LiftRun.bRun R5ZTowerTerm.YMachine)
    (R5ZTipDepth.limit LiftRun.bRun LiftRun.yRun R5ZTowerTerm.BMachine) where
  forward x := (R5ZTowerTerm.outerY x le_rfl).2
  backward y v := by
    rw [R5ZTowerTerm.decideBT,if_pos (R5ZPaste.check_iff.mpr v)]
    exact (R5ZTowerTerm.outerBT (R5ZTowerTerm.native_ready v) le_rfl).2.2
  check := R5ZTowerTerm.rechecked

theorem self : Runs R5ZSelfTerm.decideY R5ZSelfTerm.decideBT
    (R5ZTipDepth.limit LiftRun.yRun LiftRun.bRun R5ZSelfTerm.YMachine)
    (R5ZTipDepth.limit LiftRun.bRun LiftRun.yRun R5ZSelfTerm.BMachine) :=
  ⟨R5ZSelfTerm.decideY_eq,fun _ => R5ZSelfTerm.decideBT_eq,R5ZSelfTerm.rechecked⟩

end R5ZTowerMixed
