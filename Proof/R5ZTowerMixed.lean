import R5ZTowerMixedFamily
/-! 两套统一程序的实际自动预算、固定预算以及跨程序比较。 -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 12000
namespace R5ZTowerMixed
open R5Z.Cantor R5Z.Cantor.Queries
open Weak (Word)
open BTBMS (Forest)
open R5Translator (EqualRank)
open R5ZSupportBT (Native)
open LiftRun (yRun bRun)
open LiftRun.Line (Supported)
open R5ZTipDepth (run)
open R5ZSiteRun.Plus (endY endB)
open LiftRun

variable {x z : Word} {y d : Forest}

theorem towerFinite (n : ℕ) : Exact (Tower.toOrdinary (n+2)) (Tower.toWeak (n+2)) AllowedY AllowedB :=
  (mixed n).lift (finite (run yRun bRun R5ZTowerTerm.YMachine (n+2))
    (run bRun yRun R5ZTowerTerm.BMachine (n+2)))

theorem selfFinite (n : ℕ) : Exact (Self.toOrdinary (n+2)) (Self.toWeak (n+2)) AllowedY AllowedB :=
  ((mixed n).extend (g':=Self.toWeak (n+2)) (fun y _ => (Self.retains _).2 y)).lift
    (finite (run yRun bRun R5ZSelfTerm.YMachine (n+2)) (run bRun yRun R5ZSelfTerm.BMachine (n+2)))

theorem towerHigh (n : ℕ) : Exact (Tower.toOrdinary (n+1)) (Tower.toWeak (n+1)) HighY HighB :=
  ((seeds n).union (children n)).lift (finite (run yRun bRun R5ZTowerTerm.YMachine (n+1))
    (run bRun yRun R5ZTowerTerm.BMachine (n+1)))

theorem selfHigh (n : ℕ) : Exact (Self.toOrdinary (n+1)) (Self.toWeak (n+1)) HighY HighB :=
  (((seeds n).union (children n)).extend (g':=Self.toWeak (n+1)) (fun y _ => (Self.retains _).2 y)).lift
    (finite (run yRun bRun R5ZSelfTerm.YMachine (n+1)) (run bRun yRun R5ZSelfTerm.BMachine (n+1)))

theorem towerLeaves : Leaves R5ZTowerTerm.decideBT MixedY MixedB :=
  (mixed 0).extend (fun _ v _ h => R5ZTowerTerm.decideBT_graph.mpr ⟨v,2,h⟩)

theorem selfLeaves : Leaves R5ZSelfTerm.decideBT MixedY MixedB :=
  towerLeaves.extend (fun y _ => R5ZSelfTerm.retains.2 y)

theorem towerExact : Exact R5ZTowerTerm.decideY R5ZTowerTerm.decideBT AllowedY AllowedB :=
  towerLeaves.lift tower

theorem selfExact : Exact R5ZSelfTerm.decideY R5ZSelfTerm.decideBT AllowedY AllowedB :=
  selfLeaves.lift self

theorem towerGuard (h : R5ZTowerTerm.decideBT y = some x) : Native y :=
  (R5ZTowerTerm.decideBT_graph.mp h).1

theorem selfGuard (h : R5ZSelfTerm.decideBT y = some x) : Native y :=
  (R5ZSelfTerm.decideBT_graph.mp h).1

theorem graphY (u : AllowedY x) (y : Forest) :
    (R5ZTowerTerm.decideY x = some y ↔ EqualRank x y) ∧
    (R5ZTowerTerm.decideBT y = some x ↔ EqualRank x y) ∧
    (R5ZSelfTerm.decideY x = some y ↔ EqualRank x y) ∧
    (R5ZSelfTerm.decideBT y = some x ↔ EqualRank x y) :=
  ⟨towerExact.graphY u y,towerExact.reverseY u y,selfExact.graphY u y,selfExact.reverseY u y⟩

theorem graphB (v : AllowedB y) (x : Word) :
    (R5ZTowerTerm.decideBT y = some x ↔ EqualRank x y) ∧
    (R5ZSelfTerm.decideBT y = some x ↔ EqualRank x y) :=
  ⟨towerExact.rawB towerGuard v x,selfExact.rawB selfGuard v x⟩

theorem ordered (h : AllowedY x) (k : AllowedY z)
    (a : R5ZTowerTerm.decideY x = some y) (b : R5ZSelfTerm.decideY z = some d) :
    x < z ↔ y < d := towerExact.ordered selfExact h k a b

theorem orderedB (h : AllowedB y) (k : AllowedB d)
    (a : R5ZTowerTerm.decideBT y = some x) (b : R5ZSelfTerm.decideBT d = some z) :
    y < d ↔ x < z := towerExact.orderedB selfExact h k (towerGuard a) (selfGuard b) a b

theorem lineY (h : Line.AllowedY x) : AllowedY x := fun _ i => .inl (h _ i)
theorem lineB (h : Line.AllowedB y) : AllowedB y := fun _ i => .inl (h _ i)

theorem belowY (s : Y.point) (h : Y.raw s < endY) : AllowedY (Y.raw s) :=
  lineY (fun _ i => .inl ((R5ZSiteRun.Plus.left s).mpr h _ i))

theorem belowB (t : B.point) (h : B.raw t < endB) : AllowedB (B.raw t) :=
  lineB (fun _ i => .inl ((R5ZSiteRun.Plus.right t).mpr h _ i))

theorem towerCertified : Exact R5ZTowerTerm.decideY R5ZTowerTerm.decideBT
    (Supported Codec.words (CertifiedY R5ZTowerTerm.decideBT))
    (Supported Codec.forests (CertifiedB R5ZTowerTerm.decideBT)) := certified tower

theorem selfCertified : Exact R5ZSelfTerm.decideY R5ZSelfTerm.decideBT
    (Supported Codec.words (CertifiedY R5ZSelfTerm.decideBT))
    (Supported Codec.forests (CertifiedB R5ZSelfTerm.decideBT)) := certified self

end R5ZTowerMixed
