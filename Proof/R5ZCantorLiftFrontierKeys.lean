import R5ZCantorLiftFrontierWitness
/-! Check actual tags as well as their decoded indices. A successful suffix
read alone need not identify a tag outside the finite alphabet. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace R5Z.Cantor.Queries.LiftRun.Frontier
open R5ZTipDepth (Machine)
open R5ZHeadWF (yFace bFace)
open Weak (Word)
open BTBMS (Forest)
variable {X Z : Type} {C : Codec X} {N : Names X} {F : Face X} {G : Face Z}

structure Recognizer (F : Face X) where
  real : X → Bool
  spec : ∀ x, real x = true ↔ F.real x

def tagged [DecidableEq X] (C : Codec X) (x : X) : Bool :=
  decide ((C.index x).map C.tag = some x)

theorem tagged_iff [DecidableEq X] (h : C.Correct N) (x : X) :
    tagged C x = true ↔ ∃ i, x = C.tag i := by
  rw [tagged,decide_eq_true_eq,Option.map_eq_some_iff]
  constructor
  · rintro ⟨i,_,e⟩;exact ⟨i,e.symm⟩
  rintro ⟨i,rfl⟩;exact ⟨i,h.index i,rfl⟩

def live [DecidableEq X] (A : LiftRun X) (f : Recognizer F) (x : X) : Bool :=
  A.stable x && f.real x && (F.q.support x).all (tagged F.c)

theorem live_iff [DecidableEq X] (A : LiftRun X) (f : Recognizer F) (h : F.c.Correct N) (x : X) :
    live A f x = true ↔ A.Level F 0 x := by
  simp only [live,Bool.and_eq_true,List.all_eq_true,tagged_iff h,f.spec,level_zero,Face.Fin,Tagged]
  exact ⟨fun a => ⟨⟨a.1.2,a.2⟩,a.1.1⟩,fun a => ⟨⟨a.2,a.1.1⟩,a.1.2⟩⟩

def pays [DecidableEq Z] (F : Face X) (g : Recognizer G) (x : X) (v : Z) : Bool :=
  g.real v && decide ((F.q.support x).mapM (F.c.moveSmall G.c) = some (G.q.support v))

theorem pays_iff [DecidableEq Z] (g : Recognizer G) (x : X) (v : Z) :
    pays F g x v = true ↔ G.real v ∧ Tracks F G x v := by
  rw [pays,Bool.and_eq_true,g.spec,decide_eq_true_eq,Tracks]

def badOne [DecidableEq X] [DecidableEq Z] (A : LiftRun X) (D : LiftRun Z)
    (f : Recognizer F) (g : Recognizer G) (P : Machine X Z) (n : ℕ) (x : X) : Bool :=
  live A f x && match probe A D P n x with
  | none => false
  | some none => true
  | some (some v) => !(pays F g x v)

theorem badOne_iff [DecidableEq X] [DecidableEq Z] (A : LiftRun X) (D : LiftRun Z)
    (f : Recognizer F) (g : Recognizer G) (a : F.c.Correct N) (P : Machine X Z) (n : ℕ) (x : X) :
    badOne A D f g P n x = true ↔ A.Level F 0 x ∧ (probe A D P n x = some none ∨
      ∃ v, probe A D P n x = some (some v) ∧ ¬ (G.real v ∧ Tracks F G x v)) := by
  rw [badOne,Bool.and_eq_true,live_iff A f a]
  cases probe A D P n x with
  | none => simp
  | some r => cases r <;> simp [←pays_iff g]

end R5Z.Cantor.Queries.LiftRun.Frontier
