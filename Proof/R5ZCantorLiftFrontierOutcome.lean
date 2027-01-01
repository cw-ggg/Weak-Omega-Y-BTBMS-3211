import R5ZCantorLiftFrontierSafe
/-! A decision on a pair of raw inputs suffices once their final responses
are known. There is no need to compare different fuel levels at run time. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace R5Z.Cantor.Queries.LiftRun.Frontier
open R5ZTipDepth (Machine limit success)
open R5ZTipOrder (Same)
open R5ZHeadWF (yFace bFace)
open Weak (Word)
open BTBMS (Forest)
variable {X Z : Type} {A : LiftRun X} {D : LiftRun Z} {F : Face X} {G : Face Z}
    {P : Machine X Z} {u : X → Option Z} {v : Z → Option X}

def Answers (A : LiftRun X) (F : Face X) (G : Face Z) (u : X → Option Z) :=
  ∀ x, A.Level F 0 x → ∃ y, u x = some y ∧ G.real y ∧ Tracks F G x y

def Agrees (A : LiftRun X) (D : LiftRun Z) (F : Face X) (P : Machine X Z) (u : X → Option Z) :=
  ∀ x, A.Level F 0 x → u x = limit A D P x

def Matches [LinearOrder X] [LinearOrder Z] (A : LiftRun X) (D : LiftRun Z)
    (F : Face X) (G : Face Z) (u : X → Option Z) (v : Z → Option X) :=
  ∀ x, A.Level F 0 x → ∀ y, D.Level G 0 y → ∀ b a, u x = some b → v y = some a →
    Same (· < ·) (· < ·) x a b y

theorem Answers.ready (h : Answers A F G u) (a : Agrees A D F P u) {x : X}
    (s : A.Level F 0 x) : ∃ n, ready A D P n x = true := by
  obtain ⟨y,e,_⟩ := h x s
  have k := (level_zero.mp s).2
  obtain ⟨n,p⟩ := settled_some k ((a x s).symm.trans e)
  exact ⟨n,((verdict k).mp p).1⟩

theorem Answers.response (h : Answers A F G u) (a : Agrees A D F P u) (n : ℕ) :
    Response A D F G P n := by
  intro x s r e
  obtain ⟨y,q,k⟩ := h x s
  have b := ((verdict (level_zero.mp s).2).mp e).2
  exact ⟨y,b.symm.trans ((a x s).symm.trans q),k⟩

theorem answers [LinearOrder X] [LinearOrder Z] (a : Agrees A D F P u)
    (h : AtStable A D F G P) : Answers A F G u := by
  intro x s
  obtain ⟨n,y,e,k⟩ := h.out x s.fin (level_zero.mp s).2
  exact ⟨y,(a x s).trans (success.mpr ⟨n,e⟩),k⟩

variable {L : Machine Word Forest} {M : Machine Forest Word}
    {r : Word → Option Forest} {s : Forest → Option Word}

theorem outcome (a : Agrees yRun bRun yFace L r) (b : Agrees bRun yRun bFace M s) :
    Tests L M ↔ Answers yRun yFace bFace r ∧ Answers bRun bFace yFace s ∧
      Matches yRun bRun yFace bFace r s := by
  constructor
  · intro t
    refine ⟨answers a t.1,answers b t.2.1,?_⟩
    intro x i y j l k h e
    exact sampled (screen t) i j ((a _ i).symm.trans h) ((b _ j).symm.trans e)
  rintro ⟨f,g,c⟩
  refine checked_iff.mpr ⟨⟨fun _ h => f.ready a h.live,fun _ h => g.ready b h.live⟩,
    fun n => ⟨f.response a n,g.response b n,?_⟩⟩
  intro x i y j l k e h
  exact c x i y j l k ((a x i).trans ((verdict (level_zero.mp i).2).mp e).2)
    ((b y j).trans ((verdict (level_zero.mp j).2).mp h).2)
end R5Z.Cantor.Queries.LiftRun.Frontier
