import R5ZCantorLiftFrontierKeys
/-! A pair of finite input heads suffices. A bad response on one side ignores
its partner. An order or equality discrepancy needs two successful probes. -/
set_option autoImplicit false
set_option maxHeartbeats 3800000
namespace R5Z.Cantor.Queries.LiftRun.Frontier
open R5ZTipDepth (Machine)
open R5ZTipOrder (Same)
open R5ZHeadWF (yFace bFace)
open Weak (Word)
open BTBMS (Forest)
variable {X Z : Type} [LinearOrder X] [LinearOrder Z]
    {F : Face X} {G : Face Z} {N : Names X} {T : Names Z}

def mismatch (x : X) (y : Z) (a : Option (Option Z)) (b : Option (Option X)) : Bool :=
  match a,b with
  | some (some v),some (some u) => decide (¬ ((x < u ↔ v < y) ∧ (x = u ↔ v = y)))
  | _,_ => false

theorem mismatch_iff (x : X) (y : Z) (a : Option (Option Z)) (b : Option (Option X)) :
    mismatch x y a b = true ↔ ∃ u v, a = some (some v) ∧ b = some (some u) ∧
      ¬ Same (· < ·) (· < ·) x u v y := by
  rcases a with _|(_|v) <;> rcases b with _|(_|u) <;> simp [mismatch,Same]
  tauto

def badPair (A : LiftRun X) (D : LiftRun Z) (f : Recognizer F) (g : Recognizer G)
    (P : Machine X Z) (Q : Machine Z X) (n : ℕ) (x : X) (y : Z) : Bool :=
  live A f x && live D g y && mismatch x y (probe A D P n x) (probe D A Q n y)

theorem badPair_iff (A : LiftRun X) (D : LiftRun Z) (f : Recognizer F) (g : Recognizer G)
    (a : F.c.Correct N) (b : G.c.Correct T) (P : Machine X Z) (Q : Machine Z X) (n : ℕ) :
    (∃ x y, badPair A D f g P Q n x y = true) ↔ Clash A D F G P Q n := by
  simp only [badPair,Bool.and_eq_true,live_iff A f a,live_iff D g b,mismatch_iff,Clash]
  exact ⟨fun ⟨x,y,⟨h,k⟩,u,v,r⟩ => ⟨x,y,u,v,h,k,r⟩,fun ⟨x,y,u,v,h,k,r⟩ => ⟨x,y,⟨h,k⟩,u,v,r⟩⟩

variable (f : Recognizer yFace) (g : Recognizer bFace)
    (L : Machine Word Forest) (M : Machine Forest Word) (n : ℕ)

def alarm (x : Word) (y : Forest) : Bool :=
  badOne yRun bRun f g L n x || badOne bRun yRun g f M n y ||
    badPair yRun bRun f g L M n x y

theorem alarm_iff : (∃ x y, alarm f g L M n x y = true) ↔ Witness L M n := by
  rw [Witness,←badPair_iff yRun bRun f g Codec.words_ok Codec.forests_ok L M n]
  simp only [alarm,Bool.or_eq_true,badOne_iff yRun bRun f g Codec.words_ok,
    badOne_iff bRun yRun g f Codec.forests_ok,Broken]
  constructor
  · rintro ⟨x,y,(h|k)|a⟩
    · exact .inl ⟨x,h⟩
    · exact .inr (.inl ⟨y,k⟩)
    exact .inr (.inr ⟨x,y,a⟩)
  rintro (⟨x,h⟩|⟨y,k⟩|⟨x,y,a⟩)
  · exact ⟨x,.empty,.inl (.inl h)⟩
  · exact ⟨[],y,.inl (.inr k)⟩
  exact ⟨x,y,.inr a⟩

theorem refuted {x : Word} {y : Forest} (e : alarm f g L M n x y = true) : ¬ Tests L M :=
  ((alarm_iff f g L M n).mp ⟨x,y,e⟩).refutes

theorem detected (t : Reached L M) : ¬ Tests L M ↔ ∃ n x y, alarm f g L M n x y = true :=
  (witnessed t).trans (exists_congr fun i => (alarm_iff f g L M i).symm)
end R5Z.Cantor.Queries.LiftRun.Frontier
