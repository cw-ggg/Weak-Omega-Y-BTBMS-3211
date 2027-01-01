import R5ZCantorLiftFrontierDiagnostic
/-! Local tests at one finite budget. A pending probe imposes no obligation.
Only one source on each side is needed for an order comparison. -/
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace R5Z.Cantor.Queries.LiftRun.Frontier
open R5ZTipDepth (Machine limit success grow inner)
open R5ZHeadWF (yFace bFace)
open R5ZTipOrder (Same)
open Weak (Word)
open BTBMS (Forest)
variable {X Z : Type} [LinearOrder X] [LinearOrder Z] {A : LiftRun X} {D : LiftRun Z}
  {F : Face X} {G : Face Z} {P : Machine X Z} {Q : Machine Z X}
  {x u : X} {y v : Z} {n : ℕ}

def Response (A : LiftRun X) (D : LiftRun Z) (F : Face X) (G : Face Z)
    (P : Machine X Z) (n : ℕ) :=
  ∀ x, A.Level F 0 x → ∀ r, probe A D P n x = some r →
    ∃ v, r = some v ∧ G.real v ∧ Tracks F G x v

def CompareAt (A : LiftRun X) (D : LiftRun Z) (F : Face X) (G : Face Z)
    (P : Machine X Z) (Q : Machine Z X) (n : ℕ) :=
  ∀ x, A.Level F 0 x → ∀ y, D.Level G 0 y → ∀ v u,
    probe A D P n x = some (some v) → probe D A Q n y = some (some u) →
    Same (· < ·) (· < ·) x u v y

structure Screen (A : LiftRun X) (D : LiftRun Z) (F : Face X) (G : Face Z)
    (P : Machine X Z) (Q : Machine Z X) (n : ℕ) : Prop where
  send : Response A D F G P n
  back : Response D A G F Q n
  cross : CompareAt A D F G P Q n

theorem response_of_segment (t : Segment F G (A.Level F 0) (D.Level G 0) (limit A D P)) :
    Response A D F G P n := by
  intro a h r e
  obtain ⟨z,q,m,k⟩ := t.out a h
  have f := ((verdict (level_zero.mp h).2).mp e).2
  exact ⟨z,f.symm.trans q,m.fin.1,k⟩

theorem compare_of_terminals (t : Terminals A D F G (limit A D P) (limit D A Q)) :
    CompareAt A D F G P Q n := by
  intro a h b k z w i j
  have f := ((verdict (level_zero.mp h).2).mp i).2
  have g := ((verdict (level_zero.mp k).2).mp j).2
  have r := t.back a h z f
  have m := (t.left.result h f).1
  rcases lt_trichotomy z b with l|l|l
  · have q := t.right.lt _ m _ k l _ _ r g
    exact ⟨iff_of_true q l,iff_of_false q.ne l.ne⟩
  · subst z
    obtain rfl := Option.some.inj (r.symm.trans g)
    exact ⟨iff_of_false (lt_irrefl _) (lt_irrefl _),iff_of_true rfl rfl⟩
  have q := t.right.lt _ k _ m l _ _ g r
  exact ⟨iff_of_false q.not_gt l.not_gt,iff_of_false q.ne' l.ne'⟩

theorem screen {L : Machine Word Forest} {M : Machine Forest Word} (t : Tests L M) (n : ℕ) :
    Screen yRun bRun yFace bFace L M n := by
  have a := t.1.segment Codec.words_ok Codec.forests_ok
  have b := t.2.1.segment Codec.forests_ok Codec.words_ok
  exact ⟨response_of_segment a,response_of_segment b,compare_of_terminals ⟨a,b,t.2.2.returns⟩⟩

end R5Z.Cantor.Queries.LiftRun.Frontier
