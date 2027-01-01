import R5ZCantorLiftFrontierObstruction
/-! A local failure uses at most one live source on each side. It does not
refer to a maximal matching, the physical comparison or a writer's layout. -/
set_option autoImplicit false
set_option maxHeartbeats 4400000
namespace R5Z.Cantor.Queries.LiftRun.Frontier
open R5ZTipDepth (Machine)
open R5ZTipOrder (Same)
open R5ZHeadWF (yFace bFace)
open Weak (Word)
open BTBMS (Forest)
variable {X Z : Type} [LinearOrder X] [LinearOrder Z] {A : LiftRun X} {D : LiftRun Z}
  {F : Face X} {G : Face Z} {P : Machine X Z} {Q : Machine Z X} {n : ℕ}

def Broken (A : LiftRun X) (D : LiftRun Z) (F : Face X) (G : Face Z)
    (P : Machine X Z) (n : ℕ) :=
  ∃ x, A.Level F 0 x ∧ (probe A D P n x = some none ∨
    ∃ v, probe A D P n x = some (some v) ∧ ¬ (G.real v ∧ Tracks F G x v))

def Clash (A : LiftRun X) (D : LiftRun Z) (F : Face X) (G : Face Z)
    (P : Machine X Z) (Q : Machine Z X) (n : ℕ) :=
  ∃ x y u v, A.Level F 0 x ∧ D.Level G 0 y ∧
    probe A D P n x = some (some v) ∧ probe D A Q n y = some (some u) ∧
    ¬ Same (· < ·) (· < ·) x u v y

def Witness (L : Machine Word Forest) (M : Machine Forest Word) (n : ℕ) :=
  Broken yRun bRun yFace bFace L n ∨ Broken bRun yRun bFace yFace M n ∨
  Clash yRun bRun yFace bFace L M n

omit [LinearOrder X] [LinearOrder Z] in
theorem broken_iff : Broken A D F G P n ↔ ¬ Response A D F G P n := by
  constructor
  · rintro ⟨x,h,e|⟨v,e,t⟩⟩ a
    · obtain ⟨_,k,_⟩ := a x h _ e;cases k
    obtain ⟨w,k,g⟩ := a x h _ e
    cases k; exact t g
  intro bad
  by_contra no
  apply bad
  intro x h r e
  cases r with
  | none => exact (no ⟨x,h,.inl e⟩).elim
  | some v => exact ⟨v,rfl,by by_contra t;exact no ⟨x,h,.inr ⟨v,e,t⟩⟩⟩

theorem clash_iff : Clash A D F G P Q n ↔ ¬ CompareAt A D F G P Q n := by
  constructor
  · rintro ⟨x,y,u,v,i,j,e,f,b⟩ a
    exact b (a x i y j v u e f)
  intro bad
  by_contra no
  apply bad
  intro x i y j v u e f
  by_contra t
  exact no ⟨x,y,u,v,i,j,e,f,t⟩

variable {L : Machine Word Forest} {M : Machine Forest Word}

theorem witness_iff : Witness L M n ↔ ¬ TrialAt L M n := by
  rw [Witness,broken_iff,broken_iff,clash_iff]
  constructor
  · rintro (f|g|c) a
    · exact f a.send
    · exact g a.back
    exact c a.cross
  intro b
  by_contra no
  rw [not_or,not_not,not_or,not_not,not_not] at no
  exact b ⟨no.1,no.2.1,no.2.2⟩

theorem Witness.persist {m : ℕ} (e : Witness L M n) (h : n ≤ m) : Witness L M m :=
  witness_iff.mpr fun t => witness_iff.mp e (t.earlier h)

theorem Witness.refutes (e : Witness L M n) : ¬ Tests L M :=
  fun a => witness_iff.mp e (screen a n)

theorem witnessed (h : Reached L M) : ¬ Tests L M ↔ ∃ n, Witness L M n := by
  rw [checked_iff,and_iff_right h,not_forall]
  exact exists_congr fun _ => witness_iff.symm

theorem cofinal (h : Reached L M) : Tests L M ↔ ∀ n, ∃ m ≥ n, TrialAt L M m := by
  refine ⟨fun a n => ⟨n,le_rfl,screen a n⟩,fun a => checked_iff.mpr ⟨h,?_⟩⟩
  intro n
  obtain ⟨m,i,j⟩ := a n
  exact j.earlier i
end R5Z.Cantor.Queries.LiftRun.Frontier
