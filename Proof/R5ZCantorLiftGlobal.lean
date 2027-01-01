import R5ZCantorLiftInduct
/-! Passing from stable resolvers to whole finite head functions. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace R5Z.Cantor.Queries.LiftRun
open Named (Books heads)
variable {α β : Type} [LinearOrder α] [LinearOrder β]
variable {A : LiftRun α} {D : LiftRun β} {F : Face α} {G : Face β}
variable {N : Names α} {M : Names β} {S P : α → Prop} {T Q : β → Prop}
variable {b : Books α α} {w : List α} {c : Books β β} {v : List β}
variable {f : α → Option β} {g : β → Option α} {x : α} {y : β} {n : ℕ}
variable {r : α → Option β} {s : β → Option α}

theorem Prior.core (a : A.Declines F.Fin) (l : ∀ n, Prior A D F G n f g) :
    F.Core G f ∧ F.Undo f g := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro x v
    obtain ⟨n,i⟩ := (a.levels _).mp v
    obtain ⟨y,e,j,h⟩ := (l n).seg.out _ i
    exact ⟨y,e,j.fin.1,h⟩
  · intro x z v u b
    obtain ⟨n,i⟩ := (a.levels _).mp v
    obtain ⟨m,j⟩ := (a.levels _).mp u
    exact (l (max n m)).seg.lt _ (i.up (le_max_left _ _)) _ (j.up (le_max_right _ _)) b
  intro x v
  obtain ⟨n,i⟩ := (a.levels _).mp v
  exact (l n).ret _ i

theorem Segment.agree (l : Segment F G (A.Level F 0) (D.Level G 0) r)
    (x : α) (i : A.Level F 0 x) : A.head D r x = r x := by
  obtain ⟨y,e,h,_⟩ := l.out _ i
  have p := (level_zero.mp i).2
  have q := (level_zero.mp h).2
  change A.step D r (A.run D r (A.budget x)) x = r x
  rw [step,if_pos p,e]
  simp [q]

theorem Segment.lift (l : Segment F G (A.Level F 0) (D.Level G 0) r) :
    Segment F G (A.Level F 0) (D.Level G 0) (A.head D r) := by
  constructor
  · intro x i
    rw [l.agree x i]
    exact l.out _ i
  intro x i z j h y t
  rw [l.agree x i,l.agree z j]
  exact l.lt _ i _ j h y t

structure Terminals (A : LiftRun α) (D : LiftRun β) (F : Face α) (G : Face β)
    (r : α → Option β) (s : β → Option α) : Prop where
  left : Segment F G (A.Level F 0) (D.Level G 0) r
  right : Segment G F (D.Level G 0) (A.Level F 0) s
  back : Returns (A.Level F 0) r s

theorem Terminals.all (l : Terminals A D F G r s)
    (a : Bridge A D F G N M S T) (d : Bridge D A G F M N T S) (n : ℕ) :
    Prior A D F G n (A.head D r) (D.head A s) ∧ Prior D A G F n (D.head A s) (A.head D r) := by
  apply a.all d l.left.lift l.right.lift _ n
  intro x i y e
  rw [l.left.agree x i] at e
  rw [l.right.agree y (l.left.result i e).1]
  exact l.back _ i _ e

theorem Terminals.global (l : Terminals A D F G r s)
    (a : Bridge A D F G N M S T) (d : Bridge D A G F M N T S) :
    F.Core G (A.head D r) ∧ G.Core F (D.head A s) ∧
    F.Undo (A.head D r) (D.head A s) ∧ G.Undo (D.head A s) (A.head D r) := by
  have h := Prior.core a.left.declines (fun n => (l.all a d n).1)
  have k := Prior.core a.right.declines (fun n => (l.all a d n).2)
  exact ⟨h.1,k.1,h.2,k.2⟩
end R5Z.Cantor.Queries.LiftRun
