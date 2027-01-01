import R5ZCantorLiftHullRun
import R5ZCantorLiftCriterion
/-! Transfer suborders of stable heads with an explicit bound per layer. -/
set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace R5Z.Cantor.Queries.LiftRun.Hull
open Named (Books)
variable {α β : Type} [LinearOrder α] [LinearOrder β]
variable {A : LiftRun α} {D : LiftRun β} {F : Face α} {G : Face β}
variable {N : Names α} {M : Names β} {S P U : α → Prop} {T Q V : β → Prop}
variable {b : Books α α} {w : List α} {c : Books β β} {v : List β}
variable {f : α → Option β} {g : β → Option α} {x : α} {y : β} {n : ℕ}

open R5ZTipDepth (Machine limit success)
variable {L : Machine α β} {K : Machine β α}

structure Coupled (A : LiftRun α) (D : LiftRun β) (F : Face α) (G : Face β)
    (N : Names α) (M : Names β) (U : α → Prop) (V : β → Prop)
    (L : Machine α β) (K : Machine β α) : Prop where
  left : Basis A F N U
  right : Basis D G M V
  send : Segment F G U V (limit A D L)
  back : Segment G F V U (limit D A K)
  undo : Returns U (limit A D L) (limit D A K)

variable (a : Bridge A D F G N M S T) (d : Bridge D A G F M N T S)
variable (k : Coupled A D F G N M U V L K)
include a d k

theorem Coupled.results :
    Result A D F G (A.Hull F U) (D.Hull G V) (limit A D L) (limit D A K) ∧
    Result D A G F (D.Hull G V) (A.Hull F U) (limit D A K) (limit A D L) :=
  all a d k.left k.right (recurs _ _ _ _) (recurs _ _ _ _) k.send k.back k.undo

theorem Coupled.align :
    Align A D F G N M S T (A.Hull F U) (D.Hull G V) (limit A D L) := by
  obtain ⟨l,r⟩ := k.results a d
  have i : ∀ x, A.Hull F U x → F.Fin x := fun _ e => k.left.fin e
  have j : ∀ y, D.Hull G V y → G.Fin y := fun _ e => k.right.fin e
  have u := k.left.hull_inv a.left
  have h := a.natural _ _ i j u (k.right.hull_inv a.right) _ _ l.seg r.seg l.ret
  exact ⟨a.left.toSide,a.right.toSide,a.empty,i,j,u,l.seg,h.1⟩

omit d in
theorem Coupled.flip : Coupled D A G F M N V U K L :=
  ⟨k.right,k.left,k.back,k.send,(base a k.left k.right k.send k.back k.undo).2⟩

theorem Coupled.run (m : ℕ)
    (up : ∀ x, U x → ∃ y, R5ZTipDepth.run A D L m x = some y)
    (down : ∀ y, V y → ∃ x, R5ZTipDepth.run D A K m y = some x)
    (i : A.Layer F U n x) :
    ∃ y, D.Layer G V n y ∧ Tracks F G x y ∧ A.stable x = D.stable y ∧
      ∀ l ≥ m+n, R5ZTipDepth.run A D L l x = some y ∧ R5ZTipDepth.run D A K l y = some x := by
  have h := (layers a d k.left k.right (recurs _ _ _ _) (recurs _ _ _ _)
    k.send k.back k.undo n).1
  obtain ⟨y,e,j,t⟩ := h.seg.out _ i
  exact ⟨_,j,t,h.st _ i _ e,fun _ l =>
    ⟨R5ZTipDepth.grow l ((bound m up i).trans e),
     R5ZTipDepth.grow l ((bound m down j).trans (h.ret _ i _ e))⟩⟩

theorem Coupled.lt (i : A.Hull F U x) {x' : α} (j : A.Hull F U x') {m l : ℕ} {y' : β}
    (e : R5ZTipDepth.run A D L l x = some y) (t : R5ZTipDepth.run A D L m x' = some y') :
    x < x' ↔ y < y' := by
  obtain ⟨u,v⟩ := k.results a d
  have p := success.mpr ⟨_,e⟩
  have q := success.mpr ⟨_,t⟩
  exact ⟨fun z => u.seg.lt _ i _ j z _ _ p q,fun z => v.seg.lt _ (u.seg.result i p).1 _
    (u.seg.result j q).1 z _ _ (u.ret _ i _ p) (u.ret _ j _ q)⟩
end R5Z.Cantor.Queries.LiftRun.Hull
