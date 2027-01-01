import R5ZCantorLiftHullStep
/-! Close the next layer, including mixed comparisons. -/
set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace R5Z.Cantor.Queries.LiftRun.Hull
open Named (Books)
variable {α β : Type} [LinearOrder α] [LinearOrder β]
variable {A : LiftRun α} {D : LiftRun β} {F : Face α} {G : Face β}
variable {N : Names α} {M : Names β} {S P U : α → Prop} {T Q V : β → Prop}
variable {b : Books α α} {w : List α} {c : Books β β} {v : List β}
variable {f : α → Option β} {g : β → Option α} {x : α} {y : β} {n : ℕ}

theorem align (a : Bridge A D F G N M S T) (i : Basis A F N U) (j : Basis D G M V)
    (p : Segment F G (A.Layer F U n) (D.Layer G V n) f)
    (q : Segment G F (D.Layer G V n) (A.Layer F U n) g)
    (h : Returns (A.Layer F U n) f g) :
    Align A D F G N M S T (A.Layer F U n) (D.Layer G V n) f ∧ Returns (D.Layer G V n) g f := by
  have l : ∀ x, A.Layer F U n x → F.Fin x := fun _ u => (i.level u).fin
  have k : ∀ y, D.Layer G V n y → G.Fin y := fun _ u => (j.level u).fin
  have u := i.closed a.left n
  obtain ⟨b,e⟩ := a.natural _ _ l k u (j.closed a.right n) f g p q h
  exact ⟨⟨a.left.toSide,a.right.toSide,a.empty,l,k,u,p,b⟩,e⟩

theorem extend (a : Bridge A D F G N M S T) (i : Basis A F N U) (j : Basis D G M V)
    (r : Recurs A D F f) (s : Recurs D A G g)
    (k : Result A D F G (A.Layer F U n) (D.Layer G V n) f g)
    (l : Result D A G F (D.Layer G V n) (A.Layer F U n) g f) :
    Result A D F G (A.Layer F U (n+1)) (D.Layer G V (n+1)) f g := by
  have z := a.pass _ _ _ (align a i j k.seg l.seg k.ret).1 k.st
  have out : ∀ x, A.Layer F U (n+1) x → ∃ y, f x = some y ∧ D.Layer G V (n+1) y ∧
      Tracks F G x y ∧ g y = some x ∧ A.stable x = D.stable y ∧
      ∀ b w, A.raise x = some (b,w) → ∃ c v, A.transfer D f b w = some (c,v) ∧ D.raise y = some (c,v) := by
    intro x h
    cases t : A.stable x with
    | true =>
      have p : A.Layer F U n x := Layer.of_mem (h.mem t)
      obtain ⟨y,m,l',o⟩ := k.seg.out x p
      exact ⟨_,m,l'.next,o,k.ret _ p _ m,t.symm.trans (k.st _ p _ m),k.sq _ p _ m⟩
    | false =>
      obtain ⟨_,_,u⟩ := a.left.total (i.level h).fin
      obtain ⟨y,c,v,m,l',o,bk,h',e,q⟩ := join a i r s z k h t u
      refine ⟨_,m,l',o,bk,h'.symm,?_⟩
      intro b' w' u'
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (u'.symm.trans u))
      exact ⟨_,_,e,q⟩
  refine ⟨⟨?_,?_⟩,?_,?_,?_⟩
  · intro x h
    obtain ⟨y,e,m,o,_⟩ := out x h
    exact ⟨_,e,m,o⟩
  · intro x h x' h' lt y y' u u'
    obtain ⟨_,e,m,_,_,_,sq⟩ := out x h
    obtain ⟨_,e',m',_,_,_,sq'⟩ := out x' h'
    obtain rfl := Option.some.inj (e.symm.trans u)
    obtain rfl := Option.some.inj (e'.symm.trans u')
    obtain ⟨b,w,o⟩ := a.left.total (i.level h).fin
    obtain ⟨b',w',o'⟩ := a.left.total (i.level h').fin
    obtain ⟨c,v,t,p⟩ := sq b w o
    obtain ⟨c',v',t',p'⟩ := sq' b' w' o'
    apply (a.right.compare _ _ (j.level m).fin.1 (j.level m').fin.1 _ _ _ _ p p').mpr
    exact z.lt _ _ _ _ (i.piece a.left h o) (i.piece a.left h' o') _ _ _ _ t t'
      ((a.left.compare _ _ (i.level h).fin.1 (i.level h').fin.1 _ _ _ _ o o').mp lt)
  all_goals
    intro x h y u
    obtain ⟨_,e,_,_,b,t,sq⟩ := out x h
    obtain rfl := Option.some.inj (e.symm.trans u)
    assumption
end R5Z.Cantor.Queries.LiftRun.Hull
