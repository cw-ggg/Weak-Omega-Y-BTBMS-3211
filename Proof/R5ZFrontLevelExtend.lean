import R5ZFrontLevelJoin

/-! 从一层到下一层，保留目标实际层号及新旧混合严格比较。 -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace R5ZFrontLevel
open R5Z.Cantor R5Z.Cantor.Queries R5Z.Cantor.Queries.LiftRun
open R5ZFrontBound (J Cut PriorCalls Root Fresh)
open Named (Books)
variable {α β : Type} [LinearOrder α] [LinearOrder β]
  {A : LiftRun α} {D : LiftRun β} {F : Face α} {G : Face β}
  {N : Names α} {M : Names β} {S U : α → Prop} {T V : β → Prop}
  {h : Option α} {k : Option β} {f : α → Option β} {g : β → Option α}
  {n : ℕ} {x : α} {y : β} {b : Books α α} {w : List α} {c : Books β β} {v : List β}

variable (a : Bridge A D F G N M S T) (l : Both A D F G h k n f g)
  (past : Earlier A F h n) (cmp : Joint A D F G h n f)
include a l past cmp

variable (root : Roots A D F G M T h k n f) (cut : Cut D G V k)
  (tree : RenameTree D G M T) (bottom : ∀ z, ¬ z < D.site.empty)
  (r : Hull.Recurs A D F f) (s : Hull.Recurs D A G g)
include root cut tree bottom r s

theorem promote (i : Slice A F h (n+1) x) :
    ∃ y, f x = some y ∧ J G k y ∧ Done A D F G (n+1) f g x y := by
  by_cases old : A.Level F n x
  · have z : Slice A F h n x := ⟨i.1,old⟩
    obtain ⟨y,e,j,t⟩ := l.1.seg.out _ z
    exact ⟨_,e,j.1,j.2.next,t,l.1.ret _ z _ e,l.1.st _ z _ e,l.1.sq _ z _ e⟩
  exact join a l past cmp root cut tree bottom r s i old

theorem extend : Hull.Result A D F G (Slice A F h (n+1)) (Slice D G k (n+1)) f g := by
  have out := fun x (i : Slice A F h (n+1) x) => promote a l past cmp root cut tree bottom r s i
  have doneAt : ∀ x, Slice A F h (n+1) x → ∀ y, f x = some y → Done A D F G (n+1) f g x y := by
    intro x i y e
    obtain ⟨_,u,_,j⟩ := out x i
    obtain rfl := Option.some.inj (u.symm.trans e)
    exact j
  refine ⟨⟨?_,?_⟩,fun _ i _ e => (doneAt _ i _ e).back,fun _ i _ e => (doneAt _ i _ e).st,
    fun _ i _ e => (doneAt _ i _ e).square⟩
  · intro x i
    obtain ⟨_,e,j,q⟩ := out x i
    exact ⟨_,e,⟨j,q.target⟩,q.names⟩
  intro x i z j lt y t e u
  by_cases old : A.Level F n x ∧ A.Level F n z
  · exact l.1.seg.lt _ ⟨i.1,old.1⟩ _ ⟨j.1,old.2⟩ lt _ _ e u
  obtain ⟨_,_,m⟩ := a.left.total i.2.fin
  obtain ⟨_,_,m'⟩ := a.left.total j.2.fin
  have left := doneAt _ i _ e
  have right := doneAt _ j _ u
  obtain ⟨_,_,v,o⟩ := left.square _ _ m
  obtain ⟨_,_,v',o'⟩ := right.square _ _ m'
  apply (a.right.compare _ _ left.target.fin.1 right.target.fin.1 _ _ _ _ o o').mpr
  exact cmp _ _ i j (not_and_or.mp old) _ _ _ _ m m' (past _ i _ _ m) (past _ j _ _ m') _ _ _ _ v v'
    ((a.left.compare _ _ i.2.fin.1 j.2.fin.1 _ _ _ _ m m').mp lt)
end R5ZFrontLevel
