import R5ZFrontLevelMove

/-! 联合册比较同时给出高头的像检验和新旧混合保序。 -/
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

/-- 只比较实际升层所得的两个词，且至少一头是本层新头。 -/
def Joint (A : LiftRun α) (D : LiftRun β) (F : Face α) (G : Face β)
    (h : Option α) (n : ℕ) (f : α → Option β) :=
  ∀ x z, Slice A F h (n+1) x → Slice A F h (n+1) z → (¬ A.Level F n x ∨ ¬ A.Level F n z) →
    ∀ b w b' w', A.raise x = some (b,w) → A.raise z = some (b',w') →
    PriorCalls A F h (A.Level F n) b w → PriorCalls A F h (A.Level F n) b' w' →
    ∀ c v c' v', A.transfer D f b w = some (c,v) → A.transfer D f b' w' = some (c',v') →
    JointLT F b w b' w' → JointLT G c v c' v'

/-- 只需一个合法的高号实现。若 k 为空，无此检验。 -/
def Roots (A : LiftRun α) (D : LiftRun β) (F : Face α) (G : Face β)
    (M : Names β) (T : β → Prop) (h : Option α) (k : Option β) (n : ℕ) (f : α → Option β) :=
  ∀ x, Slice A F h (n+1) x → ¬ A.Level F n x → ∀ b w, A.raise x = some (b,w) →
    PriorCalls A F h (A.Level F n) b w → ∀ c v, A.transfer D f b w = some (c,v) →
    Piece D G M T (Slice D G k n) c v → ∀ y, G.Fin y → D.raise y = some (c,v) →
    ∀ t ∈ k, D.Level G 0 t → ∃ r, Fresh G (c.old ++ G.q.support t) r ∧ Root D G c v r t

def Earlier (A : LiftRun α) (F : Face α) (h : Option α) (n : ℕ) :=
  ∀ x, Slice A F h (n+1) x → ∀ b w, A.raise x = some (b,w) → PriorCalls A F h (A.Level F n) b w

theorem earlier (a : Rules A F N S) (tree : RenameTree A F N S) (bottom : ∀ z, ¬ z < A.site.empty)
    (keep : R5ZTipDescent.Keeps A F) (crown : R5ZTipDepth.Crown A F.Fin)
    (c : Cut A F U h) : Earlier A F h n :=
  fun _ i _ _ e => R5ZFrontBound.prior a tree bottom keep crown c i.1 i.2 e

variable (a : Bridge A D F G N M S T) (l : Both A D F G h k n f g)
  (past : Earlier A F h n) (cmp : Joint A D F G h n f)
include a l past cmp

theorem land (i : Slice A F h (n+1) x) (new : ¬ A.Level F n x) (u : A.raise x = some (b,w))
    (e : A.transfer D f b w = some (c,v)) (q : Piece D G M T (Slice D G k n) c v) :
    D.Lands G.real c v := by
  have r := past _ i _ _ u
  have p := piece a.left i u r
  have old := (a.left.image _ _ p.cover).mp ⟨_,i.2.fin.1,u⟩
  apply (a.right.image _ _ q.cover).mpr
  intro z m
  obtain ⟨t,j,s⟩ := Table.memberRight (Table.map_iff.mp (transfer_iff.mp e).2.1) m
  have t₀ := p.prior _ (.inl j)
  have t₁ : Slice A F h (n+1) t := ⟨t₀.1,t₀.2.next⟩
  obtain ⟨_,_,o,lt⟩ := old _ j
  obtain ⟨_,_,e',o'⟩ := l.1.sq _ t₀ _ s _ _ o
  exact ⟨_,_,o',cmp _ _ t₁ i (.inr new) _ _ _ _ o u (past _ t₁ _ _ o) r _ _ _ _ e' e lt⟩

variable (root : Roots A D F G M T h k n f) (cut : Cut D G V k)
  (tree : RenameTree D G M T) (bottom : ∀ z, ¬ z < D.site.empty)
  (r : Hull.Recurs A D F f) (s : Hull.Recurs D A G g)
include root cut tree bottom r s

theorem join (i : Slice A F h (n+1) x) (new : ¬ A.Level F n x) :
    ∃ y, f x = some y ∧ J G k y ∧ Done A D F G (n+1) f g x y := by
  have neg : A.stable x = false := Bool.eq_false_iff.mpr fun st => new (Level.stable i.2.fin st)
  obtain ⟨b,w,u⟩ := a.left.total i.2.fin
  have prior := past _ i _ _ u
  have p := piece a.left i u prior
  obtain ⟨c,v,e,q,back⟩ := move a l i.2.fin u p
  obtain ⟨y,j,o⟩ := land a l past cmp i new u e q
  obtain ⟨m,t⟩ := tracks a l i.2.fin u p e j o
  have bound : J G k y := by
    refine ⟨m,?_⟩
    intro z hz
    obtain ⟨_,fresh,test⟩ := root _ i new _ _ u prior _ _ e q _ m o _ hz (cut.live hz)
    obtain ⟨fin,st⟩ := level_zero.mp (cut.live hz)
    exact (R5ZFrontBound.bound a.right tree bottom m fin st o fresh).mpr test
  have neg' : D.stable y = false := Bool.eq_false_iff.mpr fun st =>
    fresh_image a l i.2.fin new u bound o back (Level.stable m st)
  have level : D.Level G (n+1) y := level_succ.mpr ⟨m,.inr ⟨_,_,o,fun _ z => (q.prior _ z).2⟩⟩
  refine ⟨_,r.apply i.2.fin neg u e (a.right.lower _ j _ _ o),bound,level,t,
    s.apply m neg' o back (a.left.lower _ i.2.fin.1 _ _ u),neg.trans neg'.symm,?_⟩
  intro b' w' u'
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (u'.symm.trans u))
  exact ⟨_,_,e,o⟩
end R5ZFrontLevel
