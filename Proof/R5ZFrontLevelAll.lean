import R5ZFrontLevelExtend

/-! (11.8) 双向逐层归纳与全体严格初段的并。 -/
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

/-- 前层结论及其自然性均可供两个局部检验使用。 -/
def Tests (A : LiftRun α) (D : LiftRun β) (F : Face α) (G : Face β)
    (N : Names α) (M : Names β) (T : β → Prop) (h : Option α) (k : Option β)
    (f : α → Option β) (g : β → Option α) (n : ℕ) :=
  Both A D F G h k n f g → NaturalOn F N G M (Slice A F h n) f →
    NaturalOn G M F N (Slice D G k n) g →
    Joint A D F G h n f ∧ Roots A D F G M T h k n f

theorem roots_none : Roots A D F G M T h none n f := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ impossible
  contradiction

theorem exhausted : Tests A D F G N M T h none f g n ↔
    (Both A D F G h none n f g → NaturalOn F N G M (Slice A F h n) f →
      NaturalOn G M F N (Slice D G none n) g → Joint A D F G h n f) :=
  ⟨fun test p l r => (test p l r).1,fun joint p l r => ⟨joint p l r,roots_none⟩⟩

section
variable (a : Bridge A D F G N M S T) (d : Bridge D A G F M N T S)
  (wf : WellFounded ((· < ·) : Subtype F.Fin → Subtype F.Fin → Prop))
  (wg : WellFounded ((· < ·) : Subtype G.Fin → Subtype G.Fin → Prop))
  (tree : RenameTree A F N S) (tree' : RenameTree D G M T)
  (bot : ∀ z, ¬ z < A.site.empty) (bot' : ∀ z, ¬ z < D.site.empty)
  (keep : R5ZTipDescent.Keeps A F) (keep' : R5ZTipDescent.Keeps D G)
  (crown : R5ZTipDepth.Crown A F.Fin) (crown' : R5ZTipDepth.Crown D G.Fin)
  (r : Hull.Recurs A D F f) (s : Hull.Recurs D A G g)
  (c₁ : Cut A F U h) (c₂ : Cut D G V k)
include a d wf wg tree tree' bot bot' keep keep' crown crown' r s c₁ c₂

theorem next (left : Tests A D F G N M T h k f g n) (right : Tests D A G F M N S k h g f n)
    (p : Both A D F G h k n f g) : Both A D F G h k (n+1) f g := by
  obtain ⟨i,j⟩ := natural a.left a.right wf wg (pair p)
  obtain ⟨m,o⟩ := left p i j
  obtain ⟨m',o'⟩ := right p.symm j i
  exact ⟨extend a p (earlier a.left tree bot keep crown c₁) m o c₂ tree' bot' r s,
    extend d p.symm (earlier d.left tree' bot' keep' crown' c₂) m' o' c₁ tree bot s r⟩

theorem layers (p : Frontier.Pair F G (A.Level F 0) (D.Level G 0) f g U V)
    (left : ∀ n, Tests A D F G N M T h k f g n) (right : ∀ n, Tests D A G F M N S k h g f n)
    (n : ℕ) : Both A D F G h k n f g := by
  induction n with
  | zero => exact base a d wf wg p c₁ c₂
  | succ n ih =>
    exact next a d wf wg tree tree' bot bot' keep keep' crown crown' r s c₁ c₂
      (left n) (right n) ih
end

theorem at_level (a : Rules A F N S) (i : J F h x) : ∃ n, Slice A F h n x := by
  obtain ⟨n,l⟩ := (a.declines.levels x).mp i.1
  exact ⟨_,i,l⟩

theorem union (a : Rules A F N S) (p : ∀ n, Both A D F G h k n f g) :
    Hull.Result A D F G (J F h) (J G k) f g := by
  refine ⟨⟨?_,?_⟩,?_,?_,?_⟩
  · intro x i
    obtain ⟨n,l⟩ := at_level a i
    obtain ⟨_,e,j,t⟩ := (p n).1.seg.out _ l
    exact ⟨_,e,j.1,t⟩
  · intro x i z j
    obtain ⟨n,l⟩ := at_level a i
    obtain ⟨m,t⟩ := at_level a j
    exact (p (max n m)).1.seg.lt _ ⟨i,l.2.up (le_max_left _ _)⟩ _ ⟨j,t.2.up (le_max_right _ _)⟩
  all_goals
    intro x i
    obtain ⟨n,l⟩ := at_level a i
    first | exact (p n).1.ret _ l | exact (p n).1.st _ l | exact (p n).1.sq _ l

/-- 任一已配输入和它的像具有完全相同的层成员资格。 -/
theorem level_iff (a : Rules A F N S) (p : ∀ n, Both A D F G h k n f g)
    (i : J F h x) (e : f x = some y) : A.Level F n x ↔ D.Level G n y := by
  refine ⟨fun m => ((p n).1.seg.result ⟨i,m⟩ e).1.2,?_⟩
  intro m
  have z := union a p
  exact ((p n).2.seg.result ⟨(z.seg.result i e).1,m⟩ (z.ret _ i _ e)).1.2

theorem initial_j : Frontier.Initial F.Fin (J F h) :=
  ⟨fun i => i.1,fun i j lt => ⟨j,fun _ m => lt_trans lt (i.2 _ m)⟩⟩

theorem all (a : Rules A F N S) (d : Rules D G M T)
    (wf : WellFounded ((· < ·) : Subtype F.Fin → Subtype F.Fin → Prop))
    (wg : WellFounded ((· < ·) : Subtype G.Fin → Subtype G.Fin → Prop))
    (p : ∀ n, Both A D F G h k n f g) :
    Frontier.Pair F G F.Fin G.Fin f g (J F h) (J G k) ∧
    Hull.Result A D F G (J F h) (J G k) f g ∧ Hull.Result D A G F (J G k) (J F h) g f ∧
    NaturalOn F N G M (J F h) f ∧ NaturalOn G M F N (J G k) g := by
  have i := union a p
  have j := union d (fun n => (p n).symm)
  have q : Frontier.Pair F G F.Fin G.Fin f g (J F h) (J G k) :=
    ⟨initial_j,initial_j,i.seg,j.seg,i.ret,j.ret⟩
  exact ⟨q,i,j,R5ZFrontNames.heads a.model d.model wf wg q⟩
end R5ZFrontLevel
