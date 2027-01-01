import R5ZFrontAcrossWord

/-! 两个真正升层词的共同册。目标侧只须有传送结果。 -/
namespace R5ZFrontAcross
open R5Z.Cantor R5Z.Cantor.Queries R5Z.Cantor.Queries.LiftRun
open R5ZFrontBound (Cut PriorCalls Occurs prior union_left union_right)
open R5ZLiftAcrossOrder (ordered included)
open Named (Books)
set_option maxHeartbeats 2200000
variable {α β : Type} [LinearOrder α] [LinearOrder β]
  {A : LiftRun α} {D : LiftRun β} {F : Face α} {G : Face β}
  {N : Names α} {M : Names β} {S U : α → Prop} {T Q : β → Prop} {f : α → Option β}
  {b c : Books α α} {e a : Books β β} {w v : List α} {u t : List β}
  {h : Option α} {n : ℕ} {x z : α}

/-- 本侧的原生规则和截点，含严格初段内的调用下降所需事实。 -/
structure Source (A : LiftRun α) (F : Face α) (N : Names α) (S U : α → Prop)
    (h : Option α) : Prop extends Rules A F N S where
  tree : RenameTree A F N S
  bottom : ∀ z, ¬ z < A.site.empty
  keep : R5ZTipDescent.Keeps A F
  crown : R5ZTipDepth.Crown A F.Fin
  wf : WellFounded ((· < ·) : Subtype F.Fin → Subtype F.Fin → Prop)
  cut : Cut A F U h

variable (s : Source A F N S U h)
include s

theorem Source.calls (l : Slice A F h (n+1) x) (i : A.raise x = some (b,w)) :
    PriorCalls A F h (A.Level F n) b w :=
  prior s.toRules s.tree s.bottom s.keep s.crown s.cut l.1 l.2 i

theorem Source.localPiece (l : Slice A F h (n+1) x) (i : A.raise x = some (b,w)) :
    Piece A F N S (Slice A F h n) b w :=
  ⟨s.cover _ l.2.fin.1 _ _ i,(s.piece l.2 i).low,(s.calls l i).raw⟩

variable (right : RenameTree D G M T) (m : Local A D F G N M S T (Slice A F h n) Q f)
include right m

/-- 目标侧两词重标后，每一个树内实头都在 Q。未要求任一目标词有许可反解。 -/
theorem joint (l : Slice A F h (n+1) x) (r : Slice A F h (n+1) z)
    (lx : A.raise x = some (b,w)) (rz : A.raise z = some (c,v))
    (i : A.transfer D f b w = some (e,u)) (j : A.transfer D f c v = some (a,t))
    (lt : JointLT F b w c v) :
    ∃ u' t', u.mapM (G.rename (reprice G e (unionBook e a))) = some u' ∧
      t.mapM (G.rename (reprice G a (unionBook e a))) = some t' ∧ u' < t' ∧
      (∀ y, Occurs D u' y → Q y) ∧ ∀ y, Occurs D t' y → Q y := by
  have p := s.localPiece l lx
  have q := s.localPiece r rz
  obtain ⟨old,high⟩ := m.union_map p q i j
  obtain ⟨_,_,g,k,ord⟩ := lt
  obtain ⟨⟨x',o,d⟩,left⟩ := m.word s.tree right p i old high
    (ordered _) (ordered _) (ordered _) (ordered _)
    (included _ _).1 (included _ _).1 (included _ _).1 (included _ _).1
    (fun _ mem _ run => union_left s.toRules s.wf p.cover p.low (s.calls l lx) q.low mem run) g
  obtain ⟨⟨y',o',d'⟩,rest⟩ := m.word s.tree right q j old high
    (ordered _) (ordered _) (ordered _) (ordered _)
    (included _ _).2 (included _ _).2 (included _ _).2 (included _ _).2
    (fun _ mem _ run => union_right s.toRules s.wf q.cover q.low (s.calls r rz) p.low mem run) k
  exact ⟨x',y',o,o',strict_list ord d d' (fun _ a' _ b' u' _ _ =>
    m.finite_lt (left _ a') (rest _ b') u'),m.target_word left d,m.target_word rest d'⟩

theorem across (l : Slice A F h (n+1) x) (r : Slice A F h (n+1) z)
    (lx : A.raise x = some (b,w)) (rz : A.raise z = some (c,v))
    (i : A.transfer D f b w = some (e,u)) (j : A.transfer D f c v = some (a,t))
    (lt : JointLT F b w c v) : JointLT G e u a t := by
  obtain ⟨_,_,o,p,q,_⟩ := joint s right m l r lx rz i j lt
  exact ⟨_,_,o,p,q⟩
end R5ZFrontAcross
