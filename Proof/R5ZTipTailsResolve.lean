import R5ZTipTailsLaw

/-! 以总头实际支撑启动 `resolveTrees`，并将森林支撑还原为 `Face.Core.out` 的原生字典。 -/
namespace R5ZTipTails
open R5Z.Cantor R5Z.Cantor.Queries
open R5ZTipStruct (Tree Pass Scope Law fresh fresh_eq fresh_le resolveTrees forest Calls)
open R5ZHeadWF (yFace bFace)
open R5Z.Cantor.Codec (words forests word_ready forest_ready)
open BTBMS (Forest)
open Weak (Word)
variable {α β : Type} [LinearOrder α] [LinearOrder β]
  {A : Face α} {D : Face β} {N : Names α} {M : Names β}
  {a : R5ZTipStruct.Codec α} {b : R5ZTipStruct.Codec β} {h : α} {z : β}
  {p : Scope α} {q : Scope β} {n : ℕ}

theorem head_width (c : A.Model N) (v : A.Fin h)
    (ha : a.headLeaves = fun x => (A.q.support x).filterMap A.c.index) :
    A.c.width (A.q.support h) = some (fresh (a.headLeaves h)) ∧
      (∀ i, i ∈ a.headLeaves h ↔ A.c.tag i ∈ A.q.support h) ∧
      (∀ k, fresh (a.headLeaves h) ≤ k ↔ ∀ i, A.c.tag i ∈ A.q.support h → i < k) := by
  rw [ha]
  refine ⟨width c.ready.toCorrect v.2,index_mem c.ready.toCorrect v.2,fun k => ?_⟩
  simp only [fresh_le,index_mem c.ready.toCorrect v.2]

omit [LinearOrder β] in
theorem start (c : A.Model N) (v : A.Fin h)
    (ha : a.headLeaves = fun x => (A.q.support x).filterMap A.c.index)
    (b : R5ZTipStruct.Codec β) (f : Pass α β) (n : ℕ) (l : List (Tree α)) :
    (A.c.width (A.q.support h)).bind (fun m => forest a b f m n l) =
      resolveTrees a b f h n l := by
  rw [(head_width c v ha).1]; rfl

theorem startY {h : Word} (v : yFace.Fin h) (a : R5ZTipStruct.Codec Word)
    (b : R5ZTipStruct.Codec Forest) (f : Heads.Forward) (n : ℕ) (l : List (Tree Word)) :
    let u := {a with leaves := fun x => (words.directory [x]).filterMap words.index,
                     headLeaves := fun x => (R5ZZoneYRun.supportLeaves x).filterMap words.index}
    let r : Pass Word Forest := ⟨words.changeSmall forests,f⟩
    (words.resolveWidth (R5ZZoneYRun.names h)).bind (fun m => forest u b r m n l) =
      resolveTrees u b r h n l := by
  intro u r
  exact start (a := u) Heads.weak_model v rfl b r n l

theorem startB {h : Forest} (v : bFace.Fin h) (a : R5ZTipStruct.Codec Forest)
    (b : R5ZTipStruct.Codec Word) (f : Heads.Backward) (n : ℕ) (l : List (Tree Forest)) :
    let u := {a with leaves := fun x => (forests.directory [x]).filterMap forests.index,
                     headLeaves := fun x => (R5ZZoneBTRun.supportLeaves x).filterMap forests.index}
    let r : Pass Forest Word := ⟨forests.changeSmall words,f⟩
    (forests.resolveWidth (R5ZZoneBTRun.values h)).bind (fun m => forest u b r m n l) =
      resolveTrees u b r h n l := by
  intro u r
  exact start (a := u) Heads.ordinary_model v rfl b r n l

theorem head_iff (c : A.Model N) (d : D.Model M) (v : A.Fin h) (w : D.Fin z)
    (ha : a.headLeaves = fun x => (A.q.support x).filterMap A.c.index)
    (hb : b.headLeaves = fun x => (D.q.support x).filterMap D.c.index) :
    (A.q.support h).mapM (A.c.moveSmall D.c) = some (D.q.support z) ↔
      ∀ i, i ∈ a.headLeaves h ↔ i ∈ b.headLeaves z := by
  simp only [move_iff c.ready d.ready v.2 w.2 (c.law.valid _ v.1).order (d.law.valid _ w.1).order,
    (head_width c v ha).2.1,(head_width d w hb).2.1]

/-- 给 `Law.head` 用的局部版本。反向只在本次调用的输出上有义务。 -/
theorem head (c : A.Model N) (d : D.Model M) (v : A.Fin h)
    (ha : a.headLeaves = fun x => (A.q.support x).filterMap A.c.index)
    (hb : b.headLeaves = fun x => (D.q.support x).filterMap D.c.index)
    {f : α → Option β} {g : β → Option α}
    (e : ∃ z, f h = some z ∧ g z = some h ∧ D.real z ∧
      (A.q.support h).mapM (A.c.moveSmall D.c) = some (D.q.support z)) :
    ∃ z, f h = some z ∧ g z = some h ∧ D.Fin z ∧ ∀ i, i ∈ a.headLeaves h ↔ i ∈ b.headLeaves z := by
  obtain ⟨y,k,r,w,m⟩ := e
  have fin : D.Fin y := ⟨w,(move_indices c.ready.toCorrect d.ready.toCorrect v.2 m).1⟩
  exact ⟨_,k,r,fin,(head_iff c d v fin ha hb).mp m⟩

omit [LinearOrder α] in
def Represents (A : Face α) (a : R5ZTipStruct.Codec α) (h : α) (l : List (Tree α)) : Prop :=
  ∀ z, z ∈ A.q.support h ↔ ∃ i ∈ l.flatMap (Tree.support a.leaves), z = A.c.tag i

theorem represents (c : A.Model N) (v : A.real h) {l : List (Tree α)} (r : Represents A a h l)
    (ha : a.headLeaves = fun x => (A.q.support x).filterMap A.c.index) :
    A.Fin h ∧ ∀ i, i ∈ a.headLeaves h ↔ i ∈ l.flatMap (Tree.support a.leaves) := by
  have k : A.Fin h := ⟨v,fun z m => by obtain ⟨i,_,u⟩ := (r z).mp m; exact ⟨i,u⟩⟩
  refine ⟨k,fun i => ?_⟩
  rw [(head_width c k ha).2.1,r]
  simp only [c.ready.toCorrect.tag_inj.eq_iff,exists_eq_right']

/-- 原生入口读写只需分别说明支撑。由运行本身推出目标有限性、双向字典和反算起点。 -/
theorem resolve [SizeOf α] (c : A.Model N) (d : D.Model M)
    (ha : a.headLeaves = fun x => (A.q.support x).filterMap A.c.index)
    (hb : b.headLeaves = fun x => (D.q.support x).filterMap D.c.index)
    {f : α → Option β} {g : β → Option α} {l : List (Tree α)}
    (law : Law a b ⟨A.c.changeSmall D.c,f⟩ ⟨D.c.changeSmall A.c,g⟩ p q (fresh (a.headLeaves h)))
    (v : A.real h) (read : Represents A a h l) (ok : ∀ t ∈ l, p.tree t) (bound : sizeOf l < n) :
    let u : Pass α β := ⟨A.c.changeSmall D.c,f⟩
    let r : Pass β α := ⟨D.c.changeSmall A.c,g⟩
    A.Fin h ∧ ∃ log out, resolveTrees a b u h n l = some (log,out) ∧ Calls p q u r log ∧
    ∀ z, D.real z → Represents D b z out → D.Fin z ∧
      (A.q.support h).mapM (A.c.moveSmall D.c) = some (D.q.support z) ∧
      (D.q.support z).mapM (D.c.moveSmall A.c) = some (A.q.support h) ∧
      a.headLeaves h = b.headLeaves z ∧
      A.c.width (A.q.support h) = D.c.width (D.q.support z) ∧
      resolveTrees b a r z n out = some (log.map Prod.swap,l) := by
  obtain ⟨s,k⟩ := represents c v read ha
  obtain ⟨log,out,e,recall,t⟩ := R5ZTipStruct.resolve_written law ok bound k
  refine ⟨s,log,out,e,recall,?_⟩
  intro z w write
  obtain ⟨y,j⟩ := represents d w write hb
  obtain ⟨same,_,back⟩ := t z j
  have move := (head_iff c d s y ha hb).mpr same
  obtain ⟨_,r,i,m⟩ := move_indices c.ready.toCorrect d.ready.toCorrect s.2 move
  exact ⟨y,move,r,by rw [ha,hb];exact i,m,back⟩

end R5ZTipTails
