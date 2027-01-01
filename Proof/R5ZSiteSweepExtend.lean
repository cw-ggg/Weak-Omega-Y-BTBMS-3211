import R5ZSiteSweepGrow

/-! 任意旧段的递进。只需弱侧上端的升层词仍落在旧段的无叶树上。 -/
set_option autoImplicit false
set_option maxHeartbeats 2800000
namespace R5ZSiteSweep
open R5Z.Cantor R5Z.Cantor.Queries R5Z.Cantor.Queries.Site
open LiftRun (ClosedHead Capped yRun bRun toB toY)
open Weak (Word)
open BTBMS (Forest)
variable {α β : Type} [LinearOrder α] [LinearOrder β]
  {H : α → Prop} {K : β → Prop} {A : LiftRun α}
  {f : α → Option β} {g : β → Option α} {d x : α} {e y : β}

theorem Sends.top (p : Sends (ClosedHead H d) (ClosedHead K e) f g)
    (q : Sends (ClosedHead K e) (ClosedHead H d) g f) (u : H d) (v : K e) : f d = some e := by
  obtain ⟨b,i,j,_⟩ := p.out _ ⟨u,le_rfl⟩
  obtain ⟨a,h,_,t⟩ := q.out _ ⟨v,le_rfl⟩
  rcases h.2.eq_or_lt with rfl|l
  · exact t
  exact (i.2.not_gt (p.lt _ _ h ⟨u,le_rfl⟩ l _ _ t j)).elim

theorem Sends.add (p : Sends (ClosedHead H d) (ClosedHead K e) f g)
    (l : ∀ a, H a → (a < x ↔ a ≤ d)) (v : e < y) (t : K y) (i : f x = some y) (j : g y = some x) :
    Sends (ClosedHead H x) (ClosedHead K y) f g where
  out a u := by
    rcases u.2.eq_or_lt with rfl|b
    · exact ⟨_,⟨t,le_rfl⟩,i,j⟩
    obtain ⟨z,k,w,s⟩ := p.out _ ⟨u.1,(l a u.1).mp b⟩
    exact ⟨_,⟨k.1,k.2.trans v.le⟩,w,s⟩
  lt a b u w r c z m n := by
    have h : ClosedHead H d a := ⟨u.1,(l _ u.1).mp (r.trans_le w.2)⟩
    rcases w.2.eq_or_lt with rfl|o
    · obtain ⟨_,k,s,_⟩ := p.out _ h
      rw [Option.some.inj (m.symm.trans s),Option.some.inj (n.symm.trans i)]
      exact k.2.trans_lt v
    exact p.lt _ _ h ⟨w.1,(l _ w.1).mp o⟩ r _ _ m n

theorem Segment.add (p : Segment A H d) (l : ∀ a, H a → (a < x ↔ a ≤ d))
    (u : H x) (t : A.site.q.support x = [] ∧ A.stable x = false) : Segment A H x := by
  refine ⟨u,fun a v => ?_⟩
  rcases v.2.eq_or_lt with rfl|j
  · exact t
  exact p.clear _ ⟨v.1,(l _ v.1).mp j⟩

theorem sweep_mono {S : α → Prop} (l : d ≤ x) (p : Sweep A H (Dry A (Capped A.site S d)) x) :
    Sweep A H (Dry A (Capped A.site S x)) x := by
  obtain ⟨v,w,j,t,o⟩ := p
  refine ⟨v,w,j,fun z m => ?_,o⟩
  have q := t z m
  exact ⟨⟨q.1.1,fun _ i => (q.1.2 _ i).trans l⟩,q.2⟩

variable {r : Heads.Forward} {s : Heads.Backward} {h : Word} {k : Forest}

structure Ready (r : Heads.Forward) (s : Heads.Backward) (h : Word) (k : Forest) : Prop where
  seed : Seed r s h k
  raised : UY h h

theorem low_dry {d : Word} (u : HY h) (a : LY d) : DY h d := by
  refine ⟨⟨lineY.cut.sub _ a,?_⟩,lineY.free.empty _ a⟩
  obtain ⟨x,v,_⟩ := a
  change ∀ b ∈ Named.heads (yRun.site.tree d), b ≤ h
  rw [v.2];exact List.forall_mem_singleton.mpr (lineY.first _ u)

theorem Stage.ready (a : Stage r s h k) : Ready r s h k := by
  obtain ⟨u,w,j,i⟩ := a.weak
  exact ⟨a.seed,u,w,j,fun _ m => low_dry u (i.1 _ m),i.2⟩

theorem Ready.next (a : Ready r s h k) :
    ∃ x y, Ready r s x y ∧ Step h k x y ∧ UY h x ∧ UB k y := by
  have p := a.seed
  have j := p.out.top p.back p.left.real p.right.real
  have u := freeY p.left
  have t := freeB p.right
  obtain ⟨w,e,i⟩ := a.raised.2
  obtain ⟨v,b,m,_⟩ := p.finite.words i
  obtain ⟨k',z,l⟩ := imageB.make t b
  obtain rfl := Option.some.inj (j.symm.trans (imageY.turn u imageB a.raised z e l m))
  have g : OrderedWord (DY h) (w ++ [[4]]) := by
    refine ⟨List.forall_mem_append.mpr ⟨i.1,List.forall_mem_singleton.mpr (low_dry p.left.real top_least)⟩,
      List.pairwise_append.mpr ⟨i.2,List.pairwise_singleton _ _,?_⟩⟩
    intro d n;exact List.forall_mem_singleton.mpr (min_letter (u.sub _ (i.1 _ n)))
  obtain ⟨x,c,o⟩ := imageY.make u g
  obtain ⟨v',q,f,n⟩ := p.finite.words g
  obtain ⟨y,d,r'⟩ := imageB.make t q
  have j₁ := imageY.turn u imageB c d o r' f
  have j₂ := imageB.turn t imageY d c r' o n
  have same : (w ++ [[4]]).mapM (FE r) = some (v ++ [R5ZRenameBT.least]) := by
    rw [List.mapM_append,m,List.mapM_cons,show FE r [4] = some _ from LiftRun.letterY (LiftRun.leastY r)];rfl
  rw [Option.some.inj (f.symm.trans same)] at r'
  obtain ⟨a₁,a₂⟩ := gap imageY min_letter (fun _ m => u.empty _ (i.1 _ m)) p.left.real c.1 e o
  obtain ⟨b₁,b₂⟩ := gap imageB minB (fun _ m => t.empty _ (b.1 _ m)) p.right.real d.1 l r'
  have P : Seed r s x y :=
    ⟨p.left.add a₂ c.1 (imageY.clear u c),p.right.add b₂ d.1 (imageB.clear t d),
      p.out.add a₂ b₁ d.1 j₁ j₂,p.back.add b₂ a₁ c.1 j₂ j₁⟩
  exact ⟨_,_,⟨P,sweep_mono a₁.le c⟩,⟨a₁,b₁,a₂,b₂⟩,c,d⟩

theorem Ready.infinite (a : Ready r s h k) : ∃ X : ℕ → Word, ∃ Z : ℕ → Forest,
    X 0 = h ∧ Z 0 = k ∧ (∀ n, Ready r s (X n) (Z n)) ∧
    (∀ n, Step (X n) (Z n) (X (n+1)) (Z (n+1)) ∧
      UY (X n) (X (n+1)) ∧ UB (Z n) (Z (n+1))) ∧ StrictMono X ∧ StrictMono Z := by
  let I := {p : Word × Forest // Ready r s p.1 p.2}
  have q (i : I) : ∃ j : I, Step i.val.1 i.val.2 j.val.1 j.val.2 ∧
      UY i.val.1 j.val.1 ∧ UB i.val.2 j.val.2 := by
    obtain ⟨x,y,w,z⟩ := i.property.next
    exact ⟨⟨(x,y),w⟩,z⟩
  obtain ⟨f,l⟩ := Classical.axiomOfChoice q
  let F : ℕ → I := Nat.rec ⟨(h,k),a⟩ (fun _ i => f i)
  exact ⟨fun n => (F n).val.1,fun n => (F n).val.2,rfl,rfl,fun n => (F n).property,
    fun n => l (F n),strictMono_nat_of_lt_succ (fun n => (l (F n)).1.strictY),
    strictMono_nat_of_lt_succ (fun n => (l (F n)).1.strictB)⟩
end R5ZSiteSweep
