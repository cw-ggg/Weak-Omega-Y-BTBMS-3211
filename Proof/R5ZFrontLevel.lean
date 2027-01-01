import R5ZCantorLiftHullRun
import R5ZFrontBoundInduct
import R5ZFrontNamesNative

/-! §11.5 (11.8). 原号严格初段与真实层数的交。 -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace R5ZFrontLevel
open R5Z.Cantor R5Z.Cantor.Queries R5Z.Cantor.Queries.LiftRun
open R5ZFrontBound (Cut J)
variable {α β : Type} [LinearOrder α] [LinearOrder β]
  {A : LiftRun α} {D : LiftRun β} {F : Face α} {G : Face β}
  {N : Names α} {M : Names β} {S U : α → Prop} {T V : β → Prop}
  {h : Option α} {k : Option β} {f : α → Option β} {g : β → Option α}
  {n : ℕ} {x u : α}

abbrev Slice (A : LiftRun α) (F : Face α) (h : Option α) (n : ℕ) (x : α) :=
  J F h x ∧ A.Level F n x

abbrev Both (A : LiftRun α) (D : LiftRun β) (F : Face α) (G : Face β)
    (h : Option α) (k : Option β) (n : ℕ) (f : α → Option β) (g : β → Option α) :=
  Hull.Result A D F G (Slice A F h n) (Slice D G k n) f g ∧
  Hull.Result D A G F (Slice D G k n) (Slice A F h n) g f

theorem initial : Frontier.Initial (A.Level F n) (Slice A F h n) :=
  ⟨fun i => i.2,fun i j lt => ⟨⟨j.fin,fun _ m => lt_trans lt (i.1.2 _ m)⟩,j⟩⟩

theorem zero (i : Frontier.Initial (A.Level F 0) U) (c : Cut A F U h) :
    Slice A F h 0 = U := by
  funext z
  apply propext
  refine ⟨fun p => c.previous p.1 (level_zero.mp p.2).2,fun p => ⟨⟨(i.mem p).fin,?_⟩,i.mem p⟩⟩
  intro y m
  change h = some y at m
  subst h
  exact (show Frontier.First (A.Level F 0) U y from c).above i p

/-- 反向只给母序回填，不对严格初段应用换名封闭性。 -/
theorem level_dense (a : Rules A F N S) (v : F.Fin x) (e : F.dense x = some u) :
    A.Level F n x ↔ A.Level F n u := by
  obtain ⟨u₀,r,j,m⟩ := R5ZHeadNatural.lower a.model v
  have eq := Option.some.inj (r.symm.trans e)
  subst u₀
  have i := Reletter.indexed a.model.ready.toCorrect (a.model.law.valid _ v.1)
  have l : On N N (F.c.high (F.q.support x)) (F.q.support u) :=
    i.after m (.identical (a.model.law.valid _ v.1).fixed)
      (fun _ t => Reletter.restore a.model.ready.toCorrect t)
  have back : (F.dense x).bind (F.rename (F.c.high (F.q.support x))) = some x :=
    a.model.law.expand a.model.ready.toCorrect v.1
  rw [e,Option.bind_some] at back
  exact ⟨fun p => a.inv n _ p _ i _ e j,fun p => a.inv n _ p _ l _ back v⟩

theorem pair (p : Both A D F G h k n f g) :
    Frontier.Pair F G (A.Level F n) (D.Level G n) f g (Slice A F h n) (Slice D G k n) :=
  ⟨initial,initial,p.1.seg,p.2.seg,p.1.ret,p.2.ret⟩

theorem natural (a : Rules A F N S) (d : Rules D G M T)
    (wf : WellFounded ((· < ·) : Subtype F.Fin → Subtype F.Fin → Prop))
    (wg : WellFounded ((· < ·) : Subtype G.Fin → Subtype G.Fin → Prop))
    (p : Frontier.Pair F G (A.Level F n) (D.Level G n) f g U V) :
    NaturalOn F N G M U f ∧ NaturalOn G M F N V g :=
  R5ZFrontNames.both a.model d.model wf wg (fun i => i.fin) (fun i => i.fin)
    (level_dense a) (level_dense d) p

theorem anchor (a : Bridge A D F G N M S T)
    (p : Frontier.Pair F G (A.Level F 0) (D.Level G 0) f g U V)
    (l : NaturalOn F N G M U f) : Hull.Result A D F G U V f g := by
  refine ⟨p.send,p.undo,?_,?_⟩
  · intro x i y e
    exact (level_zero.mp (p.left.mem i)).2.trans
      (level_zero.mp (p.right.mem (p.send.result i e).1)).2.symm
  intro x i y e b w u
  obtain ⟨j,t⟩ := p.send.result i e
  obtain ⟨_,m,r,r'⟩ := a.left.point_info (p.left.mem i)
  obtain ⟨_,m',s,s'⟩ := a.right.point_info (p.right.mem j)
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (u.symm.trans r))
  have v := l.dense _ i _ e
  rw [m,m',Option.bind_some] at v
  refine ⟨_,_,transfer_iff.mpr ⟨?_,rfl,?_⟩,s⟩
  · rw [a.left.codec,a.right.codec];exact t
  simp only [List.mapM_cons,List.mapM_nil,a.left.finite a.right a.empty r'.fin.1 s'.fin.1 v];rfl

theorem base (a : Bridge A D F G N M S T) (d : Bridge D A G F M N T S)
    (wf : WellFounded ((· < ·) : Subtype F.Fin → Subtype F.Fin → Prop))
    (wg : WellFounded ((· < ·) : Subtype G.Fin → Subtype G.Fin → Prop))
    (p : Frontier.Pair F G (A.Level F 0) (D.Level G 0) f g U V)
    (c : Cut A F U h) (t : Cut D G V k) : Both A D F G h k 0 f g := by
  obtain ⟨i,j⟩ := natural a.left a.right wf wg p
  unfold Both
  rw [zero p.left c,zero p.right t]
  exact ⟨anchor a p i,anchor d p.flip j⟩
end R5ZFrontLevel
