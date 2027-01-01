import R5ZCantorLiftFrontierReceipt
/-! Inverse of a successful resolution, including even tips. A separate law on
    all possible target dictionaries is unnecessary. -/
set_option autoImplicit false
set_option maxHeartbeats 4400000
namespace R5Z.Cantor.Queries.LiftRun.Frontier
open R5ZTipOrder (Book All Local)
open R5ZTipStruct (Tip Tree Packet Scope stage forest seq tipStep crossStep changeStep)
variable {α β : Type} [LinearOrder α] [LinearOrder β] [SizeOf α] [SizeOf β]
  {A : Book α} {D : Book β} {G : α → β → Prop} {p : Scope α} {m : ℕ}
  {f : R5ZTipStruct.Pass α β} {g : R5ZTipStruct.Pass β α}

open R5ZFrontTipRoom (code Keys)

theorem undo {ka : Tip α → ℕ} {kd : Tip β → ℕ} (src : Keys D kd) (dst : R5ZTipCompress.Separate ka A.pool)
    (s : R5ZTipOrder.Preserves (· < ·) (· < ·) G) (a : Local A D G f p m)
    (small : g.small = D.C.changeSmall A.C) (head : ∀ x y, G x y → g.head y = some x) (n : ℕ) :
    let u := stage A.code D.code f m n
    let v := stage (code D kd) (code A ka) g m n
    (∀ t, p.tip t → Receipt G u.convertTip v.convertTip (Tip.support A.code.leaves)
      (Tip.support D.code.leaves) t) ∧
    (∀ t, p.tree t → Receipt G u.cross v.cross (Tree.support A.code.leaves)
      (Tree.support D.code.leaves) t) ∧
    (∀ t, p.packet t → Receipt G u.change v.change (Packet.support A.code.leaves)
      (Packet.support D.code.leaves) t) := by
  induction n with
  | zero => refine ⟨?_,?_,?_⟩ <;> intro _ _ _ _ e <;> contradiction
  | succ n ih =>
    let u := stage A.code D.code f m n
    let v := stage (code D kd) (code A ka) g m n
    obtain ⟨tip,tree,packet⟩ := ih
    refine ⟨?_,?_,?_⟩
    · rintro (_|⟨i,c,h⟩|⟨k,x,w⟩) ok log y e
      · change some ([],Tip.dual) = some (log,y) at e
        cases e;exact ⟨rfl,by simp,by simp [Tip.support]⟩
      · obtain ⟨_,_,_,_,b,d,t⟩ := R5ZTipStruct.read_odd (s:=u) (a:=A.code) (b:=D.code)
          (f:=f) (m:=m) e
        cases t
        obtain ⟨b',l,q⟩ := receipts (l:=c) (fun x r => paid (s:=u) (t:=v) (x:=x)
          (packet _ (a.fees ok x r))) b
        obtain ⟨d',r,j⟩ := receipts (l:=h) (fun x i => tree x (a.high ok _ i)) d
        refine ⟨?_,fun x z => (List.mem_append.mp z).elim (l x) (r x),?_⟩
        · change tipStep (code D kd) (code A ka) g m v (.odd i _ _) = _
          simp [tipStep,seq,v,b',d']
        intro i; simp only [Tip.support,← List.flatMap_def,List.mem_append,q i,j i]
      obtain ⟨_,atoms,_,_,_,_,_,b,d,j,o,t⟩ := R5ZTipStruct.read_even (s:=u) (a:=A.code)
        (b:=D.code) (f:=f) (m:=m) e
      cases t
      obtain ⟨left,right,rel,h,pool,adm⟩ := packed s a ok b d j o
      obtain ⟨r,l,q⟩ := receipts (l:=atoms) (fun x i => tip x (a.atom ok x ((left.cover _).mp i))) d
      refine ⟨?_,?_,?_⟩
      · change tipStep (code D kd) (code A ka) g m v (.even k _ _) = _
        have read := (R5ZFrontTipRoom.compress src adm k).trans right.read
        have sep : R5ZTipCompress.Separate ka atoms := fun _ i _ j => dst _ (pool i) _ (pool j)
        have write := (R5ZFrontTipRoom.expand sep pool k m _).trans left.write
        simp [tipStep,seq,code,read,v,r,head _ _ rel,write]
      · intro x z;rcases List.mem_append.mp z with m|m
        · exact l x m
        obtain rfl := List.mem_singleton.mp m;exact rel
      intro i;rw [left.split,right.split,h,q]
    · rintro ⟨t,l⟩ ok log y e
      obtain ⟨_,_,_,_,b,d,j⟩ := R5ZTipStruct.read_cross (s:=u) e
      cases j
      obtain ⟨b',h,q⟩ := tip t (a.tree ok).1 b
      obtain ⟨d',r,o⟩ := packet l (a.tree ok).2 d
      refine ⟨?_,fun x z => (List.mem_append.mp z).elim (h x) (r x),?_⟩
      · change crossStep v (.mk _ _) = _
        simp [crossStep,seq,v,b',d']
      intro i;simp only [Tree.support,List.mem_append,q i,o i]
    rintro ⟨kids,x⟩ ok log y e
    obtain ⟨_,_,_,b,d,j⟩ := R5ZTipStruct.read_change (s:=u) (f:=f) e
    cases j
    obtain ⟨b',r,q⟩ := receipts (l:=kids) (fun t i => tree t (a.kids ok _ i)) b
    obtain ⟨_,d',e',o⟩ := R5ZTipTails.small (p:=p) (a:=A.code) (b:=D.code)
      A.native.ready D.native.ready rfl rfl (fun h => a.tail h) ok
    rw [a.small] at d
    obtain rfl := Option.some.inj (d'.symm.trans d)
    refine ⟨?_,r,?_⟩
    · change changeStep g v (.mk _ _) = _
      simp [changeStep,seq,v,b',small,e']
    intro i;simp only [Packet.support,← List.flatMap_def,List.mem_append,q i,o i]
end R5Z.Cantor.Queries.LiftRun.Frontier
