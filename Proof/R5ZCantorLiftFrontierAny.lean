import R5ZCantorLiftFrontierSilent
/-! A plain successful run can be compared with a run using even tips, under
    the books and graph chosen for the latter. The graph need not be total. -/
set_option autoImplicit false
set_option maxHeartbeats 4500000
namespace R5Z.Cantor.Queries.LiftRun.Frontier.Quiet
open R5ZTipOrder (Book All Local plainScope forestLT Same)
open R5ZTipTails (PlainTree)
open R5ZTipStruct (forest fresh grows)
open R5ZTipDepth (Machine limit)
variable {α β : Type} [LinearOrder α] [LinearOrder β] [SizeOf α] [SizeOf β]
  {A : LiftRun α} {D : LiftRun β} {P : Machine α β}
  {x z : α} {y w : β} {l t : Trees α} {r u : Trees β}
  {f : R5ZTipStruct.Pass α β} {g : R5ZTipStruct.Pass β α}

theorem localize (L : Book α) (R : Book β) (G : α → β → Prop) (m : ℕ)
    (h : f.small = L.C.changeSmall R.C) : Local L R G f (plainScope L) m := by
  have p := R5ZTipOrder.plain L R f.head m
  exact ⟨h,p.tail,p.tree,p.kids,p.fees,p.high,p.atom,by intro _ _ _ a;cases a⟩

theorem Silent.any (e : Silent A D P x y l r) (L : Book α) (R : Book β)
    (G : α → β → Prop) (H : β → α → Prop)
    (a : f.small = L.C.changeSmall R.C) (b : g.small = R.C.changeSmall L.C)
    (same : A.site.c.changeSmall D.site.c = L.C.changeSmall R.C)
    (v : All (PlainTree L.N) l) :
    Moved L R G f l r ∧ Moved R L H g r l ∧ LeavesAgree L.code R.code l r := by
  have j : forest L.code R.code f 0 (P.fuel x l) l = some ([],r) :=
    rebook (f:=⟨A.site.c.changeSmall D.site.c,fun _ => none⟩) (same.trans a.symm) e.2.1
  have i := result L.native.ready R.native.ready a v j
  let k := max (P.fuel x l) (sizeOf l + 1)
  have lt : sizeOf l < k := Nat.lt_of_succ_le (le_max_right _ _)
  obtain ⟨out,s,h,t⟩ := R5ZTipTails.plain_resolve (a:=L.code) (b:=R.code)
    L.native.ready R.native.ready rfl rfl f.head g.head L.zero R.zero v lt
  have q : forest L.code R.code f 0 k l = some ([],out) :=
    rebook (f:=⟨L.C.changeSmall R.C,f.head⟩) a.symm s
  have p := (grows (a:=L.code) (b:=R.code) (f:=f) (m:=0) (le_max_left (P.fuel x l) (sizeOf l + 1))).tree.batch _ _ j
  obtain rfl := (Prod.mk.inj (Option.some.inj (p.symm.trans q))).2
  have rev : forest R.code L.code g 0 k r = some ([],l) :=
    rebook (f:=⟨R.C.changeSmall L.C,g.head⟩) b.symm h
  exact ⟨⟨_,_,_,_,localize L R G 0 a,v,j⟩,⟨_,_,_,_,localize R L H 0 b,i,rev⟩,t⟩

theorem mixed (L : Book α) (R : Book β) {G : α → β → Prop}
    (s : Same (· < ·) (forestLT L.side) x z l t)
    (d : Same (· < ·) (forestLT R.side) y w r u)
    (p : R5ZTipOrder.Preserves (· < ·) (· < ·) G)
    (a : f.small = L.C.changeSmall R.C) (i : Moved L R G f l r)
    {Q : Machine β α} (e : Silent D A Q w z u t)
    (same : D.site.c.changeSmall A.site.c = R.C.changeSmall L.C)
    (v : All (PlainTree R.N) u) : Compared x z y w l t r u := by
  have t' := e.any R L (fun _ _ => False) G (f:=callback D A Q) same a same v
  exact ⟨L,R,G,f,s,d,p,i,t'.2.1⟩
end R5Z.Cantor.Queries.LiftRun.Frontier.Quiet
