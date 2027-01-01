import R5ZCantorLiftFrontierReverse
/-! Callback-free runs need just one outer step. No assumption on the
    machine's rejection behavior or order of its tip numbering is involved. -/
set_option autoImplicit false
set_option maxHeartbeats 3900000
namespace R5Z.Cantor.Queries.LiftRun.Frontier.Quiet
open R5ZTipDepth (Machine inner limit)
open R5ZTipStruct (resolveTrees)
open R5ZTipOrder (Book All)
open R5ZTipTails (PlainTree)
variable {α β : Type} {A : LiftRun α} {D : LiftRun β} {P : Machine α β}
  {x : α} {y : β} {l : Trees α} {r : Trees β}

def Silent (A : LiftRun α) (D : LiftRun β) (P : Machine α β) (x : α) (y : β)
    (l : Trees α) (r : Trees β) :=
  P.read x = some l ∧
  resolveTrees P.src P.dst ⟨A.site.c.changeSmall D.site.c,fun _ => none⟩
    x (P.fuel x l) l = some ([],r) ∧ P.write r = some y ∧ D.stable y = true

theorem Silent.trace (a : Silent A D P x y l r) : Trace A D P x y l r :=
  ⟨a.1,⟨[],rebook (f:=⟨A.site.c.changeSmall D.site.c,fun _ => none⟩) (g:=callback A D P) rfl a.2.1⟩,a.2.2.1,a.2.2.2⟩

theorem Silent.empty (a : Silent A D P x y l r) : inner P x = [] := by
  rw [inner,a.1]
  have e := (R5ZTipDepth.trace P.src P.dst (A.site.c.changeSmall D.site.c)
    (fun _ => none) (fun _ => none) _ _ l).log _ _ a.2.1
  exact e.1.symm

theorem Silent.step (a : Silent A D P x y l r) (s : A.stable x = true) (n : ℕ) :
    R5ZTipDepth.run A D P (n+1) x = some y := by
  have e : R5ZTipDepth.step A D P (R5ZTipDepth.run A D P n) x = some y := by
    rw [R5ZTipDepth.step,LiftRun.step,if_pos s,Option.filter_eq_some_iff]
    refine ⟨?_,a.2.2.2⟩
    exact Option.bind_eq_some_iff.mpr ⟨l,a.1,Option.bind_eq_some_iff.mpr
      ⟨([],r),rebook (f:=⟨A.site.c.changeSmall D.site.c,fun _ => none⟩) rfl a.2.1,a.2.2.1⟩⟩
  exact e

theorem immediate (s : A.stable x = true) :
    R5ZTipDepth.run A D P 1 x = some y ↔ ∃ l r, Silent A D P x y l r := by
  constructor
  · intro e
    have t : R5ZTipDepth.step A D P (fun _ => none) x = some y := e
    obtain ⟨l,log,r,u,v,w,i,_,j⟩ := R5ZTipDepth.stable_log s t
    cases log with
    | nil => exact ⟨l,r,u,v,w,i⟩
    | cons p ps => have q := j p List.mem_cons_self;cases q
  rintro ⟨_,_,a⟩;exact a.step s 0

theorem silent_of_plain [LinearOrder α] [LinearOrder β] [SizeOf α] [SizeOf β]
    (L : Book α) (R : Book β) (same : A.site.c.changeSmall D.site.c = L.C.changeSmall R.C)
    (i : All (PlainTree L.N) l) (e : Trace A D P x y l r) : Silent A D P x y l r := by
  obtain ⟨log,v⟩ := e.move
  have q := exchange L R (limit A D P) (fun _ => none) (f:=callback A D P) same i v
  rw [q.1] at v
  exact ⟨e.read,rebook (f:=callback A D P) rfl v,e.write,e.stable⟩
end R5Z.Cantor.Queries.LiftRun.Frontier.Quiet
