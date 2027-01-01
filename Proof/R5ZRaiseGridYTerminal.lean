import R5ZRaiseGridYLast
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace R5ZRaiseGridY
open R5Z R5Z.Cantor R5Z.Cantor.Codec R5ZZoneYRun R5ZYZone R5ZTreeY R5ZRaisedY
open R5Z.Letter hiding Stop
open R5Z.Letter.SupportY (owner)
open R5ZRenameY (Walk)
variable {u v w pre post y z : Word} {ds ys xs : Blocks} {g : Zones} {m : ℕ} {b : Books}

def OnlyLow (g : Zones) := ∀ m ds v, Cell.hole m ds v ∈ g → ds = []

theorem terminal_walk (o : Named.BookOrder words Y b) (t : OnlyLow g) (nz : ds ≠ [])
    (h : Legal true pre (g ++ [.hole m ds v]))
    (f : List.Forall₂ (Paid b) (packets (g ++ [.hole m ds v])) ys)
    (r : Agree pre post (render (g ++ [.hole m ds v]))) :
    ∃ l a y, render (g ++ [.hole m ds v]) = render g ++ (m+2) :: l ∧
      render (clear (g ++ [.hole m ds v]) ys) = render a ++ lowOut m y ∧
      Point y ∧ y ≠ [] ∧ owner (post ++ render a) (m+1) = some m ∧
      Legal false post (a ++ [.keep (m+2)]) ∧
      Walk (fun x z => words.low b.old x = some z) pre (render g ++ [m+2]) (render a ++ [m+2]) := by
  induction g generalizing pre post ys with
  | nil =>
    cases h with
    | hole k own =>
      obtain ⟨_,⟨l,e⟩,_⟩ := k.data
      rw [leading,if_neg nz] at own e
      have eq : render ([] ++ [Cell.hole m ds v]) = (m+2)::l := by
        rw [List.nil_append,render_hole,e];simp [render]
      rw [eq] at r
      have ow := (r _ rfl _ le_rfl).symm.trans own
      cases f with
      | cons p _ =>
        exact ⟨l,[],_,eq,List.append_nil _,p.point,p.2.1,
          by simpa [render] using owner_lower ow (Nat.lt_succ_self m) (by omega),.keep ow (Nat.lt_succ_self _) (.nil _),
          .keep own (by omega) (.done _)⟩
  | cons c g ih =>
    have a : OnlyLow g := fun _ _ _ k => t _ _ _ (.tail _ k)
    rw [List.cons_append] at h f r ⊢
    cases h with
    | @keep _ _ x i own l next =>
      rw [render_keep] at r
      obtain ⟨p,d,y,q,s,k,n,j,h,w⟩ := ih a next f (r.keep _)
      change i+2 < x at l
      refine ⟨p,.keep x :: d,y,by rw [render_keep,render_keep,q];rfl,congrArg (List.cons x) s,
        k,n,by simpa [render_keep] using j,.keep ((r _ rfl _ le_rfl).symm.trans own) (by change i+1 < x;omega) h,
        .keep own (by omega) w⟩
    | @hole _ _ i es x k own stop next =>
      obtain rfl := t _ _ _ List.mem_cons_self
      cases f with
      | @cons _ z _ ys p f =>
        have pair := (p.ordinary o (.inr rfl)).2 rfl (fun e => k.live rfl (by rw [e];rfl))
        obtain ⟨j,eq⟩ := R5ZRenameY.start k.point pair.live i
        have lo := (low_out k.point i).1
        change Agree _ _ (lowOut i x ++ _) at r
        rw [eq,List.cons_append] at r;rw [eq] at lo
        have ow := (r _ rfl _ le_rfl).symm.trans own
        have ag := (show Agree pre post ((i+1)::j) from r).hole lo (low_out p.point i).1 stop
        rw [←eq] at ag
        obtain ⟨l,d,y,q,s,k',n,j',h,w⟩ := ih a next f ag
        rw [q] at stop
        have a₀ : Stop i (render g ++ [m+2]) := by generalize render g = l₀ at stop ⊢;cases l₀ <;> exact stop
        have a₁ : Stop i (render d ++ [m+2]) := by unfold Stop;rw [←w.first];exact a₀
        refine ⟨l,.hole i [] z :: d,y,?_,?_,k',n,?_,?_,?_⟩
        · rw [render_hole,render_hole,q,List.append_assoc]
        · change lowOut i z ++ render (clear _ ys) = (lowOut i z ++ render d) ++ _
          rw [s,List.append_assoc]
        · rw [render_hole,←List.append_assoc];exact j'
        · apply Legal.hole (m:=i) ⟨by simp [Pieces],fun _ => rfl,p.point,fun _ => mt (empty_iff p.point i).mp p.2.1⟩ ow _ h
          rw [render_append];exact a₁
        rw [render_hole,render_hole,List.append_assoc,List.append_assoc];exact .hole pair own a₀ a₁ w

/-- 仅最后一个包可含孩子，允许此前已有任意多普通片。 -/
def LastPacket (w : Word) := ∃ g m ds v, atHead true w = R5ZZoneYRun.front (g ++ [.hole m ds v]) ∧
    OnlyLow g ∧ ds ≠ []

theorem terminal_internal (a : Stage w u v ys xs) (e : LastPacket w) : Internal (4 :: u) := by
  obtain ⟨g,m,ds,x,q,k,n⟩ := e
  obtain ⟨o,p⟩ := paid a.head.1 a.price (R5ZRaisedY.positive a.head.1 a.read).2
  obtain ⟨z,f,h,b⟩ := actual a.head.1 true
  have j : z = g ++ [.hole m ds x] := by simpa [R5ZZoneYRun.front] using f.symm.trans q
  subst z
  rw [q] at p
  obtain ⟨l,r,y,src,tgt,pt,nz,ow,legal,walk⟩ := terminal_walk o k n h p (post:=[1,2,4]) (fun _ _ _ _ => rfl)
  have y₀ := a.body;rw [lifted,q] at y₀
  have eq : u = render r ++ lowOut m y := (List.append_cancel_left (as:=anchor) y₀.symm).trans tgt
  have hi := stage_high a;rw [eq,above_append] at hi
  have m₀ : 7 ≤ m := by
    obtain ⟨_,d⟩ := R5ZRenameY.start pt nz m
    have u : 6 < m+1 := hi.2 _ (by rw [d];simp)
    rcases List.mem_append.mp (List.mem_reverse.mp (List.mem_of_find?_eq_some ow)) with i|i
    · simp at i;omega
    exact hi.1 _ i
  have old := a.head.1;rw [b,src] at old
  have sh : Double (4 :: (render g ++ [m+2])) := by
    obtain ⟨_,j,v⟩ := old.1
    rw [←(List.cons.inj j).2,List.forall_mem_append] at v
    exact ⟨_,rfl,above_append.mpr ⟨v.1,by simp [Above];omega⟩⟩
  have early := internal_prefix (t:=l) (by rw [List.cons_append,List.append_assoc];exact old) sh
  have e₀ : render (r ++ [.keep (m+2)]) = render r ++ [m+2] := by rw [render_append];rfl
  have z := prepared_legal legal (by rw [e₀,above_append];exact ⟨fun _ i => (by decide : 4 < 6).trans (hi.1 _ i),by simp [Above];omega⟩)
  rw [e₀] at z
  have fin := R5ZRenameYFull.walk_internal (low_order o) (.keep (m:=2) rfl (by decide) walk) early z
  rw [eq];exact terminal_low fin m₀ pt nz ow (eq ▸ charged_prepared a)
end R5ZRaiseGridY
