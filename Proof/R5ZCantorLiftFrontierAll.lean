import R5ZCantorLiftFrontierStep
/-! Maximality and simultaneous exhaustion of both stable suborders. -/
set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace R5Z.Cantor.Queries.LiftRun.Frontier
open R5ZTipDepth (Machine limit)
variable {α β : Type} [LinearOrder α] [LinearOrder β]
  {A : LiftRun α} {D : LiftRun β} {F : Face α} {G : Face β}
  {P : Machine α β} {Q : Machine β α} {N : Names α} {M : Names β}

abbrev PairedDomain (A : LiftRun α) (D : LiftRun β) (F : Face α) (G : Face β)
    (P : Machine α β) (Q : Machine β α) :=
  Domain F G (A.Level F 0) (D.Level G 0) (limit A D P) (limit D A Q)

theorem well (A : LiftRun α) (wf : WellFounded ((· < ·) : Subtype F.Fin → Subtype F.Fin → Prop)) :
    WellFounded ((· < ·) : Subtype (A.Level F 0) → Subtype (A.Level F 0) → Prop) :=
  (InvImage.wf (fun x : Subtype (A.Level F 0) => (⟨x.val,x.property.fin⟩ : Subtype F.Fin)) wf).mono
    fun _ _ l => l

theorem Cross.flip (a : Cross A D F G P Q) : Cross D A G F Q P := by
  intro V U p y k x h v u s r
  obtain ⟨l,t⟩ := a U V p.flip x h y k u v r s
  exact ⟨t.symm,l.symm⟩

theorem total (c : F.c.Correct N) (d : G.c.Correct M)
    (wf : WellFounded ((· < ·) : Subtype F.Fin → Subtype F.Fin → Prop))
    (wg : WellFounded ((· < ·) : Subtype G.Fin → Subtype G.Fin → Prop))
    (a : Next A D F G P Q) (b : Next D A G F Q P) (cmp : Cross A D F G P Q) :
    PairedDomain A D F G P Q = A.Level F 0 := by
  let U := PairedDomain A D F G P Q
  let V := PairedDomain D A G F Q P
  have t : Paired A D F G P Q U V := maximal
  suffices l : ∀ x, A.Level F 0 x → U x from funext fun x => propext ⟨fun i => t.left.mem i,l x⟩
  by_contra no
  obtain ⟨x,h⟩ := first (well A wf) no
  obtain ⟨v,r⟩ := a U V t x h
  have i := r.image c d t h
  have miss : ¬ (∀ y, D.Level G 0 y → V y) := fun f => i.outside (f v i.live)
  obtain ⟨y,k⟩ := first (well D wg) miss
  obtain ⟨u,s⟩ := b V U t.flip y k
  obtain ⟨rfl,rfl⟩ := meet c d t h k r s cmp
  exact h.fresh ⟨_,_,t.add h k r.trial.sound s.trial.sound r.tracks s.tracks,.inr rfl⟩

theorem terminals (c : F.c.Correct N) (d : G.c.Correct M)
    (wf : WellFounded ((· < ·) : Subtype F.Fin → Subtype F.Fin → Prop))
    (wg : WellFounded ((· < ·) : Subtype G.Fin → Subtype G.Fin → Prop))
    (a : Next A D F G P Q) (b : Next D A G F Q P) (cmp : Cross A D F G P Q) :
    Terminals A D F G (limit A D P) (limit D A Q) := by
  have t : Paired A D F G P Q (PairedDomain A D F G P Q) (PairedDomain D A G F Q P) := maximal
  rw [total c d wf wg a b cmp,total d c wg wf b a cmp.flip] at t
  exact ⟨t.send,t.back,t.undo⟩
end R5Z.Cantor.Queries.LiftRun.Frontier
