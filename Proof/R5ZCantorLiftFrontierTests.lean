import R5ZCantorLiftFrontierExact
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace R5Z.Cantor.Queries.LiftRun.Frontier
open R5ZTipDepth (Machine limit Lift Crown)
open R5ZTipDescent (Keeps)
variable {α β : Type} [LinearOrder α] [LinearOrder β]
  {A : LiftRun α} {D : LiftRun β} {F : Face α} {G : Face β}
  {P : Machine α β} {Q : Machine β α} {N : Names α} {M : Names β}

theorem next (a : Lift A D F.Fin) (k : Keeps A F) (o : Crown A F.Fin)
    (e : R5ZTipDescent.Initial A F P)
    (t : Segment F G (A.Level F 0) (D.Level G 0) (limit A D P)) : Next A D F G P Q := by
  intro U V p x h
  obtain ⟨y,r,b,s⟩ := t.out x h.live
  obtain ⟨i,l⟩ := level_zero.mp h.live
  refine ⟨y,(trial_iff a k o h (e x i l)).mpr r,b.fin.1,s,?_⟩
  intro u j v g
  exact t.lt u (p.left.mem j) x h.live (h.above p.left j) _ _ g r

theorem cross (t : Terminals A D F G (limit A D P) (limit D A Q)) : Cross A D F G P Q := by
  intro U V p x h y k u v r s
  have f := r.trial.sound
  have g := s.trial.sound
  have j := (t.left.result h.live f).1
  have rev := t.back _ h.live _ f
  have ord : ∀ w z b d,
      limit D A Q b = some w → limit D A Q d = some z → D.Level G 0 b → D.Level G 0 d →
      (w < z ↔ b < d) := by
    intro w z b d q m c a
    refine ⟨fun l => ?_,fun l => t.right.lt b c d a l _ _ q m⟩
    rcases lt_trichotomy b d with g|g|g
    · exact g
    · subst d; exact False.elim (l.ne (Option.some.inj (q.symm.trans m)))
    exact False.elim (lt_asymm l (t.right.lt d a b c g _ _ m q))
  exact ⟨ord x u v y rev g j k.live,ord u x y v g rev k.live j⟩

structure Steps (A : LiftRun α) (D : LiftRun β) (F : Face α) (G : Face β)
    (P : Machine α β) (Q : Machine β α) : Prop where
  left : Next A D F G P Q
  right : Next D A G F Q P
  compare : Cross A D F G P Q

theorem Steps.tests (h : Steps A D F G P Q) (c : F.c.Correct N) (d : G.c.Correct M)
    (wf : WellFounded ((· < ·) : Subtype F.Fin → Subtype F.Fin → Prop))
    (wg : WellFounded ((· < ·) : Subtype G.Fin → Subtype G.Fin → Prop)) :
    Terminals A D F G (limit A D P) (limit D A Q) :=
  terminals c d wf wg h.left h.right h.compare

theorem steps_iff (a : Lift A D F.Fin) (b : Lift D A G.Fin) (k : Keeps A F) (l : Keeps D G)
    (o : Crown A F.Fin) (r : Crown D G.Fin)
    (e : R5ZTipDescent.Initial A F P) (s : R5ZTipDescent.Initial D G Q)
    (c : F.c.Correct N) (d : G.c.Correct M)
    (wf : WellFounded ((· < ·) : Subtype F.Fin → Subtype F.Fin → Prop))
    (wg : WellFounded ((· < ·) : Subtype G.Fin → Subtype G.Fin → Prop)) :
    Steps A D F G P Q ↔ Terminals A D F G (limit A D P) (limit D A Q) :=
  ⟨fun h => h.tests c d wf wg,fun t => ⟨next a k o e t.left,next b l r s t.right,cross t⟩⟩
end R5Z.Cantor.Queries.LiftRun.Frontier
