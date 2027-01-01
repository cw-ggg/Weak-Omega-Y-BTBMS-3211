import R5ZCantorLiftFrontierRun
/-! At the next two stable heads, compare two independently computed
    candidates. No second call on either new candidate is required. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace R5Z.Cantor.Queries.LiftRun.Frontier
open R5ZTipDepth (Machine limit)
variable {α β : Type} [LinearOrder α] [LinearOrder β]

abbrev Paired (A : LiftRun α) (D : LiftRun β) (F : Face α) (G : Face β)
    (P : Machine α β) (Q : Machine β α) :=
  Pair F G (A.Level F 0) (D.Level G 0) (limit A D P) (limit D A Q)

structure Candidate (A : LiftRun α) (D : LiftRun β) (F : Face α) (G : Face β)
    (P : Machine α β) (U : α → Prop) (x : α) (y : β) : Prop where
  trial : Trial A D P U x y
  real : G.real y
  tracks : Tracks F G x y
  after : ∀ a, U a → ∀ b, limit A D P a = some b → b < y

def Next (A : LiftRun α) (D : LiftRun β) (F : Face α) (G : Face β)
    (P : Machine α β) (Q : Machine β α) :=
  ∀ U V, Paired A D F G P Q U V → ∀ x, First (A.Level F 0) U x →
    ∃ y, Candidate A D F G P U x y

def Cross (A : LiftRun α) (D : LiftRun β) (F : Face α) (G : Face β)
    (P : Machine α β) (Q : Machine β α) :=
  ∀ U V, Paired A D F G P Q U V → ∀ x, First (A.Level F 0) U x →
    ∀ y, First (D.Level G 0) V y → ∀ u v,
      Candidate A D F G P U x v → Candidate D A G F Q V y u →
        (x < u ↔ v < y) ∧ (u < x ↔ y < v)

variable {A : LiftRun α} {D : LiftRun β} {F : Face α} {G : Face β}
  {P : Machine α β} {Q : Machine β α} {N : Names α} {M : Names β}
  {U : α → Prop} {V : β → Prop} {x u : α} {y v : β}

theorem Candidate.image (c : F.c.Correct N) (d : G.c.Correct M)
    (a : Paired A D F G P Q U V) (h : First (A.Level F 0) U x)
    (r : Candidate A D F G P U x v) : Image (D.Level G 0) V v := by
  obtain ⟨fin,s⟩ := level_zero.mp h.live
  have ok := r.trial.sound
  rw [R5ZTipDepth.equation,R5ZTipDepth.step,step,if_pos s,Option.filter_eq_some_iff] at ok
  refine ⟨level_zero.mpr ⟨⟨r.real,(R5ZTipTails.move_indices c d fin.2 r.tracks).1⟩,ok.2⟩,?_⟩
  intro b i
  obtain ⟨z,e,j,_⟩ := a.back.out b i
  exact r.after z j b (a.redo b i z e)

theorem meet (c : F.c.Correct N) (d : G.c.Correct M)
    (a : Paired A D F G P Q U V) (h : First (A.Level F 0) U x) (k : First (D.Level G 0) V y)
    (r : Candidate A D F G P U x v) (s : Candidate D A G F Q V y u)
    (cmp : Cross A D F G P Q) : u = x ∧ v = y := by
  have l := h.le (s.image d c a.flip k)
  have p := k.le (r.image c d a h)
  obtain ⟨t,w⟩ := cmp U V a x h y k u v r s
  exact ⟨le_antisymm (le_of_not_gt (mt t.mp p.not_gt)) l,
    le_antisymm (le_of_not_gt (mt w.mpr l.not_gt)) p⟩
end R5Z.Cantor.Queries.LiftRun.Frontier
