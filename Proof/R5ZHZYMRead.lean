import R5ZHZYMMatch
/-! 用两张布局各自的戳界定步进关系。 -/
set_option autoImplicit false
set_option maxHeartbeats 4500000
namespace R5ZHZYM
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open BoundedDef HullTriangle HeadClock R5WDescent R5WRegister R5WFreeze R5WModelReview
open _root_.OmegaY.PTO.Gap.Thin.Canonical
open R5ZHZYFront R5ZHZYScan R5ZHZYScan.Times R5ZHZYCover.Price.Shape
noncomputable section
variable {U : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  {m b n a : ℕ} {B C : R5WChart.Rows H} {c : B.Occ → Block m b (O H)}
  {d : C.Occ → Block n a (O H)} {e t : Cut c} {f u : Cut d}
variable {E Y : Type} [LinearOrder E] {Γ : Set (Y → U)} {F : Events V E}

theorem adj_def {g j : Y → E} (p : Term Γ (F.code ∘ g)) (q : Term Γ (F.code ∘ j)) :
    Def V Γ (fun y => Adjacent (g y) (j y)) := by
  have l := (F.le (g := j) (h := g) q p).neg.congr fun _ => not_le
  have t := (F.le (g := j ∘ Prod.fst) (h := Prod.snd) (q.fst F.code) (Term.snd _ _)).neg.congr fun _ => not_le
  exact l.and ((t.imp (F.le (g := Prod.snd) (h := g ∘ Prod.fst) (Term.snd _ _) (p.fst _))).all F.cover)

variable (L : Layout c) (J : Layout d) {g : Y → Cut c} {j : Y → Cut d}
  {x : Y → Old V} {i : Y → Num V}

theorem due_def (v : Term Γ (old ∘ x)) (w : Term Γ (nat ∘ i)) (p : Term Γ (L.events.code ∘ g)) :
    letI := numOrder H
    Def V Γ (fun y => i y < B.clear (x y) ∧ bareDue c (i y) = g y) := by
  letI := numOrder H
  have s : Def V Γ (fun y => i y < B.len (x y) ∧ due c (x y) (i y) = g y) := by
    apply L.graph.comp (fun y => ((x y,i y),g y))
    rintro _ (rfl|⟨⟨_,rfl|⟨⟨t,h⟩,rfl⟩⟩,rfl⟩)
    · exact p
    · exact w
    obtain rfl : t = old := h
    exact v
  have r := (Eval.number H (a := i) w).num_lt (B.counts.comp x (by rintro _ rfl; exact v))
  exact (r.and s).congr fun y => and_congr_right fun b => by
    rw [early_due c b,and_iff_right (b.trans_le (B.le _))]

theorem spent_def (p : Term Γ (L.events.code ∘ g)) : Def V Γ (fun y => Spent c (g y)) := by
  letI := numOrder H
  let F := L.events
  let Δ := up (up Γ (old (V := V))) (nat (V := V))
  have q := due_def L (Γ := up Δ F.code) (g := Prod.snd) (x := fun z => z.1.1.2)
    (i := fun z => z.1.2) (((Term.snd _ _).fst _).fst _) ((Term.snd _ _).fst _) (Term.snd _ _)
  have t := F.le (g := Prod.snd) (h := fun z => g z.1.1.1) (Term.snd Δ F.code) (((p.fst _).fst _).fst _)
  refine ((((q.imp t).all F.cover).all (numbers H)).all (olds H)).congr ?_
  intro y
  exact ⟨fun s x i k => s x i _ ⟨k,rfl⟩,fun s x i _ ⟨k,eq⟩ => eq ▸ s x i k⟩

theorem first_def (p : Term Γ (L.events.code ∘ g)) : Def V Γ (fun y => g y = first c) :=
  (L.events.le (g := g) (h := fun _ => first c) p (Term.const _)).congr fun _ =>
    ⟨fun t => le_antisymm t (bottom ..),Eq.le⟩

theorem before_def (p : Term Γ (L.events.code ∘ g)) : Def V Γ (fun y => g y < middle c) :=
  (L.events.le (h := g) (g := fun _ => middle c) (Term.const _) p).neg.congr fun _ => not_le

theorem position_def (adj : Bool) (v : Term Γ (old ∘ x)) (w : Term Γ (nat ∘ i))
    (p : Term Γ (L.events.code ∘ g)) : letI := numOrder H
    Def V Γ (fun y => i y < B.clear (x y) ∧ if adj then Adjacent (g y) (bareDue c (i y))
      else g y = bareDue c (i y)) := by
  letI := numOrder H
  cases adj
  · exact (due_def L (x:=x) (i:=i) (g:=g) v w p).congr fun _ => and_congr Iff.rfl eq_comm
  have u := due_def L (x:=x ∘ Prod.fst) (i:=i ∘ Prod.fst) (g:=Prod.snd)
    (v.fst _) (w.fst _) (Term.snd Γ L.events.code)
  have a := adj_def (F:=L.events) (g:=g ∘ Prod.fst) (j:=Prod.snd) (p.fst _) (Term.snd _ _)
  exact ((u.and a).ex L.events.cover).congr fun _ =>
    ⟨fun ⟨_,⟨h,e⟩,k⟩ => ⟨h,e.symm ▸ k⟩,fun ⟨h,k⟩ => ⟨_,⟨h,rfl⟩,k⟩⟩

theorem link_def (same : B.clear = C.clear) (p : Term Γ (L.events.code ∘ g))
    (q : Term Γ (J.events.code ∘ j)) : Def V Γ (fun y => Linked c d (g y) (j y)) := by
  letI := numOrder H
  have mode (adj : Bool) := (position_def L (Γ:=up (up Γ (old (V:=V))) nat) adj
    (x:=fun z => z.1.2) (i:=Prod.snd) (g:=fun z => g z.1.1)
    ((Term.snd _ _).fst _) (Term.snd _ _) ((p.fst _).fst _)).and
    (position_def J adj (x:=fun z => z.1.2) (i:=Prod.snd) (g:=fun z => j z.1.1)
      ((Term.snd _ _).fst _) (Term.snd _ _) ((q.fst _).fst _))
  refine ((first_def L (g:=g) p).and (first_def J (g:=j) q)).or
    (((spent_def L (g:=g) p).and (spent_def J (g:=j) q)).or ?_)
  apply ((((mode false).or (mode true)).ex (numbers H)).ex (olds H)).congr
  intro y
  refine exists_congr fun x => exists_congr fun i => ?_
  simp only [same,Bool.false_eq_true,if_false,if_true]
  tauto

end
end R5ZHZYM
