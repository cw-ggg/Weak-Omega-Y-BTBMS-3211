import R5HighUpRows

/-! 同一条旧部游标查询式外读成有界可算图。 -/
set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace R5HighUp
open OmegaY.PTO.Gap Thin Reduct HeadClock BoundedDef HullTriangle Function
open HeadClock.OldDef (Base Obj num)
open HeadClock.OldDef.Hist (cons)
open R5HighAux.Old R5HighEvents
open _root_.OmegaY.PTO.Gap.Thin.Canonical
noncomputable section
variable {B : Base} {K n : ℕ} {z : Obj B} {G : Grid K n B}

def PointAt (p : Tables K (n+6)) (A : History G) (z : Obj B) (cut : G.E → Obj B → Num B.V) :=
  ∀ u : G.E, let i := (ofLex u.val).1; let t := (ofLex u.val).2
    ∀ x j, (p i).eval (earlier A.table i t) (cons (num B j) (cons x (R5HighBody.base t z))) ↔
      cut u x = j

def Point (p : Tables K (n+6)) (A : History G) (z : Obj B) (L : Tariff G) :=
  ∀ u : G.E, let i := (ofLex u.val).1; let t := (ofLex u.val).2
    ∀ x j, (p i).eval (earlier A.table i t) (cons (num B j) (cons x (R5HighBody.base t z))) ↔
      L.point u x = j

variable {T : Obj B → Oracle K (n+6) B} {p : Tables K (n+6)} {L : Tariff G} {A : History G}

theorem PointAt.calculate {cut : G.E → Obj B → Num B.V} (h : PointAt p A z cut) (st : Stored B T) (eq : A.table = T z)
    (D : G.Detectable) : Calc B.H (up {D.events.code} old) (fun y => cut y.1 y.2) := by
  have u : Term {D.events.code} D.events.code := .inl rfl
  let Γ := up (up {D.events.code} (old (V:=B.V))) (nat (V:=B.V))
  let σ := fun (x : Obj B) j (t : Time K B) => cons (num B j) (cons x (R5HighBody.base t z))
  let Q := fun (y : (G.E × Obj B) × Num B.V) (s : Stage K n B) =>
    (p (ofLex s).1).eval (earlier A.table (ofLex s).1 (ofLex s).2) (σ y.1.2 y.2 (ofLex s).2)
  refine (D.via (Γ:=Γ) (e:=fun y => y.1.1) ((u.fst old).fst nat) Q ?_).congr (fun y => h _ _ _)
  intro Y Δ π m i t l
  let v := fun y => σ (π y).1.2 (π y).2 (t y)
  let a := fun j : Fin (K+1) => j.val+2
  have ds (y) : digits B (t y) = v y ∘ a := by
    funext j; simp only [v,σ,a,comp_apply,cons,R5HighBody.base,inputs,dif_pos j.isLt]
  have term (j) : Term Δ (fun y => (v y j).val) := by
    rcases j with _|_|j
    · exact m.term (Term.snd _ _)
    · exact m.term ((Term.snd _ _).fst _)
    change Term Δ (fun y => (inputs (digits B (t y)) z z j).val)
    unfold inputs; split_ifs
    · exact l _
    all_goals exact Term.const _
  obtain ⟨q,r⟩ := removeMask i (p i) a
  refine (q.bounded st (v:=v) (z:=fun _ => z) term (Term.const _)).congr ?_
  intro y
  rw [← eq]
  exact r _ _ _ (ds y)

theorem Point.calculate (h : Point p A z L) (st : Stored B T) (eq : A.table = T z)
    (D : G.Detectable) : Calc B.H (up {D.events.code} old) (fun y => L.point y.1 y.2) :=
  PointAt.calculate (cut:=L.point) h st eq D

end
end R5HighUp
