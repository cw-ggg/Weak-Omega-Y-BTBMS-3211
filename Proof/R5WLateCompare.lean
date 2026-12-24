import R5WLateRead
set_option autoImplicit false
set_option maxHeartbeats 300000
namespace R5WLate
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open BoundedDef (up)
open Bare.Endpoint.Local HeadClock R5WDescent R5WChoose R5WRegister R5WLogic R5WLimits
open R5WArrivals R5WChart R5WSelection R5WChanges
open _root_.OmegaY.PTO.Gap.Thin.Canonical
noncomputable section
variable {U X A B C : Type} {V : ℕ → U → U → Prop} {Γ : Set (X → U)}
  {n : ℕ} {M : Thin.Model true (n+1) V}
  [LinearOrder (Num V)] [Zero (Num V)] (R : RawModel (Tests V)) (D : R5WCode.Decoder n)
  [LinearOrder A] [LinearOrder B] [LinearOrder C] {H : HeadData V}
  (N : BareRun.Named H) (P : R5WKeys.Parts H A B)
  {G : Fin (n+1) → Type} [∀ i, LinearOrder (G i)]
  {L : ∀ i, R5WClock.LocalOrder M.toHeadData (G i)}
  {P' : R5WKeys.Parts M.toHeadData A B} {Y : Rows M.toHeadData}
  {alpha : R5WPrices.Alphabet A C} {a : R5WPrices.Audit R D P' alpha Y}
  (c : R5WPrices.Archive a L) (p : ∀ i, Prices (L i))

def Earlier (x : Old V) (i : Num V) (b : Bool) (y : Old V) (j : Num V) (d : Bool) :=
  Diff (text R D P x i) (text R D P y j) ∨ text R D P x i = text R D P y j ∧ b < d

include N in
theorem earlier_def {x y : X → Old V} {i j : X → Num V}
    (a : Term H Γ (old ∘ x)) (l : Term H Γ (nat ∘ i)) (f : Term H Γ (old ∘ y))
    (g : Term H Γ (nat ∘ j)) (b d : Bool) :
    Def H Γ (fun z => Earlier R D P (x z) (i z) b (y z) (j z) d) := by
  have u := R5WKeys.apply_test R N Raw.PR.id.succ (Eval.number H (a := i) l)
  have v := R5WKeys.apply_test R N Raw.PR.id.succ (Eval.number H (a := j) g)
  have w := R5WFreeze.Safe.letters R D N P (x := x ∘ Prod.fst) (y := y ∘ Prod.fst)
    (a.fst nat) (f.fst nat) (u.fst nat) (v.fst nat) (Eval.number H (a := Prod.snd) (Term.snd H _ _))
  let s := fun z => text R D P (x z) (i z)
  let t := fun z => text R D P (y z) (j z)
  exact (R5WKeys.PairTest.first R N (s := s) (t := t) w).or
    ((R5WKeys.PairTest.all_eq H (s := s) (t := t) w).and (Def.constProp H (b < d)))

variable {R D}
local notation "F₀" => c.groups.source p

theorem earlier (x y : Y.Occ) (b d : Bool) :
    paid F₀ x b < paid F₀ y d ↔ Earlier R D P' x.val.1 x.val.2 b y.val.1 y.val.2 d :=
  (c.groups.paid_iff p x y b d).trans (or_congr (c.paid.compare ..) (and_congr (c.paid.same ..) Iff.rfl))

theorem has_route (active : R5WGoodPart.ActiveTest Y) (t : Event F₀)
    (ne : ∃ u, middle F₀ < u ∧ u < t) : Nonempty (Route F₀ t) := by
  let H := M.toHeadData
  obtain ⟨u,l,h⟩ := ne
  obtain ⟨x,b,rfl⟩ := interval l h
  rcases cases_event F₀ t with rfl|⟨i,v,o,rfl⟩|rfl|⟨y,d,rfl⟩|rfl
  · exact (h.not_ge (bottom _ _)).elim
  · exact ((l.trans h).not_ge (by_row _ (by simp [row,R5WChart.middle,R5WChart.empty,R5WChart.single,site])).le).elim
  · exact (l.not_ge h.le).elim
  · let q := fun r i o => Y.active r i ∧ Earlier R D P' r i o y.val.1 y.val.2 d
    refine route a.names q ?_ ?_ x b h
    · intro o
      have v : Term H {old} (old (V := V)) := .inl rfl
      refine active.and (Test.ofDef ?_)
      exact earlier_def R D a.names P' (x := Prod.fst) (i := Prod.snd) (y := fun _ => y.val.1)
        (j := fun _ => y.val.2) (v.fst _) (Term.snd H _ _) (.const H (.old y.val.1.property))
        (.const H (.old (OldInduction.old H y.val.2).property)) o d
    intro r i o
    exact ⟨fun w => ⟨w.1,(earlier c p ⟨(r,i),w.1⟩ y o d).mpr w.2⟩,fun ⟨v,z⟩ => ⟨v,(earlier c p ⟨(r,i),v⟩ y o d).mp z⟩⟩
  refine route a.names (fun r i _ => Y.active r i) (fun _ => active) ?_ x b h
  intro r i o
  exact ⟨fun m => ⟨m,by_row _ (by simp [row,paid,R5WChart.last,R5WChart.single,site])⟩,fun ⟨m,_⟩ => m⟩


theorem lt_test {t : Event F₀} (T : Route F₀ t) : Test M.toHeadData (up {old} old) (fun z => T.event z.1 < T.event z.2) := by
  let H := M.toHeadData
  have w : Var {old} (old (V := V)) := rfl
  let k := (ctx a.names (objects H)).extend (objects H)
  refine Test.congr (P := fun z : Old V × Old V => Earlier R D P' (T.pick z.1).1.val.1 (T.pick z.1).1.val.2
    (T.pick z.1).2 (T.pick z.2).1.val.1 (T.pick z.2).1.val.2 (T.pick z.2).2) ?_
    (fun z => (earlier c p (T.pick z.1).1 (T.pick z.2).1 (T.pick z.1).2 (T.pick z.2).2).symm)
  refine T.bind (z := Prod.fst) k (w.fst _) (fun z r i b => Earlier R D P' r i b (T.pick z.2).1.val.1
    (T.pick z.2).1.val.2 (T.pick z.2).2) ?_
  intro X Γ h π m x v i l b
  refine T.bind (z := Prod.snd ∘ π) h (m.var (Var.snd _ _))
    (fun z => Earlier R D P' (x z) (i z) b) ?_
  intro Z Δ _ ρ r y f j g d
  exact Test.ofDef (earlier_def R D a.names P' (x := x ∘ ρ) (i := i ∘ ρ) (y := y) (j := j)
    ((r.var v).term H) ((r.var l).term H) (f.term H) (g.term H) b d)
end
end R5WLate
