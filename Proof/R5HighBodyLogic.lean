import R5HighBodyBits

/-! 旧部带表语言的无捕获代换和分型量词。 -/
set_option autoImplicit false
namespace R5HighBody
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin OmegaY.PTO.Gap.Reduct
open OneY.PairPTO.ACA.Second HeadClock.OldDef Function
open R5HighAux.Old
noncomputable section
variable {B : Base} {K r : ℕ} {J : Oracle K r B} {v : Env B}

def reindex (p : Code K r) (e : ℕ → ℕ) : Code K r :=
  Code.rec (motive:=fun _ => (ℕ → ℕ) → Code K r)
    (fun f m d w => .basic f m (w ∘ d)) (fun a u x w => .read a (w ∘ u) (w x))
    (fun _ f w => .neg (f w)) (fun _ _ f g w => .both (f w) (g w))
    (fun _ f w => .ex (f (Hist.cons 0 (Nat.succ ∘ w)))) p e

theorem reindex_eval (p : Code K r) (e : ℕ → ℕ) :
    (reindex p e).eval J v ↔ p.eval J (v ∘ e) := by
  induction p generalizing e v with
  | basic | read => rfl
  | neg _ h => exact not_congr (h _)
  | both _ _ h l => exact and_congr (h _) (l _)
  | ex p h =>
    refine exists_congr fun x => (h (v:=Hist.cons x v) (Hist.cons 0 (Nat.succ ∘ e))).trans ?_
    rw [show Hist.cons x v ∘ Hist.cons 0 (Nat.succ ∘ e) = Hist.cons x (v ∘ e) by
      funext i; cases i <;> rfl]
    exact Iff.rfl

theorem use_eval (p : Code K r) (e : ℕ → ℕ) {w : Env B} (l : v ∘ e = w) :
    (reindex p e).eval J v ↔ p.eval J w := (reindex_eval p e).trans (by rw [l])

theorem both_eval (p q : Code K r) : (p.both q).eval J v ↔ p.eval J v ∧ q.eval J v := Iff.rfl

def alt (p q : Code K r) : Code K r := (p.neg.both q.neg).neg

theorem alt_eval (p q : Code K r) : (alt p q).eval J v ↔ p.eval J v ∨ q.eval J v := by
  change (¬(¬p.eval J v ∧ ¬q.eval J v)) ↔ _
  tauto

def implies (p q : Code K r) : Code K r := (p.both q.neg).neg

theorem implies_eval (p q : Code K r) :
    (implies p q).eval J v ↔ (p.eval J v → q.eval J v) := by
  change (¬(p.eval J v ∧ ¬q.eval J v)) ↔ _
  tauto

theorem ex_eval (p : Code K r) : p.ex.eval J v ↔ ∃ x, p.eval J (Hist.cons x v) := Iff.rfl

theorem slot_term (i : ℕ) : Term (Set.range slot) (slot i) := ⟨_,rfl⟩

variable {Y : Base → Type} {c : Var Y}

def qSome (c : Var Y) (u : Def (Set.range slot) (fun B v => ∃ a, c B a = v 0))
    (p : Code K r) : Code K r := .ex (.both (pureCode K r u).choose p)

theorem qSome_eval (u : Def (Set.range slot) (fun B v => ∃ a, c B a = v 0)) (p : Code K r) :
    (qSome c u p).eval J v ↔ ∃ a, p.eval J (Hist.cons (c B a) v) := by
  simp only [qSome,ex_eval,both_eval,(pureCode K r u).choose_spec,Hist.cons]
  constructor
  · rintro ⟨_,⟨a,rfl⟩,h⟩; exact ⟨a,h⟩
  exact fun ⟨a,h⟩ => ⟨_,⟨a,rfl⟩,h⟩

def someOrd (p : Code K r) := qSome ordObj (Def.isOrd (slot_term 0)) p

def someNum (p : Code K r) := qSome num (Def.isNum (slot_term 0)) p

def allOrd (p : Code K r) := (someOrd p.neg).neg

def allNum (p : Code K r) := (someNum p.neg).neg

theorem someOrd_eval (p : Code K r) :
    (someOrd p).eval J v ↔ ∃ a, p.eval J (Hist.cons (ordObj B a) v) := qSome_eval _ _

theorem someNum_eval (p : Code K r) :
    (someNum p).eval J v ↔ ∃ i, p.eval J (Hist.cons (num B i) v) := qSome_eval _ _

theorem allOrd_eval (p : Code K r) :
    (allOrd p).eval J v ↔ ∀ a, p.eval J (Hist.cons (ordObj B a) v) :=
  (not_congr (someOrd_eval p.neg)).trans (not_exists.trans (forall_congr' fun _ => not_not))

theorem allNum_eval (p : Code K r) :
    (allNum p).eval J v ↔ ∀ i, p.eval J (Hist.cons (num B i) v) :=
  (not_congr (someNum_eval p.neg)).trans (not_exists.trans (forall_congr' fun _ => not_not))

end
end R5HighBody
