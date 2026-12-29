import R5HighBodyRows

/-! 从严格早历史、原请求及预选纤维命中生成接受与依赖边。 -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace R5HighBody
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin OmegaY.PTO.Gap.Reduct
open OneY.PairPTO.ACA.Second HeadClock HeadClock.OldDef Function
open R5HighAux.Old
open R5HighCuts (Slice)
noncomputable section
variable {B : Base} {K r : ℕ} {J : Oracle K r B} {v : Env B}

theorem positive_def : Def (Set.range slot) (fun B z => Mem (part B.V) (obj B.H (zero B.H)) (z 0)) :=
  (zero_graph _).mem (slot_term 0).graph

theorem on_def : Def (Set.range slot) (fun B z => Graph.OnDomain (part B.V) (z 0) (NatPlus.wObj B.H)) :=
  (omega_graph _).bind (R:=fun B z a => Graph.OnDomain (part B.V) (z 0) a)
    (fun _ m _ w => Def.domain (m (slot_term 0)) w)

def positive : Code K r := (pureCode K r positive_def).choose

def onDomain : Code K r := (pureCode K r on_def).choose

def entry : Code K r := (pureCode K r (Def.entry (slot_term 2) (slot_term 1) (slot_term 0))).choose

theorem positive_eval : (positive.eval J v) ↔ Mem (part B.V) (obj B.H (zero B.H)) (v 0) :=
  (pureCode K r positive_def).choose_spec J v

theorem on_eval : (onDomain.eval J v) ↔ Graph.OnDomain (part B.V) (v 0) (NatPlus.wObj B.H) :=
  (pureCode K r on_def).choose_spec J v

theorem entry_eval : (entry.eval J v) ↔ Graph.Entry (part B.V) (v 2) (v 1) (v 0) :=
  (pureCode K r (Def.entry (slot_term 2) (slot_term 1) (slot_term 0))).choose_spec J v

def allObj (p : Code K r) := p.neg.ex.neg

theorem allObj_eval (p : Code K r) : (allObj p).eval J v ↔ ∀ x, p.eval J (Hist.cons x v) :=
  (not_congr (ex_eval p.neg)).trans (not_exists.trans (forall_congr' fun _ => not_not))

structure Local (K r : ℕ) where
  active : Code K r
  prior : Code K r
  issued : Code K r
  seed : Code K r
  hit : Code K r
  short : Code K r

namespace Local
variable (L : Local K r) {t : Time K B} {z : Obj B} {s : Slice B.H}
local infixr:67 " ::: " => Hist.cons

structure Matches (J : Oracle K r B) (t : Time K B) (z : Obj B) (s : Slice B.H) : Prop where
  active : L.active.eval J (base t z)
  prior : ∀ a, L.prior.eval J (ordObj B a ::: base t z) ↔ s.prior a
  issued : ∀ a g, L.issued.eval J (ordObj B a ::: g ::: base t z) ↔ R5WDescent.Issued B.H a g
  seed : ∀ x, L.seed.eval J (x ::: base t z) ↔ s.seed x
  hit : ∀ a x, L.hit.eval J (ordObj B a ::: x ::: base t z) ↔ s.hit a x
  short : ∀ a x, L.short.eval J (ordObj B a ::: x ::: base t z) ↔ s.short a x

def pick : Code K r := alt L.seed (someOrd (.both positive L.hit))

/-- 最内层位序 x,j,g,a。 -/
def ready : Code K r := .both positive (.both L.prior (.ex (.both
  (reindex L.issued (1 ::: 0 ::: (fun i => i+2))) (.both onDomain
    (allNum (allObj (implies entry (.both (reindex L.pick (0 ::: (fun i => i+4)))
      (reindex L.short (3 ::: 0 ::: (fun i => i+4)))))))))))

/-- 最内层位序 x,j,g,a,b。 -/
def edge : Code K r := .both (Atoms.skip L.ready) (.ex (.both
  (reindex L.issued (1 ::: 0 ::: (fun i => i+3))) (someNum (.ex (.both entry (.both
    (reindex L.seed (0 ::: (fun i => i+5))).neg (reindex L.hit (4 ::: 0 ::: (fun i => i+5)))))))))

def atoms : Atoms K r := ⟨L.active,L.ready,L.edge,L.seed,L.hit⟩

variable (h : L.Matches J t z s)
include h

theorem pick_eval (x : Obj B) : L.pick.eval J (x ::: base t z) ↔
    s.pick (fun a => zero B.H < a) x := by
  rw [pick,alt_eval,h.seed,someOrd_eval]
  exact or_congr Iff.rfl (exists_congr fun a =>
    (both_eval _ _).trans (and_congr positive_eval (h.hit a x)))

theorem ready_eval (a : O B.H) : L.ready.eval J (ordObj B a ::: base t z) ↔ s.ready a := by
  simp only [ready,both_eval,positive_eval,h.prior,ex_eval,on_eval,allNum_eval,allObj_eval,
    implies_eval,entry_eval]
  refine and_congr Iff.rfl (and_congr Iff.rfl (exists_congr fun g =>
    and_congr (Iff.trans ?_ (h.issued a g)) (and_congr Iff.rfl ?_)))
  · exact use_eval L.issued _ (by funext j; rcases j with _|_|j <;> rfl)
  refine forall_congr' fun j => forall_congr' fun x => imp_congr Iff.rfl
    (and_congr (Iff.trans ?_ (L.pick_eval h x)) (Iff.trans ?_ (h.short a x)))
  · exact use_eval L.pick _ (by funext i; cases i <;> rfl)
  exact use_eval L.short _ (by funext i; rcases i with _|_|i <;> rfl)

theorem edge_eval (a b : O B.H) :
    L.edge.eval J (ordObj B a ::: ordObj B b ::: base t z) ↔ s.edge a b := by
  simp only [edge,both_eval,Atoms.skip_eval,L.ready_eval h,ex_eval,someNum_eval,entry_eval]
  refine and_congr Iff.rfl (exists_congr fun g => and_congr (Iff.trans ?_ (h.issued a g)) ?_)
  · exact use_eval L.issued _ (by funext j; rcases j with _|_|j <;> rfl)
  refine exists_congr fun j => exists_congr fun x => and_congr Iff.rfl
    (and_congr (not_congr (Iff.trans ?_ (h.seed x))) (Iff.trans ?_ (h.hit b x)))
  · exact use_eval L.seed _ (by funext i; cases i <;> rfl)
  exact use_eval L.hit _ (by funext i; rcases i with _|_|i <;> rfl)

theorem toAtoms : L.atoms.Matches J t z s :=
  ⟨h.active,L.ready_eval h,L.edge_eval h,h.seed,h.hit⟩

end Local
end
end R5HighBody
