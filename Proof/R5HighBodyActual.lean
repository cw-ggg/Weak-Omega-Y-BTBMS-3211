import R5HighBodyIssued

/-! 逐项对照真实签发、实选及外部 Aux 关系。 -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace R5HighBody
open OmegaY.PTO.Gap Thin Reduct HeadClock HeadClock.OldDef
open OneY.PairPTO.ACA.Second R5HighAux.Old
open R5HighCuts (Slice Inputs)
noncomputable section
variable {B : Base} {K n r : ℕ}
local infixr:67 " ::: " => Hist.cons

/-- 只剩依赖具体事件及其历史的五项测试。 -/
structure Fields (K r : ℕ) where
  active : Code K r
  prior : Code K r
  seed : Code K r
  hit : Code K r
  short : Code K r

def Fields.atoms (f : Fields K r) : Atoms K r :=
  Local.atoms ⟨f.active,f.prior,issued,f.seed,f.hit,f.short⟩

theorem Fields.event (f : Fields K r) {E W S : Type} [LinearOrder E] [LinearOrder W]
    (P : Inputs B.H) (D : E → R5WDescent.Fibre B.H W S) (β : E → R5WDescent.Label B.H)
    (F : O B.H → E → Prop) (e : E) {J : Oracle K r B} {t : Time K B} {z : Obj B}
    (onCut : f.active.eval J (base t z))
    (prior : ∀ a, f.prior.eval J (ordObj B a ::: base t z) ↔ ∀ u, u < e → F a u)
    (seed : ∀ x, f.seed.eval J (x ::: base t z) ↔ P.hit (D e) (β e) x)
    (hit : ∀ a x, f.hit.eval J (ordObj B a ::: x ::: base t z) ↔ P.hit (D e) ↑a x)
    (short : ∀ a x, f.short.eval J (ordObj B a ::: x ::: base t z) ↔
      (D e).name x < ↑a ∧ ∀ j b, P.slots.atSlot x j b → b < a) :
    f.atoms.Matches J t z (P.event D β F e) := by
  apply Local.toAtoms
  exact ⟨onCut,prior,issued_eval J _,seed,hit,short⟩

variable {start : Code K 1} {R : Rows K n} {z : Obj B} {t : Time K B}
  {i : Fin (n+6)} {h : i.val ≠ 0} {s : Slice B.H}

theorem solves_request {T : Oracle K (n+6) B} (sol : Solves (bodies start R).tables z T)
    (m : (R i h).Matches (earlier T i t) t z s) {a : O B.H} {g : Obj B}
    {d : Number B → Obj B} (q : R5WDescent.Issued B.H a g) (u : R5WDescent.Represents B.H g d) :
    T i t (flag B a) ↔ zero B.H < a ∧ s.prior a ∧
      ∀ j, T i t (chosen B (d j)) ∧ s.short a (d j) := by
  simp only [solves_flag sol m,solves_chosen sol m,s.request q u]

variable {N M W : Type} [LinearOrder W] {C : Aux.Frame K (n+6+1) 2 N M W}
  {A : SetTree.Arithmetic C.test C.sets}
  (g : Aux.Good C (signature (bodies start R).tables)) (G : Aux.Copy B.H C A) (d : W)
  (l : ∀ x, SetTree.Build.L x ↔ ∃ y, G.j y = x)

include l in
theorem actual (m : (R i h).Matches (earlier (result g G d z) i t) t z s)
    {p q : SetTree.Point A} {X Y : M} {x : Obj B}
    (px : SetTree.elem p = G.j x) (qz : SetTree.elem q = G.j z)
    (u : Aux.Ranking.names C p.graph.rel X) (w : Aux.Ranking.names C q.graph.rel Y) :
    C.rel i.succ (ofLex (key g G d t)) (R5HighAux.args p.root q.root X Y d) ↔
      (∃ a, flag B a = x ∧ s.kept a) ∨ (∃ y, chosen B y = x ∧ s.selected y) := by
  rw [R5HighAux.independent (P:=program (bodies start R).tables) g i d _ u w,px,qz]
  exact solves_data (solution g G d l z) m x

end
end R5HighBody
