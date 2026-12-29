import R5HighUpGrid
import R5HighUpLeast
import R5HighRootOpening
import R5HighEventsPoint

/-! 贪心程序的同一份语法生成各切的命中、初始轨迹和极限轨迹。 -/
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 9000
namespace R5HighUp
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open HeadClock HeadClock.OldDef R5WDescent R5WChoose R5HighEvents Selection
open R5HighAux.Old (Code Tables Oracle Solves earlier)
open _root_.OmegaY.PTO.Gap.Thin.Canonical
noncomputable section
variable {B : Base} {K n : ℕ} {G : Grid K n B} {z : Obj B} {A : History G}
  {L S : Type} [LinearOrder L] {F : G.E → Fibre B.H L S} {I : R5HighCuts.Inputs B.H}

structure Programs (K n : ℕ) where
  active : Tables K (n+6)
  search : Window.Searches K n
  short : Tables K (n+6)

namespace Programs
variable (p : Programs K n)

def plan : Plan K n where
  start := (positive (p.search 0)).start
  active := p.active
  test i _ _ := ⟨select (p.search i) (p.search i).hit,R5HighBody.reindex (positive (p.search i)).hit (Hist.cons 1 (Hist.cons 0 (fun j => j+2))),p.short i⟩

def Reads (A : History G) (z : Obj B) (I : R5HighCuts.Inputs B.H) (F : G.E → Fibre B.H L S) :=
  ∀ u : G.E, let i := (ofLex u.val).1; let t := (ofLex u.val).2
    Uniform (p.search i) (earlier A.table i t) (R5HighBody.base t z) I (F u)

def Short (A : History G) (z : Obj B) (I : R5HighCuts.Inputs B.H) (F : G.E → Fibre B.H L S) :=
  ∀ u : G.E, (ofLex u.val).1.val ≠ 0 → ∀ a x,
    (p.short (ofLex u.val).1).eval (earlier A.table (ofLex u.val).1 (ofLex u.val).2)
      (Hist.cons (ordObj B a) (Hist.cons x (R5HighBody.base (ofLex u.val).2 z))) ↔
      (F u).name x < ↑a ∧ ∀ j b, I.slots.atSlot x j b → b < a

variable {p}

theorem Reads.each (h : p.Reads A z I F) : Window.Each A.table I F z := by
  letI := numOrder B.H
  letI := numBot (H:=B.H) I.h
  exact fun u a _ => ⟨Selection.label B a,p.search,h u a⟩

theorem Reads.named (h : p.Reads A z I F) (a : O B.H) :
    Window.Before A.table I F z (fun _ => ↑a) := by
  letI := numOrder B.H
  letI := numBot (H:=B.H) I.h
  exact fun _ _ _ _ => ⟨Selection.label B ↑a,p.search,fun u _ => h u ↑a⟩

theorem Reads.initial (h : p.Reads A z I F) {β : G.E → Label B.H} :
    letI := numOrder B.H
    letI := numBot (H:=B.H) I.h
    (∀ u, (∃ a v, (F u).candidate I.D a v) → (F u).leastBad I.D (β u)) →
    Window.Before A.table I F z β := by
  letI := numOrder B.H
  letI := numBot (H:=B.H) I.h
  intro low t _ _ good
  exact ⟨Selection.label B ⊥,fun i => Selection.initial (p.search i),fun u l =>
    initial_eval (h u) (low u ⟨_,good u l⟩)⟩

theorem Reads.matchesAt (h : p.Reads A z I F) (s : p.Short A z I F)
    (m : p.plan.Matches A z) {β : G.E → Label B.H} :
    letI := numOrder B.H
    letI := numBot (H:=B.H) I.h
    (∀ u, (∃ a v, (F u).candidate I.D a v) → (F u).leastBad I.D (β u)) →
    ∀ u : G.E, ∀ k : (ofLex u.val).1.val ≠ 0,
      (p.plan.rows (ofLex u.val).1 k).Matches (earlier A.table (ofLex u.val).1 (ofLex u.val).2)
        (ofLex u.val).2 z (I.event F β A.marks u) := by
  letI := numOrder B.H
  letI := numBot (H:=B.H) I.h
  intro low u k
  refine (p.plan.fields _ k).event I F β A.marks u ((m.onStage _ _).mpr ?_)
    (m.past u) (fun x => Selection.seed (h u) x (low u)) ?_ (s u k)
  · rw [Prod.mk.eta,toLex_ofLex]; exact u.property
  intro a x
  refine Iff.trans ?_ (R5HighRoot.Search.hit_eval (positive_eval (h u) a) x)
  simp only [Plan.fields,plan]
  exact R5HighBody.use_eval _ _ (by funext j; rcases j with _|_|j <;> rfl)

end Programs

local instance : LinearOrder (Num B.V) := numOrder B.H
variable [Zero (Num B.V)] {e : Entry B.H K n z} (f : Fees (B:=B) e)
    (T : Obj B → Oracle K (n+6) B) {p : Programs K n}

namespace Fees

theorem matchesPlan (sol : Solves p.plan.bodies.tables z (T z))
    (h : p.Reads (f.book T).history z e.X.inputs (f.book T).Y)
    (onStage : ∀ i t, (p.active i).eval (earlier (T z) i t) (R5HighBody.base t z) ↔
      (f.book T).grid.Valid (toLex (i,t))) : p.plan.Matches (f.book T).history z := by
  have r : (positive (p.search 0)).Agrees e.X e.key z := by
    intro u
    have t := h (f.book T).grid.first
    rw [f.first T] at t
    have s := positive_eval t u
    change (positive (p.search 0)).Valid (earlier (T z) 0 (R5HighRoot.bottom K B))
      (Hist.cons (ordObj B u) (R5HighBody.base (R5HighRoot.bottom K B) z)) e.X.inputs (e.X.raw e.key) ↑u at s
    rw [R5HighRoot.Syntax.mask] at s
    exact s
  have a : p.plan.bodies.start = (positive (p.search 0)).start := rfl
  exact ⟨sol,onStage,R5HighRoot.flags e.X e.key _ a sol r.hits,
    R5HighRoot.members e.X e.key _ a sol r.hits⟩

/-- 对全部对象要求统一的游标图。支付和步间比较实际只使用预选交。 -/
def Stops (g : (f.book T).Graph) :=
  let D : (f.book T).grid.Detectable := g.detectable
  BoundedDef.Def B.V (BoundedDef.up (BoundedDef.up {D.events.code} BoundedDef.old) BoundedDef.nat)
    (fun y => (f.book T).physical.L.Stops y.1.1 y.1.2 y.2)

theorem execute (b : Ready B) (chk : Checks B (K+1) n) (st : R5HighAux.Old.Stored B T)
    (sol : Solves p.plan.bodies.tables z (T z))
    (h : p.Reads (f.book T).history z e.X.inputs (f.book T).Y)
    (s : p.Short (f.book T).history z e.X.inputs (f.book T).Y)
    {cost : Active.Registry K n} (act : p.active = Active.stages (Active.register cost))
    (read : Active.Reads (f.book T) cost z)
    (reg : ∀ x, (f.book T).middle x → f.tar.ready f.ranks x)
    (stop : f.Stops T ((f.book T).graph_of_reads read st rfl))
    (body : f.Readback T) : e.opening.Continues (n+1) K := by
  have m := f.matchesPlan T sol h (by rw [act]; exact Active.onStage _ _ read)
  have g : (f.book T).Graph := (f.book T).graph_of_reads read st rfl
  let a := f.book T
  let D : a.grid.Detectable := g.detectable
  have data := m.data st rfl D a.physical e.key e.X.names
    (R5WCrossStep.origin e.R e.X.names e.X.ad).stock_def (a.physical.L.calculate D stop) rfl
  letI := numBot (H:=B.H) e.X.h
  obtain ⟨β,⟨names⟩,sheet,_,low⟩ := data.first e.X.h e.X.F e.X.adm
  exact f.continues T (start:=p.plan.start) (rows:=p.plan.rows) chk st sol g reg data low names sheet
    (h.matchesAt s m low) (Window.choices m b st rfl h.each)
    (Window.windows m b st rfl (h.initial low)) (fun u _ => Window.windows m b st rfl (h.named u)) body

end Fees
end
end R5HighUp
