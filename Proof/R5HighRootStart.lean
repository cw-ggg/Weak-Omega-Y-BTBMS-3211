import R5HighRootSlice
import R5HighBodyLocal

/-! 第一行单个零时刻同时写入全部正名与选项。由原池命中计算零名选项。
第一行只使用同名的整纤维，不预先删掉没有保留的申请。 -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace R5HighRoot
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open HeadClock HeadClock.OldDef R5HighAux.Old R5HighBody R5HighCuts R5WDescent
noncomputable section
variable {K n : ℕ} {B : Base} {t : Time K B} {z : Obj B}
local infixr:67 " ::: " => Hist.cons

def bottom (K : ℕ) (B : Base) : Time K B := toLex fun _ => zero B.H

theorem low (t : Time K B) : ¬t < bottom K B := by
  rintro ⟨i,_,lt⟩
  exact (HeadClock.zero_le B.H _).not_gt lt

theorem active_def (K : ℕ) : Def (Set.range slot) (fun B v =>
    ∀ i : Fin (K+1), v i.val = ordObj B (zero B.H)) :=
  Def.finite fun i => (slot_term i.val).graph.eq (zero_graph _)

def active (K : ℕ) : Code K 1 := (pureCode K 1 (active_def K)).choose

theorem active_eval (J : Oracle K 1 B) : (active K).eval J (base t z) ↔ t = bottom K B := by
  rw [active,(pureCode K 1 (active_def K)).choose_spec]
  simp only [R5HighBody.base,inputs,dif_pos (Fin.isLt _),digits,comp_apply,ordObj,(obj_inj B.H).eq_iff]
  exact funext_iff.symm.trans ofLex.injective.eq_iff

/-- 参数按旧对象槽顺序分别为 (a,g)、(a,x)、(a,x)。 -/
structure Syntax (K : ℕ) where
  issued : Code K 1
  hit : Code K 1
  short : Code K 1

namespace Syntax
variable (P : Syntax K)

def localRow : Local K 1 where
  active := active K
  prior := (pureCode K 1 (Def.top (Set.range slot))).choose
  issued := P.issued
  seed := .ex (.both (pureCode K 1 ((zero_graph _).eq (slot_term 0).graph)).choose P.hit)
  hit := P.hit
  short := P.short

def start : Code K 1 := P.localRow.atoms.body

def empty (K : ℕ) (B : Base) : Oracle K 1 B := fun _ _ _ => False

theorem mask (T : Oracle K (n+6) B) : earlier T 0 (bottom K B) = empty K B := by
  funext i t x
  have e : R5HighAux.index (0 : Fin (n+6)) i = 0 := by
    apply Fin.ext
    change i.val = 0
    exact Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ i.isLt)
  exact propext ⟨fun h => low t (h.1 e),False.elim⟩

/-- 不依赖任何表的三项旧部测试。 -/
structure Reads (z : Obj B) (s : Slice B.H) : Prop where
  issued : ∀ a g, P.issued.eval (empty K B) (ordObj B a ::: g ::: base (bottom K B) z) ↔
    Issued B.H a g
  hit : ∀ a x, P.hit.eval (empty K B) (ordObj B a ::: x ::: base (bottom K B) z) ↔ s.hit a x
  short : ∀ a x, P.short.eval (empty K B) (ordObj B a ::: x ::: base (bottom K B) z) ↔ s.short a x

variable {s : Slice B.H}

theorem matchesRow (h : P.Reads z s) (pr : ∀ a, s.prior a) (seed : s.seed = s.hit (zero B.H)) :
    P.localRow.atoms.Matches (empty K B) (bottom K B) z s := by
  apply Local.toAtoms
  refine ⟨(active_eval _).mpr rfl,fun a => ?_,h.issued,fun x => ?_,h.hit,h.short⟩
  · exact ((pureCode K 1 (Def.top (Set.range slot))).choose_spec _ _).trans (iff_true_intro (pr a)).symm
  · simp only [localRow,ex_eval,R5HighBody.both_eval,(pureCode K 1 ((zero_graph _).eq (slot_term 0).graph)).choose_spec]
    change (∃ y, obj B.H (zero B.H) = y ∧ P.hit.eval _ (y ::: _)) ↔ _
    rw [exists_eq_left',seed]
    exact h.hit _ _

variable {T : Oracle K (n+6) B} {b : R5HighUp.Bodies K n}

theorem read (a : b.start = P.start) (sol : Solves b.tables z T) (t : Time K B) (x : Obj B) :
    T 0 t x ↔ P.start.eval (earlier T 0 t) (inputs (digits B t) x z) := by
  rw [sol,show b.tables 0 = b.start by simp [R5HighUp.Bodies.tables],a]

theorem inactive (a : b.start = P.start) (sol : Solves b.tables z T)
    (ne : t ≠ bottom K B) (x : Obj B) : ¬ T 0 t x := by
  rw [P.read a sol]
  exact P.localRow.atoms.inactive (mt (active_eval _).mp ne) x

variable {L : Type} [LinearOrder L] [LinearOrder (Num B.V)] [Zero (Num B.V)]
  {R : RawModel (Tests B.V)} {m : ℕ} {D : R5WCode.Decoder m} {d : Num B.V → Num B.V}
  {A : Raw (Tests B.V)} (X : Request R B.H D d A) (k : R5WFreeze.Keys B.V L)
  (a : b.start = P.start) (sol : Solves b.tables z T) (h : P.Reads z (X.slice k))
include a sol h

theorem flags (u : O B.H) : T 0 (bottom K B) (flag B u) ↔ (X.slice k).kept u := by
  rw [P.read a sol,mask]
  exact P.localRow.atoms.eval_flag (P.matchesRow h (fun _ => trivial) rfl) u

theorem members (x : Obj B) : T 0 (bottom K B) (chosen B x) ↔ (X.slice k).selected x := by
  rw [P.read a sol,mask]
  exact P.localRow.atoms.eval_chosen (P.matchesRow h (fun _ => trivial) rfl) x

theorem mother {u : O B.H} {g : Obj B} {v : Num B.V → Obj B}
    (issued : Issued B.H u g) (rep : Represents B.H g v) :
    T 0 (bottom K B) (flag B u) ↔ zero B.H < u ∧ ∀ i,
      T 0 (bottom K B) (chosen B (v i)) ∧ (X.raw k).name (v i) < ↑u ∧
        ∀ j b, R5WFreeze.Slot R B.H (v i) j b → b < u := by
  rw [P.flags X k a sol h,(X.slice k).request issued rep]
  simp only [P.members X k a sol h,Request.slice,true_and]

end Syntax
end
end R5HighRoot
