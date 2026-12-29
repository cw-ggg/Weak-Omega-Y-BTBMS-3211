import R5HighBillsBlank
import R5HighCover

/-! 正高行上用未编码的时刻向量逐位核价。中切之前不访问本登记程序。 -/
set_option autoImplicit false
set_option maxHeartbeats 3300000
set_option maxRecDepth 9000
namespace R5HighBills
open OmegaY.PTO.Gap Thin Reduct HeadClock HeadClock.OldDef Function OneY.PairPTO.ACA
open R5HighBody R5HighAux.Old R5HighPrice R5WChanges R5WPrices R5WChart R5WGoodPart
open R5HighEvents R5HighUp
open _root_.OmegaY.PTO.Gap.Thin.Canonical
noncomputable section
local infixr:67 " ::: " => Hist.cons
variable {K n : ℕ} {B : Base} {S : Obj B → Oracle K (n+6) B} {z : Obj B}

structure Syntax (K n : ℕ) where
  graph : ∀ r, Fin (K+1) → Code K r
  lt : ∀ r, Fin (K+1) → Code K r
  sheet : ∀ r, Fin (n+2) → Code K r

namespace Syntax
variable (p : Syntax K n) {i : Fin (n+6)} {h : Fin (n+2)}

def tests (d : i = priceIndex h) : TestsAt K n (i.val+1) :=
  ⟨.both (reindex (Active.middle d) Nat.succ) (.both blank.neg inRow),p.graph _,p.lt _,p.sheet _⟩

def cost : Active.Registry K n := fun _ h d => (p.tests d).bill h

local instance : LinearOrder (Num B.V) := numOrder B.H
variable [Zero (Num B.V)] (e : Entry B.H K n z) {C : Type} [LinearOrder C]
  (t : Trim e.order (pureZero e.sound e.X.names) C) (b : Letters e.split t.alpha)
  (st : Stored B S)
local notation "tar" => physicalTable e.sound e.complete e.X.names t K n
variable (rows : ∀ x, selected S z x → (physicalTable e.sound e.complete e.X.names t K n).Row x)
local notation "Y₀" => Table.active tar (selected S z) (selected_def st z)
local notation "u₀" => Table.actual (selected_def st z) rfl (R5HighCover.clear e t) rows

structure Reads : Prop where
  graph : ∀ {r} {I : Oracle K r B} j (x : (Y₀).Occ) g v,
    (p.graph r j).eval I (g ::: num B x.val.2 ::: x.val.1 ::: v) ↔
      code (u₀).audit b j.succ x = g
  lt : ∀ {r} {I : Oracle K r B} j (x y : (Y₀).Occ) v,
    (p.lt r j).eval I (num B x.val.2 ::: x.val.1 ::: num B y.val.2 ::: y.val.1 ::: v) ↔
      Diff ((u₀).audit.tails x j.succ) ((u₀).audit.tails y j.succ)
  sheet : ∀ {r} {I : Oracle K r B} h (x : (Y₀).Occ) v,
    (p.sheet r h).eval I (num B x.val.2 ::: x.val.1 ::: v) ↔ (tar).sheet x.val.1 x.val.2 = h

variable {p e t b st rows} (ok : p.Reads e t b st rows)
include ok

theorem valid (d : i = priceIndex h) (w : Time K B) :
    (p.tests d).Valid u₀ b (earlier (S z) i w) := by
  refine ⟨?_,ok.graph,ok.lt,ok.sheet⟩
  intro x k v
  rw [tests,Table.active_iff]
  simp only [R5HighBody.both_eval,reindex_eval]
  change (Active.middle d).eval (earlier (S z) i w) (x ::: v) ∧
    (¬ blank.eval (earlier (S z) i w) (num B k ::: x ::: v)) ∧
    inRow.eval (earlier (S z) i w) (num B k ::: x ::: v) ↔ _
  rw [Active.middle_eval,blank_eval e,inRow_eval e,not_lt]
  rfl

theorem read_bill {a : Ranks B.H C K}
    (ev : ∀ j : Fin (K+1), ∀ x : (Y₀).Occ, ∀ y : O B.H,
      Score (B:=B) (R5WGoodPart.LE (u₀).audit b j.succ) (code (u₀).audit b j.succ x) (obj B.H y) ↔
        a.rank j ((tar).segment x.val.1 x.val.2 j) = y)
    (d : i = priceIndex h) (w s : Time K B) (x : Obj B) (m : selected S z x) (k : Num B.V) :
    (p.cost i h d).eval (earlier (S z) i w) (num B k ::: x ::: R5HighBody.base s z) ↔
    k < (tar).len x ∧ (tar).cost a x k = toLex (.inr (toLex (h,s))) := by
  have q := valid ok d w
  rw [cost,TestsAt.bill,R5HighBody.both_eval,q.active]
  have pos := Table.positive_iff (selected_def st z) rfl (R5HighCover.clear e t) m k
  by_cases act : (Y₀).active x k
  · let y : (Y₀).Occ := ⟨(x,k),act⟩
    obtain ⟨l,f⟩ := pos.mp act
    rw [and_iff_right act,and_iff_right l,Table.cost,if_neg f,R5HighBody.both_eval,
      allRows_eval]
    have h₁ := q.sheet h y (R5HighBody.base s z)
    have h₂ := forall_congr' fun j => (TestsAt.digit_eval q j y s z).trans (ev j y _)
    refine (and_congr h₁ h₂).trans ?_
    simp only [Table.price,← funext_iff,toLex.injective.eq_iff,Sum.inr.injEq,Prod.mk.injEq]
    exact and_congr Iff.rfl (ofLex.injective.eq_iff (a:=toLex _) (b:=s))
  rw [iff_false_intro act,false_and]
  refine iff_of_false id ?_
  rintro ⟨l,r⟩
  refine act (pos.mpr ⟨l,?_⟩)
  intro f
  rw [Table.cost,if_pos f] at r
  exact Sum.inl_ne_inr (toLex.injective r)

theorem fees (init : ∀ j : Fin (K+1), Initial (u₀).audit b j.succ) :
    ∃ a : Ranks B.H C K, let f : Fees (B:=B) e := ⟨C,t,tar,rfl,a⟩
      Active.Reads (f.book S) p.cost z ∧ (∀ x, (f.book S).middle x → f.tar.ready f.ranks x) ∧
      (f.book S).Graph := by
  obtain ⟨a,cov,ev⟩ := ranks b u₀ init
  let f : Fees (B:=B) e := ⟨C,t,tar,rfl,a⟩
  have read : Active.Reads (f.book S) p.cost z := fun _ _ => read_bill ok ev
  refine ⟨a,read,?_,(f.book S).graph_of_reads read st rfl⟩
  intro x m k l h
  exact cov ⟨(x,k),(Table.positive_iff (selected_def st z) rfl (R5HighCover.clear e t) m k).mpr ⟨l,h⟩⟩

end Syntax
end
end R5HighBills
