import R5HighBillsRanks

/-! 两次独立量化实际中切票据，仅在活性票据上用段图编码和比较。 -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace R5HighBills
open OmegaY.PTO.Gap Thin Reduct HeadClock HeadClock.OldDef Function OneY.PairPTO.ACA
open R5HighBody R5HighAux.Old R5HighPrice R5WChanges R5WPrices R5WChart R5WGoodPart
open _root_.OmegaY.PTO.Gap.Thin.Canonical
noncomputable section
local infixr:67 " ::: " => Hist.cons
variable {K r n : ℕ} {B : Base} {I : Oracle K r B} {v : Env B}

structure TestsAt (K n r : ℕ) where
  active : Code K r
  graph : Fin (K+1) → Code K r
  lt : Fin (K+1) → Code K r
  sheet : Fin (n+2) → Code K r

namespace TestsAt
variable (p : TestsAt K n r)

/-- 两个段码 u,v 的闭比较。最内层赋值为 l,y,k,x,u,v。 -/
def le (j : Fin (K+1)) : Code K r :=
  .ex (someNum (.both p.active (.ex (someNum (.both p.active
    (.both (reindex (p.graph j) (4 ::: 2 ::: 3 ::: id))
      (.both (reindex (p.graph j) (5 ::: 0 ::: 1 ::: id)) (p.lt j).neg)))))))

def digit (j : Fin (K+1)) : Code K r :=
  .ex (.both (p.graph j) (reindex (score (p.le j)) (pairSlots 0 (j.val+3))))

def bill (h : Fin (n+2)) : Code K r :=
  .both p.active (.both (p.sheet h) (allRows (K+1) p.digit))

local instance : LinearOrder (Num B.V) := numOrder B.H
variable [Zero (Num B.V)] {R : RawModel (Tests B.V)} {D : R5WCode.Decoder (K+1)}
  {A C J : Type} [LinearOrder A] [LinearOrder C] [LinearOrder J]
  {P : R5WKeys.Parts B.H A J} {F : Alphabet A C} {T : Table R D P F K n}
  {Y : Rows B.H} (u : Actual T Y) (b : Letters P F)

structure Valid (I : Oracle K r B) : Prop where
  active : ∀ (x : Obj B) (k : Num B.V) (v : Env B),
    p.active.eval I (num B k ::: x ::: v) ↔ Y.active x k
  graph : ∀ j (x : Y.Occ) (g : Obj B) (v : Env B),
    (p.graph j).eval I (g ::: num B x.val.2 ::: x.val.1 ::: v) ↔ code u.audit b j.succ x = g
  lt : ∀ j (x y : Y.Occ) (v : Env B),
    (p.lt j).eval I (num B x.val.2 ::: x.val.1 ::: num B y.val.2 ::: y.val.1 ::: v) ↔
      Diff (u.audit.tails x j.succ) (u.audit.tails y j.succ)
  sheet : ∀ h (x : Y.Occ) (v : Env B),
    (p.sheet h).eval I (num B x.val.2 ::: x.val.1 ::: v) ↔ T.sheet x.val.1 x.val.2 = h

variable {p u b} (q : p.Valid u b I)
include q

omit q [Zero (Num B.V)] in
theorem triple (w : Env B) (a b c : ℕ) :
    w ∘ (a ::: b ::: c ::: id) = w a ::: w b ::: w c ::: w := by
  funext i; rcases i with _|_|_|i <;> rfl

theorem le_eval (j : Fin (K+1)) (v : Env B) :
    (p.le j).eval I v ↔ R5WGoodPart.LE u.audit b j.succ (v 0) (v 1) := by
  simp only [le,ex_eval,someNum_eval,R5HighBody.both_eval,q.active,reindex_eval,triple]
  constructor
  · rintro ⟨x,k,h,y,l,g,c,d,t⟩
    let a : Y.Occ := ⟨(x,k),h⟩
    let f : Y.Occ := ⟨(y,l),g⟩
    let w := num B l ::: y ::: num B k ::: x ::: v
    exact ⟨a,f,(q.graph j a (v 0) w).mp c,(q.graph j f (v 1) w).mp d,
      mt (q.lt j f a v).mpr t⟩
  rintro ⟨a,f,c,d,t⟩
  let w := num B f.val.2 ::: f.val.1 ::: num B a.val.2 ::: a.val.1 ::: v
  exact ⟨_,_,a.property,_,_,f.property,(q.graph j a (v 0) w).mpr c,(q.graph j f (v 1) w).mpr d,
    mt (q.lt j f a v).mp t⟩

theorem digit_eval (j : Fin (K+1)) (x : Y.Occ) (s : Time K B) (z : Obj B) :
    (p.digit j).eval I (num B x.val.2 ::: x.val.1 ::: R5HighBody.base s z) ↔
      Score (B:=B) (R5WGoodPart.LE u.audit b j.succ) (code u.audit b j.succ x)
        (ordObj B (ofLex s j)) := by
  rw [digit,ex_eval]
  simp only [R5HighBody.both_eval,q.graph,reindex_eval,score_eval (le_eval q j),comp_apply,
    pairSlots,Hist.cons,R5HighBody.base,R5HighAux.Old.inputs,dif_pos j.isLt,exists_eq_left']
  rfl

end TestsAt
end
end R5HighBills
