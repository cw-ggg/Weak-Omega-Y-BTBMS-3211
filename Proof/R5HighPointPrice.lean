import R5HighPointClock

/-! 已早于当前行的表也按当前时刻重新遮蔽。 -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace R5HighPoint
open OmegaY.PTO.Gap Thin Reduct HeadClock HeadClock.OldDef Function
open R5HighAux.Old R5HighBody R5HighEvents R5HighUp.Window
open R5HighEmbed (encode digit_graph)
open R5HighUp (priceIndex Fees Entry)
open _root_.OmegaY.PTO.Gap.Thin.Canonical
noncomputable section
variable {B : Base} {K n r : ℕ} {J : Oracle K r B} {v : Env B}

/-- 即使取本行，第二次加上同一掩码也不改变真值。 -/
theorem twice (T : Oracle K r B) (i : Fin r) (a : Fin (i.val+1)) (t : Time K B) :
    earlier (earlier T i t) a t = earlier T (R5HighAux.index i a) t := by
  funext k u y
  apply propext
  simp only [earlier,Fin.ext_iff,R5HighAux.index]
  refine ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,?_,h.2⟩⟩
  intro e
  exact h.1 (by omega)

def fetch {a i : Fin r} (l : a ≤ i) (p : Code K (a.val+1)) (d : ℕ) : Code K (i.val+1) :=
  (removeMask (⟨a.val,Nat.lt_succ_of_le l⟩ : Fin (i.val+1)) p (off K d)).choose

theorem fetch_eval (T : Oracle K r B) {a i : Fin r} (l : a ≤ i) (p : Code K (a.val+1))
    {d : ℕ} {t : Time K B} (h : digits B t = v ∘ off K d) :
    (fetch l p d).eval (earlier T i t) v ↔ p.eval (earlier T a t) v := by
  let k : Fin (i.val+1) := ⟨a.val,Nat.lt_succ_of_le l⟩
  rw [fetch,(removeMask k p (off K d)).choose_spec _ _ t h,twice]
  rfl

def move (K : ℕ) := Hist.cons (0+(K+1)) (Hist.cons (1+(K+1)) (putBase K (K+1+2)))

theorem move_eval (s t : Time K B) (x z : Obj B) (j : Num B.V) :
    push s (args j x t z) ∘ move K = args j x s z := by
  have h : args j x t z (K+1+2) = z := by simp [args,Hist.cons,R5HighBody.base,inputs]
  funext k
  rcases k with _|_|k
  · exact tail s _ 0
  · exact tail s _ 1
  exact congrFun (putBase_eval s h) k

def safe (cost : Active.Registry K n) : Active.Registry K n := fun i h e =>
  .both (reindex (Active.middle e) Nat.succ) (cost i h e)

def high (cost : Active.Registry K n) (i : Fin (n+6)) : Code K (i.val+1) :=
  Active.someRow (n+2) fun h => Active.gate (priceIndex h ≤ i) fun l =>
    (allVec ((due (priceIndex h) i (2+(K+1))).both
      (fetch l (reindex (cost _ h rfl) (move K)) (2+(K+1)))).neg (K+1)).neg

theorem high_eval (T : Oracle K (n+6) B) (cost : Active.Registry K n) (i : Fin (n+6))
    (t : Time K B) (j : Num B.V) (x z : Obj B) :
    (high cost i).eval (earlier T i t) (args j x t z) ↔
      ∃ h : Fin (n+2), ∃ s : Time K B,
        toLex (priceIndex h,R5HighEmbed.encode B K (toLex (s,true))) ≤ toLex (i,t) ∧
        (cost _ h rfl).eval (earlier T (priceIndex h) t) (args j x s z) := by
  rw [high,Active.someRow_eval]
  refine exists_congr fun h => ?_
  rw [Active.gate_eval]
  have eq (l : priceIndex h ≤ i) (s : Time K B) :=
    fetch_eval T l (reindex (cost _ h rfl) (move K)) (lift s t (args_digits j x t z))
  have d (s : Time K B) := due_eval (J:=earlier T i t) (priceIndex h) i (head s (args j x t z))
    (lift s t (args_digits j x t z))
  simp only [someTime,R5HighBody.both_eval,d,eq,reindex_eval,move_eval]
  exact ⟨fun ⟨_,p⟩ => p,fun ⟨s,a,p⟩ =>
    ⟨(Prod.Lex.le_iff.mp a).elim le_of_lt (fun l => l.1.le),s,a,p⟩⟩

local instance : LinearOrder (Num B.V) := numOrder B.H
variable [Zero (Num B.V)] {z : Obj B} {e : Entry B.H K n z} (f : Fees (B:=B) e)
    (T : Obj B → Oracle K (n+6) B) {cost : Active.Registry K n}

def Positive (u : (f.book T).grid.E) (x : Obj B) (j : Num B.V) :=
  ∃ p, (j < f.tar.len x ∧ f.tar.cost f.ranks x j = toLex (.inr p)) ∧
    (f.book T).grid.slot (toLex (.inr p)) true ≤ u.val

theorem after {u : (f.book T).grid.E} {x : Obj B} {j : Num B.V} (h : Positive f T u x j) :
    (f.book T).grid.mid < u := by
  obtain ⟨p,_,a⟩ := h
  exact ((f.book T).grid.high_gt p true).trans_le a

theorem safe_eval (read : Active.Reads (f.book T) cost z) (u : (f.book T).grid.E)
    (x : Obj B) (j : Num B.V) :
    (high (safe cost) (ofLex u.val).1).eval (earlier (T z) (ofLex u.val).1 (ofLex u.val).2)
      (args j x (ofLex u.val).2 z) ↔ (f.book T).middle x ∧ Positive f T u x j := by
  rw [high_eval]
  have h (a : Fin (n+2)) (s : Time K B) :
      (safe cost _ a rfl).eval (earlier (T z) (priceIndex a) (ofLex u.val).2) (args j x s z) ↔
        (f.book T).middle x ∧ j < f.tar.len x ∧ f.tar.cost f.ranks x j = toLex (.inr (toLex (a,s))) := by
    rw [safe,R5HighBody.both_eval,reindex_eval]
    change (Code.eval _ (Hist.cons x (R5HighBody.base s z)) (Active.middle (h:=a) rfl) ∧ _) ↔ _
    rw [Active.middle_eval]
    exact and_congr_right fun m => read _ _ rfl _ _ _ m _
  simp only [h,Prod.mk.eta,toLex_ofLex]
  constructor
  · rintro ⟨a,s,l,m,p⟩
    exact ⟨m,toLex (a,s),p,l⟩
  rintro ⟨m,p,d,l⟩
  obtain ⟨⟨a,s⟩,rfl⟩ := toLex.surjective p
  exact ⟨a,s,l,m,d⟩

end
end R5HighPoint
