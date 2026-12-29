import R5HighPriceEvents

/-! 对任一旧码比较式，在旧部量化闭前段、严格关系图与秩见证。 -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace R5HighBills
open OmegaY.PTO.Gap Thin Reduct HeadClock HeadClock.OldDef Function
open R5HighBody R5HighAux.Old OneY.PairPTO.ACA
noncomputable section
variable {B : Base} {K r : ℕ} {J : Oracle K r B} {v : Env B}

/-- 旧码间的小于等于关系允许部分定义域。 -/
def Score (L : Obj B → Obj B → Prop) (x y : Obj B) :=
  ∃ s r, ((∀ t, Mem (part B.V) t s ↔ L t x) ∧
    (∀ u v, Graph.Entry (part B.V) r u v ↔ Mem (part B.V) u s ∧ Mem (part B.V) v s ∧
      L u v ∧ u ≠ v)) ∧ SetRank.Value (part B.V) s r x y

def every (p : Code K r) := p.neg.ex.neg

theorem every_eval (p : Code K r) : (every p).eval J v ↔ ∀ x, p.eval J (Hist.cons x v) :=
  (not_congr (ex_eval p.neg)).trans (not_exists.trans (forall_congr' fun _ => not_not))

def same (p q : Code K r) := (implies p q).both (implies q p)

theorem same_eval (p q : Code K r) : (same p q).eval J v ↔ (p.eval J v ↔ q.eval J v) := by
  rw [same,R5HighBody.both_eval,implies_eval,implies_eval]
  exact iff_iff_implies_and_implies.symm

def entry (f i j : ℕ) : Code K r :=
  (pureCode K r (Def.entry (slot_term f) (slot_term i) (slot_term j))).choose

theorem entry_eval (f i j : ℕ) : (entry f i j).eval J v ↔ Graph.Entry (part B.V) (v f) (v i) (v j) :=
  (pureCode K r (Def.entry (slot_term f) (slot_term i) (slot_term j))).choose_spec J v

def apart (i j : ℕ) : Code K r := (pureCode K r (Def.eq (slot_term i) (slot_term j)).neg).choose

theorem apart_eval (i j : ℕ) : (apart i j).eval J v ↔ v i ≠ v j :=
  (pureCode K r (Def.eq (slot_term i) (slot_term j)).neg).choose_spec J v

def value (s r' x y : ℕ) : Code K r :=
  .basic (SetRank.value 5) (SetRank.value_matrix 5)
    (fun i => if i = 6 then s else if i = 7 then r' else if i = 0 then x else y)

theorem value_eval (s r' x y : ℕ) : (value s r' x y).eval J v ↔
    SetRank.Value (part B.V) (v s) (v r') (v x) (v y) := by
  let f := fun i : ℕ => if i = 6 then s else if i = 7 then r' else if i = 0 then x else y
  exact SetRank.value_real (σ:=v ∘ f) 5 (by decide)

def pairSlots (i j : ℕ) := Hist.cons i (Hist.cons j id)

def score (le : Code K r) : Code K r :=
  .ex (.ex (.both (.both
    (every (same (belongs 0 2) (reindex le (pairSlots 0 3))))
    (every (every (same (entry 2 1 0) (.both (belongs 1 3) (.both (belongs 0 3)
      (.both (reindex le (pairSlots 1 0)) (apart 1 0)))))))) (value 1 0 2 3)))

theorem score_eval {le : Code K r} {L : Obj B → Obj B → Prop}
    (h : ∀ w : Env B, le.eval J w ↔ L (w 0) (w 1)) :
    (score le).eval J v ↔ Score L (v 0) (v 1) := by
  simp only [score,ex_eval,R5HighBody.both_eval,every_eval,same_eval,belongs_eval,entry_eval,apart_eval,
    value_eval,reindex_eval,h,comp_apply,pairSlots,Hist.cons,Score]

end
end R5HighBills
