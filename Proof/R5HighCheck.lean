import R5HighCheckPrefix
import R5HighUpNamed

/-! 在终词的完整列清单上检查每个附高及其达到顶界的次数。 -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace R5HighCheck
open TBMS.Native R4Validity R5WCode R5WColors
open OneY.PairPTO.ACA Encodable Denumerable
open Primrec (fst snd const)

def tally (k : ℕ) (p : ℕ × Column) :=
  p.2.entries.foldr (fun e s => if e.2 = capWord k p.1 then s+1 else s) 0

def inspect (k m : ℕ) (p : ℕ × Column) :=
  (p.2.entries.all fun e => decide (¬ TBMS.Native.cmp (capWord k p.1) e.2 = .lt)) &&
  decide (tally k p ≤ m)

def accept (k m i : ℕ) := (rows (ofNat Expr i)).all (inspect k m) = true

theorem pr_tally (k : ℕ) : Primrec (tally k) := by
  apply Primrec.list_foldr (h := fun p e => if e.1.2 = capWord k p.1 then e.2+1 else e.2)
    (pr_entries.comp snd) (const 0)
  exact .mk (Primrec.ite (Primrec.eq.comp (snd.comp (fst.comp snd))
    ((pr_capWord k).comp (fst.comp fst))) (Primrec.succ.comp (snd.comp snd)) (snd.comp snd))

theorem pr_inspect (k m : ℕ) : Primrec (inspect k m) :=
  Primrec.and.comp (pr_all (f := fun p e => decide (¬ TBMS.Native.cmp (capWord k p.1) e.2 = .lt))
    (pr_entries.comp snd) (.mk (Primrec.eq.comp (pr_cmp.comp ((pr_capWord k).comp (fst.comp fst))
      (snd.comp snd)) (const Ordering.lt)).not.decide)) (Primrec.nat_le.comp (pr_tally k) (const m)).decide

theorem pr_accept (k m : ℕ) : PrimrecPred (accept k m) :=
  Primrec.eq.comp (pr_all (f := fun _ => inspect k m) (pr_rows.comp (Primrec.ofNat Expr))
    (.mk ((pr_inspect k m).comp snd))) (const true)

theorem tally_eq (k b : ℕ) (c : Col) : tally k (b,col c) = tops k b c := by
  have eq (X : BTBMS.Forest) : enc X = capWord k b ↔ BTBMS.relKey b X = cap k := by
    rw [capWord,enc_injective.eq_iff,← stack_key b,(BTBMS.relKey_injective b).eq_iff]
  simp only [tally,entries,tops,keys]
  induction c with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons,List.foldr_cons,List.map_cons,List.count_cons,ih]
    simp only [cell,eq,beq_iff_eq]
    split <;> simp_all

theorem inspect_iff (k m b : ℕ) (c : Col) : inspect k m (b,col c) = true ↔ Row k m b c := by
  rw [inspect,Bool.and_eq_true,decide_eq_true_eq,tally_eq,entries,List.all_eq_true,
    List.forall_mem_map,Row]
  refine and_congr ?_ Iff.rfl
  refine forall_congr' fun x => forall_congr' fun _ => ?_
  rw [decide_eq_true_eq,← stack_key b,← not_lt,BTBMS.relKey_lt_iff,← R4Validity.lt_iff]
  rfl

noncomputable def program (K n : ℕ) : R5KProgram.BitTest (fun i _ => accept (K+1) (n+1) i) :=
  Classical.choice (R5KProgram.bitTest ((pr_accept (K+1) (n+1)).comp fst))

noncomputable def t (K n : ℕ) : ℕ := indexOf (program K n).program

theorem spec (K n : ℕ) (E : BTBMS.Forest) :
    standard (t K n) (encode (enc E)) (encode (enc E)) ↔ Good (K+1) (n+1) 0 E := by
  rw [t,(program K n).std,accept,ofNat_encode,List.all_eq_true]
  have l := ledger_iff (fun b c => inspect (K+1) (n+1) (b,c) = true) 0 E
  simp only [Nat.zero_add,Prod.mk.eta,inspect_iff] at l
  exact l

theorem checked (K n : ℕ) : R5HighUp.checked (K+1) n (t K n) :=
  fun x le => (spec _ _ _).mpr (closed K n x le)

open OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin Reduct in
theorem terminal {B : HeadClock.OldDef.Base} {K n : ℕ} (h : R5HighUp.Checks B (K+1) n)
    {x : Num B.V} (e : R5HighUp.terminal (K+1) n (Eliminate.relation B.H) x) :
    Eliminate.relation B.H (t K n) x x := h _ (checked K n) x e

end R5HighCheck
