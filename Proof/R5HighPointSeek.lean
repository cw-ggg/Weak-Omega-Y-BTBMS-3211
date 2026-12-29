import R5HighPointPrice
import R5HighUpCut

/-! 纯旧式和首次未付查询。 -/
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

def untable (p : Code K 1) : Code K r := Code.rec (motive:=fun _ => Code K r)
  (fun f m w => .basic f m w) (fun _ _ _ => (pureCode K r (Def.top (Set.range slot))).choose.neg)
  (fun _ a => .neg a) (fun _ _ a b => .both a b) (fun _ a => .ex a) p

theorem untable_eval (p : Code K 1) :
    (untable p).eval J v ↔ p.eval (R5HighRoot.Syntax.empty K B) v := by
  induction p generalizing v with
  | basic => rfl
  | read =>
    exact iff_of_false (fun a => a (((pureCode K r (Def.top (Set.range slot))).choose_spec J v).mpr trivial))
      (fun ⟨_,_,h⟩ => h)
  | neg _ a => exact not_congr a
  | both _ _ a b => exact and_congr a b
  | ex _ a => exact exists_congr fun _ => a

def seek (p : Code K r) : Code K r :=
  .both p.neg (allNum (implies (belongs 0 1) (reindex p (Hist.cons 0 (fun k => k+2)))))

local instance : LinearOrder (Num B.V) := numOrder B.H

theorem seek_eval (p : Code K r) (x z : Obj B) (t : Time K B) (j : Num B.V) :
    (seek p).eval J (args j x t z) ↔
      (¬ p.eval J (args j x t z)) ∧ ∀ k, k < j → p.eval J (args k x t z) := by
  rw [seek,R5HighBody.both_eval,allNum_eval]
  refine and_congr Iff.rfl (forall_congr' fun k => ?_)
  rw [implies_eval,belongs_eval,reindex_eval]
  rw [show Hist.cons (num B k) (args j x t z) ∘ Hist.cons 0 (fun k => k+2) = args k x t z by
    funext d; cases d <;> rfl]
  exact Iff.rfl

open BoundedDef HullTriangle in
theorem seek_point {G : Grid K n B} (L : Tariff G) (u : G.E) (x z : Obj B)
    {T : Obj B → Oracle K (n+6) B} (st : Stored B T) (i : Fin (n+6)) (t : Time K B)
    (p : Code K (i.val+1))
    (ok : ∀ j, p.eval (earlier (T z) i t) (args j x t z) ↔
      j < L.len x ∧ G.bill (L.cost x j) ≤ u.val) (j : Num B.V) :
    (seek p).eval (earlier (T z) i t) (args j x t z) ↔ L.point u x = j := by
  have defn : BoundedDef.Def B.V {nat} (L.Stops u x) := by
    obtain ⟨q,m⟩ := removeMask i p (off K 2)
    have a (k : ℕ) : BoundedDef.Term {nat} (fun j => (args j x t z k).val) := by
      rcases k with _|k
      · exact .inl rfl
      exact BoundedDef.Term.const ((Hist.cons x (R5HighBody.base t z) k).val)
    refine (q.bounded st (v:=fun j => args j x t z) (z:=fun _ => z) a (BoundedDef.Term.const _)).neg.congr ?_
    intro k
    exact not_congr ((m _ _ _ (args_digits k x t z)).trans (ok k))
  have ex : ∃ k, L.First u x k := R5WDescent.leastNum B.H defn ⟨L.len x,fun a => lt_irrefl _ a.1⟩
  rw [seek_eval]
  simp only [ok]
  constructor
  · exact fun h => L.unique ⟨h.1,fun k l => not_not.mpr (h.2 k l)⟩
  rintro rfl
  rw [Tariff.point,dif_pos ex]
  exact ⟨ex.choose_spec.1,fun k l => not_not.mp (ex.choose_spec.2 k l)⟩

end
end R5HighPoint
