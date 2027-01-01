import R5ZCantorHeadOrder
/-! The constraints for a named layer refer only to raw lexicographic order, with ties allowed. -/
set_option autoImplicit false
set_option maxHeartbeats 1900000
namespace R5Z.Cantor.Named
open R5Z.ChargeLabel (Layer Valid table)
open R5Z.Cantor.Small (score)
open Ordinal hiding zero
open scoped Ordinal
variable {H α : Type} [LinearOrder H] [LinearOrder α]
variable {C : Codec α} {N : Names α} {w : Books H α}
variable {s t : Named H α} {a b c : Layer} {i j m : ℕ} {h : H}

def Next (h : H) (s : Named H α) : Named H α → Prop
  | .tail _ => True
  | .node j t _ => j < h ∨ (j = h ∧ (t = s ∨ Before t s))

inductive Ordered : Named H α → Prop where
  | tail (x : α) : Ordered (.tail x)
  | node {h : H} {s t} (kids : Ordered s) (rest : Ordered t)
      (cap : ∀ k ∈ heads s, k ≤ h) (next : Next h s t) : Ordered (.node h s t)

theorem under_mono {o p : Ordinal.{0}} (v : (table m).Under o a) (l : o ≤ p) :
    (table m).Under p a := by
  induction v with
  | low => exact .low _
  | tree g _ ih => exact .tree (g.trans l) ih

namespace BookOrder
variable (p : BookOrder C N w)
include p

theorem cap (v : Matched C N w s a) (e : Table.number w.high h = some i) :
    (∀ j ∈ Charge.trace a, j ≤ i) ↔ ∀ k ∈ heads s, k ≤ h := by
  have t := (Table.lookup p.high).mp e
  constructor
  · intro g k u
    have q : ∃ j : ℕ, w.high[j]? = some k := by
      have y : ∀ {s : Named H α} {a : Layer}, Assigned C w s a → ∀ k ∈ heads s, k ∈ w.high := by
        intro s a r
        induction r with
        | tail => exact fun _ m => (List.not_mem_nil m).elim
        | @node h i s t _ _ l _ _ x y =>
          intro k f
          change k ∈ h :: (heads s ++ heads t) at f
          rcases List.mem_cons.mp f with rfl|f
          · exact List.mem_of_getElem? ((Table.lookup p.high).mp l)
          exact (List.mem_append.mp f).elim (x k) (y k)
      exact ⟨_,List.getElem?_idxOf (y v.1 k u)⟩
    obtain ⟨j,f⟩ := q
    exact le_of_not_gt fun l => (g j ((v.1.high p.high j).mpr ⟨k,u,f⟩)).not_gt
      ((Table.lookup_lt p.high t f).mpr l)
  intro g j u
  obtain ⟨k,r,f⟩ := (v.1.high p.high j).mp u
  exact le_of_not_gt fun l => (g k r).not_gt ((Table.lookup_lt p.high t f).mp l)

theorem next (v : Matched C N w s a) (r : Matched C N w t b)
    (e : Table.number w.high h = some i) (kids : Valid w.old.length a)
    (rest : Valid w.old.length b) (cap : ∀ k ∈ Charge.trace a, k ≤ i) :
    (table w.old.length).Under (score (w.old.length+i) + (table w.old.length).val a) b ↔
      Next h s t := by
  cases t with
  | tail => cases r.1;exact iff_of_true (.low _) trivial
  | node k t u =>
    obtain ⟨j,d,f,rfl,g,z,_⟩ := r.split
    cases rest with
    | tree left _ bnd under =>
      have lt := Table.lookup_lt p.high ((Table.lookup p.high).mp g) ((Table.lookup p.high).mp e)
      constructor
      · intro y
        cases y with
        | tree a' _ =>
          rcases lt_trichotomy j i with l|rfl|l
          · exact .inl (lt.mp l)
          · have eq : k = h := Option.some.inj (((Table.lookup p.high).mp g).symm.trans
              ((Table.lookup p.high).mp e))
            refine .inr ⟨eq,?_⟩
            rcases trichotomy t s with q|q|q
            · exact .inr q
            · exact .inl q
            exact (a'.not_gt (add_lt_add_right ((p.order v z kids left).mp q) _)).elim
          exact (a'.not_gt ((inner_lt l kids cap).trans_le le_self_add)).elim
      intro q
      suffices l : score (w.old.length+j) + (table w.old.length).val d ≤
          score (w.old.length+i) + (table w.old.length).val a from .tree l (under_mono under l)
      rcases q with l|⟨rfl,l⟩
      · exact ((inner_lt (lt.mpr l) left bnd).trans_le le_self_add).le
      obtain rfl := Option.some.inj (g.symm.trans e)
      rcases l with rfl|l
      · rw [v.unique z]
      exact (add_lt_add_right ((p.order z v left kids).mp l) _).le

end BookOrder
end R5Z.Cantor.Named
