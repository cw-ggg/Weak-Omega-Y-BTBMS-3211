import R5WSmallLettersRoot
import R5WPricesStrip

set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace R5WSmallLetters
open BTBMS BTBMS.Scan BTBMS.Closure R5KRank R5WBodies R4Validity
noncomputable section
variable {E : Forest} {e : EntryAddr} {j k : Nat} {a c : ColAddr} {r : Nat}

variable {xs : Column} {cs : List Column} {H : Forest} {z : Cell}
  (std : IsStd E) (atH : E.entryAt e = some z)
  (cols : z.2.cols = List.replicate j (R5WColors.pair (e.col.num 0)) ++ cs)
  (shape : R5WColors.SmallRoot (e.col.num 0) ((e.col.num 0,.empty)::xs))
  (start : cs[0]? = some ((e.col.num 0,.empty)::xs))

include atH cols in
theorem restore {u : Column} (h : cs[k]? = some u) : E.colAt (place e (j+k)) = some u := by
  rw [place,Tree.colAt,Tree.forestAt_heightPath,Tree.heightAt,atH,Option.map_some,Option.bind_some,cols,
    List.getElem?_append_right (by simp),List.length_replicate,Nat.add_sub_cancel_left]
  exact h

include std atH cols shape start in
theorem suffix {p : EntryAddr} {x : Cell} (h : (Tree.node cs).entryAt p = some x)
    (lt : x.1 < e.col.num 0) : SecondAt (e.col.num 0) xs x.1 := by
  have a : E.colAt (place e j) = some ((e.col.num 0,.empty)::xs) := restore atH cols start
  have hit {c : ColAddr} {k i : Nat} {u : Column} (v : cs[k]? = some u)
      (w : c ∈ blockCols E (place e (j+k))) (q : E.entryAt ⟨c,i⟩ = some x) :=
    early std shape a (Nat.le_add_right j k)
      ((Tree.mem_colAddrs_iff ..).mpr (by rw [restore atH cols v];rfl)) w
      (show (parents E c)[i]? = some x.1 by rw [parents_getElem?,q]; rfl) lt
  obtain ⟨⟨π,k⟩,i⟩ := p
  cases π with
  | nil =>
    rw [entryAt_nil_D3] at h
    obtain ⟨u,v,w⟩ := Option.bind_eq_some_iff.mp h
    have t := restore atH cols v
    exact hit v (block_mem.mpr ⟨(Tree.mem_colAddrs_iff ..).mpr (by rw [t];rfl),.refl⟩)
      (i := i) (by rw [Tree.entryAt,t];exact w)
  | cons z' π =>
    obtain ⟨t,s⟩ := z'
    rw [entryAt_cons_D3] at h
    obtain ⟨u,v,w⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨d,hd,slot⟩ := Option.bind_eq_some_iff.mp v
    let b : ColAddr := ⟨e.heightPath ++ (j+t,s)::π,k⟩
    have q : E.entryAt ⟨b,i⟩ = some x := by
      have here := restore atH cols hd
      unfold place Tree.colAt at here
      obtain ⟨⟨gs⟩,atG,l⟩ := Option.bind_eq_some_iff.mp here
      simp only [Tree.entryAt,Tree.colAt,b,Tree.forestAt_append,atG,Option.bind_some]
      change (Tree.node gs).entryAt ⟨⟨(j+t,s)::π,k⟩,i⟩ = some x
      change gs[j+t]? = some d at l
      rw [entryAt_cons_D3,l,Option.bind_some,slot,Option.bind_some];exact w
    have mb := mem_colAddrs_of_parents (E := E) (o := b)
      (show (parents E b)[i]? = some x.1 by rw [parents_getElem?,q]; rfl)
    have ma := (Tree.mem_colAddrs_iff E (place e (j+t))).mpr (by rw [restore atH cols hd];rfl)
    exact hit hd ((inner_iff (j := j+t) (m := s) (xs := π) (std_inL std) rfl mb).mpr
      ⟨le_rfl,row_stop (std_inL std) ma⟩) q

open R5WKeys R5WPrices R5WCode

theorem prefix_no (r j : Nat) (w : Token) (h : w ∈ traverse (capWord j r)) : w.2 = 0 ∨ r < w.2 := by
  induction j with
  | zero => rw [capWord,R5WColors.stack,List.replicate_zero,enc_node,traverse_eq] at h; cases h
  | succ j ih =>
    rw [R5WPrices.cap_step,List.mem_append] at h
    rcases h with h|h
    · exact ih h
    simp only [double,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> simp

theorem decompose {r : Nat} (l : H.cols = List.replicate j (R5WColors.pair r) ++ cs) :
    traverse (enc H) = traverse (capWord j r) ++ traverse (enc (.node cs)) := by
  cases H; rw [Tree.cols] at l
  simp only [capWord,R5WColors.stack,traverse_eq,columns,Tree.cols,l,List.map_append,List.flatMap_append]

include std atH cols shape start in
theorem local_bound (w : Token) (h : w ∈ traverse (enc z.2)) (nz : 0 < w.2) (le : w.2 ≤ e.col.num 0) :
    SecondAt (e.col.num 0) xs (w.2-1) := by
  have tag := (plain_traverse _ _ h).resolve_right nz.ne'
  rw [decompose cols,List.mem_append] at h
  obtain ⟨p,x,q,g⟩ := references _ _ (h.resolve_left fun v =>
    ((prefix_no _ _ _ v).resolve_left nz.ne').not_ge le) tag
  rw [g,Nat.add_sub_cancel]
  exact suffix std atH cols shape start q (by omega)
end
end R5WSmallLetters
