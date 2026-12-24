import R5KRankBlock

/-! The old references of the entire physical block lie on the root's one-key chain. -/
set_option autoImplicit false
namespace R5KRank
open BTBMS BTBMS.Scan BTBMS.Closure R4Forest

def one : List (WithTop Key) := [↑(Tree.empty : Key)]

def Old (E : Forest) (a : ColAddr) (q : Nat) : Prop :=
  ∃ p, resp E (actualKeys E) a one = some p ∧ Path E (actualKeys E) a one p q

variable {E : Forest} {a c : ColAddr} {i m q : Nat}

theorem one_noninc : Noninc one := by simp [Noninc,one]

theorem first_cut (h : (parents E c)[0]? = some m) : one ≤ cutQuery (actualKeys E c) 1 := by
  rw [parents_getElem?,Option.map_eq_some_iff] at h
  obtain ⟨x,hx,_⟩ := h
  obtain ⟨col,hc,hi⟩ := Tree.colAt_of_entryAt hx
  cases col with
  | nil => cases hi
  | cons y ys =>
    have small : (Tree.empty : Key) ≤ relKey (c.num 0) y.2 := by
      by_cases eq : y.2 = Tree.empty
      · rw [eq]; exact le_rfl
      · exact (relKey_empty_lt (a := 0) (Forest.empty_lt eq)).le
    change one ≤ nu ((actualKeys E c).take 1)
    rw [actualKeys,hc,Option.getD_some,List.map_cons,List.take_succ_cons,List.take_zero]
    rw [nu_of_noninc (by simp [Noninc])]
    rw [← not_lt]
    intro lt
    rcases List.cons_lt_cons_iff.mp lt with bad | ⟨_,bad⟩
    · exact (WithTop.coe_le_coe.mpr small).not_gt bad
    · exact List.not_lt_nil _ bad

/-- Read a parent later in the row by a fixed query below the next cut. -/
theorem row_path {j : Nat} {W : List (WithTop Key)} (src : InL E) (hW : Noninc W) (le : j ≤ i)
    (hm : (parents E c)[j]? = some m) (hq : (parents E c)[i]? = some q)
    (small : j < i → W ≤ cutQuery (actualKeys E c) (j+1)) : Path E (actualKeys E) c W m q := by
  induction i generalizing q with
  | zero => obtain rfl := Nat.eq_zero_of_le_zero le; rw [hm] at hq; cases hq; exact .refl
  | succ i ih =>
    rcases le.eq_or_lt with rfl | lt
    · rw [hm] at hq; cases hq; exact .refl
    have hlen := (List.getElem?_eq_some_iff.mp hq).1
    have prev := List.getElem?_eq_getElem (show i < (parents E c).length by omega)
    have edge := src.2.2.2.1 c (mem_colAddrs_of_parents hq) (i+1) q hq
    simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, prev, Option.getD_some] at edge
    exact (ih (by omega) prev (fun _ => small lt)).trans (path_nesting_path src.1 src.2.2.2.1 c
      hW (cutQuery_noninc _ _) ((small lt).trans (cutQuery_mono _ (by omega))) edge)

theorem prior_path (src : InL E) (hq : (parents E c)[i]? = some q) :
    ∃ m, (parents E c)[0]? = some m ∧ Path E (actualKeys E) c one m q := by
  have len := (List.getElem?_eq_some_iff.mp hq).1
  have hm := List.getElem?_eq_getElem (show 0 < (parents E c).length by omega)
  exact ⟨_,hm,row_path src one_noninc (Nat.zero_le i) hm hq (fun _ => first_cut hm)⟩

theorem root_support (src : InL E) (hq : (parents E a)[i]? = some q)
    (keep : cursor (actualKeys E a) one ≤ i) : Old E a q := by
  let j := cursor (actualKeys E a) one
  have len : j < (parents E a).length := lt_of_le_of_lt keep (List.getElem?_eq_some_iff.mp hq).1
  have keylen : j < (actualKeys E a).length := by simpa [parents,actualKeys] using len
  have hm := List.getElem?_eq_getElem len
  exact ⟨_,(Scan.resp_eq_parents ..).trans hm,row_path src one_noninc keep hm hq
    (fun _ => ((cursor_spec _ _ one_noninc).2 keylen).le)⟩

private theorem first_under (h : Under E a c) (ne : c ≠ a) (hm : (parents E c)[0]? = some m) :
    ∃ p, c.resolve 0 m = some p ∧ Under E a p := by
  rcases Relation.ReflTransGen.cases_head h with eq | ⟨p,hp,tail⟩
  · exact (ne eq).elim
  rw [up,hm,Option.bind_some] at hp
  exact ⟨p,hp,tail⟩

/-- Descend by the visible number. Replacing a one-key response by the path
from that column's first parent keeps every later edge on the same actual stack. -/
theorem trace_old (src : InL E) {o : ColAddr} (ho : c.resolve 0 m = some o)
    (under : Under E a o) (early : q < a.num 0) (path : Path E (actualKeys E) c one m q) :
    Old E a q := by
  induction m using Nat.strong_induction_on generalizing o with
  | h m ih =>
    have om := ColAddr.resolve_num ho
    rcases Relation.ReflTransGen.cases_head path with eq | ⟨y,edge,tail⟩
    · have := under.le; omega
    have lt := edge_lt src.1 edge
    obtain ⟨u,hu,reply⟩ := edge
    obtain rfl := Option.some.inj (hu.symm.trans ho)
    have same (z) (hz : z < m) := ColAddr.resolve_of_resolve_lt ho hz
    by_cases root : u = a
    · subst u
      exact ⟨_,reply,(path_congr_stack src.1 same lt).mpr tail⟩
    rw [Scan.resp_eq_parents] at reply
    obtain ⟨p,hp,walk⟩ := prior_path src reply
    obtain ⟨o,vis,below⟩ := first_under under root hp
    have pm : p < m := (parent_lt_num src.1 hp).trans_eq om
    rw [same p pm] at vis
    exact ih p pm vis below (((path_congr_stack src.1 same pm).mp walk).trans tail)

/-- Lemma 4.1, including every column in every retained height. -/
theorem support (src : InL E) (mem : c ∈ blockCols E a) (hq : (parents E c)[i]? = some q)
    (early : q < a.num 0) (kept : c = a → cursor (actualKeys E a) one ≤ i) : Old E a q := by
  by_cases root : c = a
  · subst c; exact root_support src hq (kept rfl)
  obtain ⟨_,hp,path⟩ := prior_path src hq
  obtain ⟨_,vis,under⟩ := first_under (block_mem.mp mem).2 root hp
  exact trace_old src vis under early path

theorem closed_support (src : InL E) (mem : c ∈ blockCols E a) (hq : (parents E c)[i]? = some q)
    (closed : resp E (actualKeys E) a one = none)
    (kept : c = a → cursor (actualKeys E a) one ≤ i) : a.num 0 ≤ q := by
  by_contra! early
  obtain ⟨_,h,_⟩ := support src mem hq early kept
  rw [closed] at h
  cases h

theorem one_le_query (F : Exit) : one ≤ F.query := by
  have len := (List.getElem?_eq_some_iff.mp F.before).1
  have first := List.getElem?_eq_getElem (show 0 < (parents F.E F.c).length by omega)
  exact (first_cut first).trans (cutQuery_mono _ (Nat.succ_le_succ (Nat.zero_le _)))

theorem sender_support (F : Exit) (mem : c ∈ blockCols F.E a)
    (hq : (parents F.E c)[i]? = some q) (early : q < a.num 0)
    (kept : c = a → cursor (actualKeys F.E a) F.query ≤ i) : Old F.E a q :=
  support F.src mem hq early fun h => (cursor_mono _ one_noninc (cutQuery_noninc _ _)
    (one_le_query F)).trans (kept h)

end R5KRank
