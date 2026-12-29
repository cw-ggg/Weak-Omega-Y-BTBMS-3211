import R5HighLowBareCopy

/-! 精确序号父链在接缝和内部同时搬运。 -/
set_option autoImplicit false
namespace R5HighLow.Bare
open TBMS.Native TBMSY.BTBMS.NER TBMSY.BTBMS.NER.Raw Relation
open WeakE.Cover (slide slide_zero)
variable {X Y : Rows} {c i j p x b n d : ℕ} {q s r : List ℕ}

structure Cut (X Y : Rows) (q : List ℕ) (x c n : ℕ) : Prop where
  left : c < x
  len : X.length = x
  size : Y.length = x + n*(x-c)
  same : ∀ i, i < x → Y[i]? = X[i]?
  inside : ∀ b, b < n → ∀ i, c < i → i < x → Y[slide x c (b+1) i]? =
    X[i]?.map (List.map (slide x c (b+1)))
  seam : ∀ b, b < n → ∀ s, X[c]? = some s →
    Y[x+b*(x-c)]? = some (q.map (slide x c b) ++ s.drop q.length)

theorem build (q : List ℕ) (len : X.length = x) (lt : c < x) (n : ℕ) :
    ∃ Y, Raw.Step (tree Y) (tree (X ++ [q ++ [c]])) ∧ Cut X Y q x c n := by
  let H := X.drop (c+1)
  have hc : c < X.length := lt.trans_eq len.symm
  let s := X[c]
  have e : X = X.take c ++ s :: H := by
    unfold s H
    rw [← List.drop_eq_getElem_cons hc,List.take_append_drop]
  have gap : H.length + 1 = x-c := by unfold H; rw [List.length_drop]; omega
  let Y := X ++ copies c (x-c) q s H 0 n
  refine ⟨Y,⟨by rw [snoc]; simp,n,expand q e (List.length_take_of_le hc.le) gap n⟩,
    lt,len,by simp [Y,copies_length gap,len],fun i l => List.getElem?_append_left (by omega),?_,?_⟩
  · intro b hb i l h
    let k := i-c-1
    have a : slide x c (b+1) i = x + (b*(x-c)+(k+1)) := by
      rw [slide,OmegaY.Expansion.copiedKeyColumn,if_neg (by omega),Nat.succ_mul]
      unfold k; omega
    rw [a,List.getElem?_append_right (by omega),len,Nat.add_sub_cancel_left,
      copies_get gap hb (by unfold k; omega),block,List.getElem?_cons_succ,List.getElem?_map]
    unfold H
    rw [List.getElem?_drop,show c+1+k=i by unfold k; omega]
    rfl
  · intro b hb t eq
    have he : t = s := Option.some.inj (eq.symm.trans (List.getElem?_eq_getElem hc))
    rw [he,List.getElem?_append_right (by omega),len,Nat.add_sub_cancel_left,
      ← Nat.add_zero (b*(x-c)),copies_get gap hb (by omega),block,List.getElem?_cons_zero]
    rfl

theorem drop_last (g : Good (X ++ [r])) : Good X :=
  R4Prefix.generated g (R4Prefix.columns g (by rw [columns,columns,List.map_append]; simp))

theorem prepare (g : Good (X ++ [r])) (len : X.length = x) (lt : c < x)
    (t : Trail (X ++ [r]) d x c) :
    ∃ q, q <+: r ∧ q.length = d ∧ R4Prefix.Path (tree (X ++ [q ++ [c]])) (tree (X ++ [r])) := by
  rcases t.cases_head with eq | ⟨p,⟨u,e,h⟩,path⟩
  · omega
  rw [← len,List.getElem?_concat_length] at e
  obtain rfl := Option.some.inj e
  obtain ⟨l,f⟩ := List.getElem?_eq_some_iff.mp h
  let q := r.take d
  have a : q.length = d := List.length_take_of_le l.le
  refine ⟨q,List.take_prefix _ _,a,?_⟩
  have hp : p < X.length := earlier g (show Jump (X ++ [r]) d X.length p from
    ⟨_,List.getElem?_concat_length,h⟩)
  have tail := keep path g hp
  have first : R4Prefix.Path (tree (X ++ [q ++ [p]])) (tree (X ++ [r])) := by
    unfold Good at g
    rw [snoc] at g
    rw [snoc,snoc]
    apply R4Prefix.heads g (by rw [push]; simp)
    rw [entries,entries]
    apply List.IsPrefix.map
    rw [← f,show q = r.take d from rfl,← List.take_succ_eq_append_getElem l]
    exact List.take_prefix _ _
  clear lt t path
  induction tail with
  | refl => exact first
  | tail _ edge ih => exact (one (q:=q) (R4Prefix.generated g ih) (a.symm ▸ edge)).trans ih

variable (cut : Cut X Y q x c n) (g : Good (X ++ [q ++ [c]]))
include cut

theorem shell (hb : b < n) (lt : j < q.length) :
    Jump Y j (x+b*(x-c)) (slide x c b q[j]) := by
  have l : c < X.length := cut.left.trans_eq cut.len.symm
  refine ⟨_,cut.seam b hb _ (List.getElem?_eq_getElem l),?_⟩
  rw [List.getElem?_append_left (by simpa using lt),List.getElem?_map,List.getElem?_eq_getElem lt]
  rfl

include g in
theorem transport (hb : b ≤ n) (hi : i < x) (path : Trail X j i p) :
    Trail Y j (slide x c b i) (slide x c b p) := by
  have gx := drop_last g
  induction b generalizing i p with
  | zero =>
    rw [slide_zero]
    apply send (f:=id) gx path hi
    rintro a z l ⟨s,e,h⟩
    exact .single ⟨_,(cut.same _ l).trans e,h⟩
  | succ b ih =>
    apply send gx path hi
    intro a z l edge
    have az := earlier gx edge
    obtain ⟨s,e,h⟩ := edge
    rcases lt_trichotomy a c with ac|rfl|ca
    · rw [show slide x c (b+1) a = a from if_pos ac,
        show slide x c (b+1) z = z from if_pos (az.trans ac)]
      exact .single ⟨_,(cut.same _ l).trans e,h⟩
    · have mark : slide x a (b+1) a = x+b*(x-a) := by
        rw [slide,OmegaY.Expansion.copiedKeyColumn,if_neg (lt_irrefl _),Nat.succ_mul]; omega
      rw [mark,show slide x a (b+1) z = z from if_pos az]
      rcases lt_or_ge j q.length with low|high
      · have first : Jump (X ++ [q ++ [a]]) j X.length q[j] := by
          refine ⟨_,List.getElem?_concat_length,?_⟩
          rw [List.getElem?_append_left low,List.getElem?_eq_getElem low]
        have ctl : Jump (X ++ [q ++ [a]]) q.length X.length a :=
          ⟨_,List.getElem?_concat_length,List.getElem?_concat_length⟩
        have t := after_first first (lower_jump g ctl low.le) (earlier g ctl)
        have u := keep t g (earlier g first)
        have v := (earlier g first).trans_eq cut.len
        have last := ih (Nat.le_of_succ_le hb) v (u.tail (show Jump X j a z from ⟨_,e,h⟩))
        rw [show slide x a b z = z from if_pos az] at last
        exact last.head (shell cut hb low)
      · refine .single ⟨_,cut.seam b hb _ e,?_⟩
        rw [List.getElem?_append_right (by simpa using high),List.length_map,List.getElem?_drop,
          Nat.add_sub_of_le high,h]
    · refine .single ⟨_,(cut.inside b hb _ ca l).trans (by rw [e]; rfl),?_⟩
      rw [List.getElem?_map,h]; rfl

include g in
theorem endpoint (hb : b < n) (gr : Good (X ++ [r])) (pre : q <+: r) (low : j < q.length)
    (path : Trail (X ++ [r]) j x p) (lt : p < x) :
    Trail Y j (x+b*(x-c)) (slide x c b p) := by
  have h : Jump (X ++ [r]) j x q[j] := by
    obtain ⟨t,e⟩ := pre
    refine ⟨r,by rw [← cut.len]; exact List.getElem?_concat_length,?_⟩
    rw [← e,List.getElem?_append_left low,List.getElem?_eq_getElem low]
  have l := earlier gr h
  have t := keep (after_first h path lt) gr (l.trans_eq cut.len.symm)
  exact (transport cut g hb.le l t).head (shell cut hb low)
end R5HighLow.Bare
