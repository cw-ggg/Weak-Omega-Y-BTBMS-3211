import R5WHistoryCursorStd
import R5WKeysFlat
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace R5WKeys
open R5WInternal R5WCode TBMS.Native Encodable Denumerable OneY.PairPTO.ACA
open scoped R5WCode R5WBlocks.Standard
noncomputable section
variable {N : Type} [LinearOrder N] [Zero N] {W : ℕ → N → N → Prop} (R : RawModel W)
  {m : ℕ} (D : Decoder m) {f g : Raw.Func}

open R5WMixed
variable {a b c : Raw.Func}

def Painted (t x y : N) := R.left y = R.left x ∧
  ((R.left y = R.S R.one ∧ R.right y = R.S (R5WHistory.diff R (R.pair (R.right x) t))) ∨
   (R.left y ≠ R.S R.one ∧ R.right y = R.zero ∧ R5WHistory.diff R (R.pair (R.right x) t) = R.zero))

def Paint (t x y : N) := len R x = len R y ∧ ∀ k < len R y, Painted R t (get R x k) (get R y k)

theorem painted_pr (p : Raw.PR a) (q : Raw.PR b) (r : Raw.PR c) :
    Raw.PRPred (fun A z => Painted A (a A z) (b A z) (c A z)) := by
  have d := R5WHistory.diff_pr.comp (q.right.pair p)
  have h := r.left.eq Raw.PR.zero.succ.succ
  exact (r.left.eq q.left).and ((h.and (r.right.eq d.succ)).or
    (h.neg.and ((r.right.eq Raw.PR.zero).and (d.eq Raw.PR.zero))))

theorem paint_pr (p : Raw.PR a) (q : Raw.PR b) (r : Raw.PR c) :
    Raw.PRPred (fun A z => Paint A (a A z) (b A z) (c A z)) := by
  have u := Raw.PR.id.left
  have j := Raw.PR.id.right
  have h := painted_pr (p.comp u) (get_pr (q.comp u) j) (get_pr (r.comp u) j)
  refine (((len_pr q).eq (len_pr r)).and (h.allBound (len_pr r))).of_iff ?_
  intro M _ _ V B z
  simp only [Paint,B.left_pair,B.right_pair]

theorem paint_std (t : ℕ) (s : Tape) (h : ∀ w ∈ s, w.1 = 2 ∨ w.2 = 0) :
    Paint StdM t (spool s) (spool (s.map (recolor t))) := by
  simp only [Paint,len_std,spool_cells,List.length_map,true_and,get_std,List.getD_eq_getElem?_getD,List.getElem?_map]
  intro k l
  rw [List.getElem?_eq_getElem l,Option.map_some,Option.map_some,Option.map_some,Option.getD_some,Option.getD_some]
  have q := h s[k] (List.getElem_mem _)
  generalize s[k] = w at *
  change Painted StdM t (StdM.pair w.1 w.2) (StdM.pair w.1 (if w.1 = 2 then w.2 - t + 1 else 0))
  simp only [Painted,StdM.left_pair,StdM.right_pair,R5WHistory.diff_std,
    show StdM.S = Nat.succ from rfl,show StdM.one = 1 from rfl,show StdM.zero = 0 from rfl]
  by_cases e : w.1 = 2
  · simp [e]
  simp [e,q.resolve_left e]

def Rename (t x : N) :=
  let y := norm R (R.pair t x)
  Paint R t (column R x) (column R y) ∧ len R x = len R y ∧
    ∀ i < len R y, (R.left (get R x i) ≤ t → R.left (get R y i) = R.one) ∧
      Paint R t (expr R (R.right (get R x i))) (expr R (R.right (get R y i)))

theorem rename_pr (p : Raw.PR a) (q : Raw.PR b) :
    Raw.PRPred (fun A z => Rename A (a A z) (b A z)) := by
  have v := (show Raw.PR norm from compute_pr _ _).comp (p.pair q)
  have u := Raw.PR.id.left
  have j := Raw.PR.id.right
  have r := get_pr (q.comp u) j
  have s := get_pr (v.comp u) j
  have C : Raw.PR column := compute_pr _ _
  have E : Raw.PR expr := compute_pr _ _
  have h := (((p.comp u).lt r.left).neg.imp (s.left.eq Raw.PR.zero.succ)).and
    (paint_pr (p.comp u) (E.comp r.right) (E.comp s.right))
  refine ((paint_pr p (C.comp q) (C.comp v)).and (((len_pr q).eq (len_pr v)).and
    (h.allBound (len_pr v)))).of_iff ?_
  intro M _ _ V B z
  simp only [Rename,B.left_pair,B.right_pair,not_lt];rfl

theorem rename_std (t x : ℕ) : Rename StdM t x := by
  obtain ⟨c,rfl⟩ : ∃ c : Column, encode c = x := ⟨_,encode_ofNat _⟩
  simp only [Rename,norm_std,column,compute_std,ofNat_encode,norm_tape,len_col,entries_norm,List.length_map]
  refine ⟨paint_std _ _ ?_,trivial,?_⟩
  · intro w h
    obtain ⟨e,_,v⟩ := List.mem_flatMap.mp h
    simp only [List.mem_cons,List.mem_append,List.not_mem_nil,or_false] at v
    rcases v with rfl|v|rfl
    · exact .inl rfl
    · exact plain_traverse _ _ v
    exact .inr rfl
  intro i l
  have u : i < (normC t c).entries.length := by rw [entries_norm,List.length_map];exact l
  rw [get_col c i l,get_col _ i u]
  simp only [entries_norm,List.getElem_map]
  generalize c.entries[i] = w
  change (StdM.left (StdM.pair w.1 (encode w.2)) ≤ t →
    StdM.left (StdM.pair (w.1-t+1) (encode (normE t w.2))) = 1) ∧
    Paint StdM t (expr StdM (StdM.right (StdM.pair w.1 (encode w.2))))
      (expr StdM (StdM.right (StdM.pair (w.1-t+1) (encode (normE t w.2)))))
  rw [StdM.left_pair,StdM.left_pair,StdM.right_pair,StdM.right_pair,expr,compute_std,compute_std,
    ofNat_encode,ofNat_encode,norm_traverse]
  exact ⟨by omega,paint_std _ _ (plain_traverse _)⟩
end
end R5WKeys
