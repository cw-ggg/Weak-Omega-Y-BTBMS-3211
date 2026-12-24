import R5WTerminalPay
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace R5WTerminal
open R5WInternal R5WHistory R5WCode OneY.PairPTO.ACA Encodable Denumerable
open R5WChanges (query)
noncomputable section
variable {N : Type} [LinearOrder N] [Zero N] {W : Nat → N → N → Prop} (R : RawModel W)
  {x s t i : N}

def BareQuery (x : N) := ∀ n < len R (index R x),
  let s := R.right (get R (index R x) n)
  ∀ t < len R s, R.zero < len R (get R s t) → R.right (get R (get R s t) R.zero) = R.zero →
    ∀ i < t, reply R (query R s t R.zero) i = reply R (once R s t) i

theorem bareQuery_pr : Raw.PRPred (fun A x => BareQuery A x) := by
  have p := Raw.PR.id.left
  have v := Raw.PR.id.right
  have s := (get_pr (index_pr.comp p) v).right
  have c := get_pr (s.comp p) v
  have a := args_pr (s.comp p) v c Raw.PR.zero.succ
  have b := once_pr (s.comp p) v
  have f := ((respond_pr.comp ((a.comp p).pair v)).eq (respond_pr.comp ((b.comp p).pair v))).allBound v
  have w := ((Raw.PR.zero.lt (len_pr c)).imp (((get_pr c Raw.PR.zero).right.eq Raw.PR.zero).imp f)).allBound (len_pr s)
  refine (w.allBound (len_pr index_pr)).of_iff ?_
  intro M _ _ V A z
  simp only [BareQuery,query,reply,A.left_pair,A.right_pair]

open TBMS.Native TBMSY.BTBMS.NER.Raw

theorem query_std (s t i : Nat) (h : StdM.zero < len StdM (get StdM s t))
    (e : StdM.right (get StdM (get StdM s t) StdM.zero) = StdM.zero) :
    reply StdM (query StdM s t StdM.zero) i = reply StdM (once StdM s t) i := by
  obtain ⟨c,hc⟩ : ∃ c : Column, encode c = get StdM s t := ⟨_,encode_ofNat _⟩
  rw [← hc,len_col] at h
  obtain ⟨p,d,u⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_length_pos h)
  rw [← hc,get_std,cells_col,u] at e
  change StdM.right (StdM.pair p.1 (encode p.2)) = encode Expr.nil at e
  rw [StdM.right_pair,encode_injective.eq_iff] at e
  rw [query,← hc]
  change reply StdM (encode ((s,t),(encode c,1))) i = reply StdM (encode ((s,t),(encode (.snoc .nil 1 .nil : Column),1))) i
  rw [reply_eq,reply_eq,scan,scan]
  simp only [ofNat_encode,u,List.take_succ_cons,List.take_zero,Column.entries,List.nil_append]
  suffices h : ∀ c : List TBMS.Native.Entry, retain (i+1) (t-i) c [p] = retain (i+1) (t-i) c [(1,.nil)] by rw [h]
  intro c
  induction c with
  | nil => rw [retain,retain]
  | cons a c ih =>
    conv_rhs => rw [retain]
    conv_lhs => rw [retain,e]
    dsimp only;rw [ih]

def queryCheck (n : Nat) : Extra n where
  check A := BareQuery A
  pr := bareQuery_pr
  std _ _ _ _ _ _ h e i _ := query_std _ _ i h e

theorem bare_reply {b : N} (h : BareQuery R x) (ls : Listed R x b s) (lt : t < len R s)
    (a : R.zero < len R (get R s t)) (e : R.right (get R (get R s t) R.zero) = R.zero) (l : i < t) :
    reply R (query R s t R.zero) i = reply R (once R s t) i := by
  obtain ⟨n,u,r⟩ := ls
  have q := h n u
  rw [r] at q;simp only [R.right_pair] at q
  exact q t lt a e i l
end
end R5WTerminal
