import R5WRenderLink

/- 裸首查询的保留列等于原发送者的首切后缀。 -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace R5WRespell
open R5WInternal R5WCode R5WHistory OneY.PairPTO.ACA Encodable Denumerable
open R5WChanges (query kept suffix)
noncomputable section
variable {N : Type} [LinearOrder N] [Zero N] {W : Nat → N → N → Prop} (R : RawModel W)

abbrev cursor (c : N) := if R.right (get R c R.zero) = R.zero then R.one else R.zero

def BareKeep (s t i : N) :=
  R.zero < len R (get R s t) → R.right (get R (get R s t) R.zero) = R.zero →
    kept R (R.pair (query R s t R.zero) i) = suffix R (R.pair (get R s i) (cursor R (get R s i)))

def auditAt (u : N) := ∀ z ≤ u, BareKeep R (R.left z) (R.left (R.right z)) (R.right (R.right z))

theorem audit_pr : Raw.PRPred (fun A u => auditAt A u) := by
  have s := Raw.PR.id.right.left
  have t := Raw.PR.id.right.right.left
  have i := Raw.PR.id.right.right.right
  have a := get_pr s t
  have c := get_pr s i
  have b := ((get_pr c Raw.PR.zero).right.eq Raw.PR.zero)
  have k := (show Raw.PR kept from compute_pr _ _).comp ((R5WChanges.query_pr s t Raw.PR.zero).pair i)
  have e := (show Raw.PR suffix from compute_pr _ _)
  have f := (b.imp (k.eq (e.comp (c.pair Raw.PR.zero.succ)))).and
    (b.neg.imp (k.eq (e.comp (c.pair Raw.PR.zero))))
  have g := ((Raw.PR.zero.lt (len_pr a)).imp (((get_pr a Raw.PR.zero).right.eq Raw.PR.zero).imp f))
  refine (g.allBound Raw.PR.id.succ).of_iff ?_
  intro M _ _ V A z
  simp only [auditAt,BareKeep,A.right_pair,A.s,A.M.lt_next_iff,cursor,RawModel.one]
  apply forall_congr';intro n
  apply forall_congr';intro _
  apply forall_congr';intro _
  apply forall_congr';intro _
  split <;> simp_all

open TBMS.Native TBMSY.BTBMS.NER.Raw

theorem trim (r n v : Nat) (c : Column) :
    retain r n c.entries [(v,.nil)] = c.entries.drop (cursor StdM (encode c)) := by
  rw [cursor,get_std,cells_col]
  cases g : c.entries with
  | nil => rw [retain];simp
  | cons a l =>
    obtain ⟨p,h⟩ := a
    change retain r n ((p,h)::l) [(v,.nil)] = ((p,h)::l).drop
      (if StdM.right (StdM.pair p (encode h)) = encode Expr.nil then 1 else 0)
    simp only [StdM.right_pair,encode_injective.eq_iff]
    rw [retain]
    cases h with
    | nil =>
      rw [if_pos rfl]
      change retain r n l [] = _
      cases l <;> rw [retain] <;> rfl
    | snoc x y =>
      have gt : cmp (raise r n (.snoc x y)) .nil = .gt := by
        rw [TBMSY.BTBMS.NER.Raw.raise,TBMS.Native.cmp,Expr.comparators,Expr.columns]
        cases (raise r n x).comparators <;> rfl
      rw [gt,if_neg (by simp)]
      change retain r n ((p,x.snoc y)::l) [] = _
      rw [retain];rfl

theorem bare_std (s t i : Nat) : BareKeep StdM s t i := by
  intro h e
  obtain ⟨c,hc⟩ : ∃ c : Column, encode c = get StdM s t := ⟨_,encode_ofNat _⟩
  obtain ⟨a,ha⟩ : ∃ a : Column, encode a = get StdM s i := ⟨_,encode_ofNat _⟩
  rw [← hc,len_col] at h
  obtain ⟨p,d,u⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_length_pos h)
  rw [← hc,get_std,cells_col,u] at e
  change StdM.right (StdM.pair p.1 (encode p.2)) = encode Expr.nil at e
  rw [StdM.right_pair,encode_injective.eq_iff] at e
  rw [query,← hc,← ha]
  change kept StdM (StdM.pair (encode ((s,t),(encode c,1))) i) = _
  rw [kept,R5WChanges.suffix,compute_std,compute_std,show StdM.pair = Nat.pair from rfl,Nat.unpair_pair,
    Nat.unpair_pair,ofNat_encode,ofNat_encode]
  rw [get_std] at ha
  simp only [R5WChanges.remain,← ha,ofNat_encode,u,List.take_succ_cons,List.take_zero]
  rw [show p = (p.1,Expr.nil) from Prod.ext rfl e,trim]

def bareCheck (k : Nat) : Extra k where
  check A := auditAt A
  pr := audit_pr
  std _ _ _ _ := bare_std _ _ _

open OmegaY.PTO.Gap Thin Reduct HeadClock R5WDescent OneY.PairPTO.ACA.Second
variable {U : Type} {V : Nat → U → U → Prop} {H : HeadData V}
  [LinearOrder (Num V)] [Zero (Num V)] (M : RawModel (Tests V)) {d : Num V → Num V}

theorem bare_keep (names : BareRun.Named H) (ad : Admissible H (OldInduction.old H ∘ d))
    (fall : ∀ i j, i < j → Earlier M (d j) (d i)) (ok : ∀ j, auditAt M (d j)) :
    ∀ s t i, BareKeep M s t i := by
  intro s t i
  obtain ⟨n,h⟩ := R5WMixedRows.unbounded M names ad fall (M.pair s (M.pair t i))
  simpa only [M.left_pair,M.right_pair] using ok n _ h
end
end R5WRespell
