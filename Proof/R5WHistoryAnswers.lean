import R5WHistoryPhysical

/-! Interpret empty and one-empty queries by actual cells of the stack. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace R5WHistory
open R5WInternal R5WCode Encodable Denumerable OneY.PairPTO.ACA TBMS.Native
open TBMSY.BTBMS.NER.Raw
noncomputable section
variable {N : Type} [LinearOrder N] [Zero N] {W : Nat → N → N → Prop} (R : RawModel W)
  {f g h : Raw.Func}

def Answer (c k y : N) := (k < len R c ∧ y = R.left (get R c k)) ∨ (¬ k < len R c ∧ y = R.zero)

def Simple (x t : N) := ∀ i ≤ t,
  let c := get R x i
  let y := reply R (once R x t) i
  let bare := R.right (get R c R.zero) = R.zero
  Answer R c R.zero (reply R (blank R x t) i) ∧
    (bare → Answer R c R.one y) ∧ (¬ bare → Answer R c R.zero y)

theorem answer_pr (c : Raw.PR f) (k : Raw.PR g) (y : Raw.PR h) :
    Raw.PRPred (fun A z => Answer A (f A z) (g A z) (h A z)) :=
  ((k.lt (len_pr c)).and (y.eq (get_pr c k).left)).or (((k.lt (len_pr c)).neg).and (y.eq Raw.PR.zero))

theorem simple_pr : R5WInternal.Reads (fun A => Simple A) := by
  intro f g a b
  have x := a.comp Raw.PR.id.left
  have t := b.comp Raw.PR.id.left
  have i := Raw.PR.id.right
  have c := get_pr x i
  have z := Raw.PR.zero
  have y := respond_pr.comp ((once_pr x t).pair i)
  have bare := (get_pr c z).right.eq z
  have head := answer_pr c z (respond_pr.comp ((blank_pr x t).pair i))
  refine ((head.and ((bare.imp (answer_pr c z.succ y)).and
      (bare.neg.imp (answer_pr c z y)))).allBound b.succ).of_iff ?_
  intro M _ _ V A u
  simp only [Simple,reply,A.left_pair,A.right_pair,A.s,A.M.lt_next_iff,RawModel.one]

theorem answer_std (c : Column) (k : Nat) :
    Answer StdM (encode c) k ((c.entries.drop k).head?.getD (0,.nil)).1 := by
  rw [Answer,len_col,List.head?_drop]
  by_cases h : k < c.entries.length
  · rw [List.getElem?_eq_getElem h,get_col _ k h]
    exact .inl ⟨h,(StdM.left_pair _ _).symm⟩
  rw [List.getElem?_eq_none (not_lt.mp h)];exact .inr ⟨h,rfl⟩

theorem retain_nil (r d : Nat) (l : List Entry) : retain r d l [] = l := by cases l <;> rw [retain]

theorem retain_one (r d : Nat) (a : Entry) (l : List Entry) :
    retain r d (a::l) [(1,.nil)] = if a.2 = .nil then l else a::l := by
  rw [retain]
  rcases a with ⟨v,_|⟨p,c⟩⟩
  · simp [TBMSY.BTBMS.NER.Raw.raise,TBMS.Native.cmp,expr_comparators,Expr.columns,lexRun,retain_nil]
  simp [TBMSY.BTBMS.NER.Raw.raise,TBMS.Native.cmp,expr_comparators,Expr.columns,retain_nil]
  cases List.map columnCmp (TBMSY.BTBMS.NER.Raw.raise r d p).columns <;> rfl

theorem simple_std (x t : Nat) : Simple StdM x t := by
  intro i _ c y bare
  obtain ⟨d,hd⟩ : ∃ d : Column, encode d = c := ⟨_,encode_ofNat c⟩
  have z : (cells x).getD i 0 = encode d := (get_std x i).symm.trans hd.symm
  have nil : reply StdM (blank StdM x t) i = (d.entries.head?.getD (0,.nil)).1 := by
    change reply StdM (encode (request x t [] 0)) i = _
    rw [reply_eq,scan,request];simp only [z,ofNat_encode,List.take_zero,retain_nil]
  have unit : y = ((retain (i+1) (t-i) d.entries [(1,.nil)]).head?.getD (0,.nil)).1 := by
    have eq : once StdM x t = encode (request x t single 1) := by
      simp only [request,single,R4Validity.col,List.map_cons,List.map_nil,R4Validity.cell,
        R4Validity.enc_empty];rfl
    rw [show y = reply StdM (once StdM x t) i from rfl,eq,reply_eq,scan,request]
    simp only [z,ofNat_encode,single,R4Validity.entries,List.map_cons,List.map_nil,
      R4Validity.cell,R4Validity.enc_empty,List.take_succ_cons,List.take_zero]
  constructor
  · rw [nil,← hd];exact answer_std d 0
  rw [unit,← hd]
  have a := answer_std d 0
  have b := answer_std d 1
  cases e : d.entries with
  | nil =>
    rw [retain]
    rw [e] at a b;exact ⟨fun _ => b,fun _ => a⟩
  | cons head l =>
    have w : bare ↔ head.2 = Expr.nil := by
      unfold bare
      rw [← hd,get_std,cells_col,e]
      change StdM.right (StdM.pair head.1 (encode head.2)) = encode Expr.nil ↔ _
      rw [StdM.right_pair,encode_injective.eq_iff]
    rw [e] at a b
    rw [retain_one,w]
    exact ⟨fun h => by rw [if_pos h];exact b,fun h => by rw [if_neg h];exact a⟩

def Readable (u : N) := ∀ j < len R (index R u),
  let x := R.right (get R (index R u) j)
  ∀ t < len R x, Simple R x t

theorem readable_pr : Raw.PRPred (fun A z => Readable A z) := by
  have s := (get_pr (index_pr.comp Raw.PR.id.left) Raw.PR.id.right).right
  have a := (simple_pr (s.comp Raw.PR.id.left) Raw.PR.id.right).allBound (len_pr s)
  refine (a.allBound (len_pr index_pr)).of_iff ?_
  intro M _ _ V A z
  simp only [Readable,A.left_pair,A.right_pair]

def fullAudit (m : Nat) : Extra m := (physicalAudit m).and
  ⟨fun A z => Readable A z,readable_pr,fun _ _ _ _ _ _ => simple_std _ _⟩

theorem Readable.simple {R : RawModel W} {u b x t : N} (h : Readable R u)
    (a : Listed R u b x) (l : t < len R x) : Simple R x t := by
  obtain ⟨j,hj,e⟩ := a
  have p := h j hj
  simp only [e,R.right_pair] at p
  exact p t l
end
end R5WHistory
