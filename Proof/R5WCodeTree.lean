import R5WCodeBase

/-! Primitive recursive tree traversals and full native comparison. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace R5WCode
open TBMS.Native TBMSY.BTBMS.NER TBMSY.BTBMS.NER.Raw Encodable Denumerable

/-- The table contains answers at all smaller numeric codes. -/
theorem pr_table {α β γ : Type} [Primcodable α] [Denumerable β] [Primcodable γ] [Inhabited γ]
    (f : α → β → γ) (step : (α × β) → List γ → γ) (hs : Primrec₂ step)
    (eq : ∀ a b t, (∀ x, encode x < encode b → t.getD (encode x) default = f a x) →
      step (a,b) t = f a b) : Primrec₂ f := by
  let F := fun a n => f a (ofNat β n)
  have h : Primrec₂ F := by
    apply Primrec.nat_strong_rec F (g := fun a t => some (step (a,ofNat β t.length) t))
    · exact .mk (Primrec.option_some.comp (hs.comp (Primrec.fst.pair ((Primrec.ofNat β).comp
        (Primrec.list_length.comp Primrec.snd))) Primrec.snd))
    · intro a n
      rw [List.length_map,List.length_range]
      apply congrArg some
      apply eq
      intro x hx
      rw [encode_ofNat] at hx
      rw [List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_range hx]
      simp [F]
  apply Primrec₂.mk
  refine (h.comp Primrec.fst (Primrec.encode.comp Primrec.snd)).of_eq ?_
  intro z; simp [F]

/-- Synchronously traverse expressions and columns sharing a code. -/
def raisedPair (p : Nat × Nat) (i : Nat) : Expr × Column :=
  (Raw.raise p.1 p.2 (ofNat Expr i), Raw.raiseColumn p.1 p.2 (ofNat Column i))

def raiseNext (p : (Nat × Nat) × Nat) (t : List (Expr × Column)) : Expr × Column :=
  if p.2 = 0 then (.nil,.nil) else
  let i := (p.2 - 1).unpair
  let j := i.2.unpair
  let a := t.getD i.1 default
  ((a.1.snoc (t.getD i.2 default).2), a.2.snoc (bump p.1.1 p.1.2 j.1) (t.getD j.2 default).1)

theorem pr_raisedPair : Primrec₂ raisedPair := by
  apply pr_table _ raiseNext
  · have n := Primrec.snd.comp (Primrec.fst (α := (Nat × Nat) × Nat) (β := List (Expr × Column)))
    have i := Primrec.unpair.comp (Primrec.nat_sub.comp n (Primrec.const 1))
    have j := Primrec.unpair.comp (Primrec.snd.comp i)
    have a := (Primrec.list_getD (default : Expr × Column)).comp Primrec.snd (Primrec.fst.comp i)
    have b := (Primrec.list_getD (default : Expr × Column)).comp Primrec.snd (Primrec.snd.comp i)
    have c := (Primrec.list_getD (default : Expr × Column)).comp Primrec.snd (Primrec.snd.comp j)
    exact .mk (Primrec.ite (Primrec.eq.comp n (Primrec.const 0))
      (Primrec.const (Expr.nil,Column.nil))
      ((pr_snoc.comp (Primrec.fst.comp a) (Primrec.snd.comp b)).pair
        (pr_csnoc.comp (Primrec.snd.comp a) ((pr_bump.comp (Primrec.fst.comp Primrec.fst)
          (Primrec.fst.comp j)).pair (Primrec.fst.comp c)))))
  intro p i t h
  have eu (i : Nat) : ofNat Expr i = (unpack i).1 := by
    rw [← ofNat_encode (unpack i).1]; exact congrArg (ofNat Expr) (pack_unpack i).1.symm
  have cu (i : Nat) : ofNat Column i = (unpack i).2 := by
    rw [← ofNat_encode (unpack i).2]; exact congrArg (ofNat Column) (pack_unpack i).2.symm
  cases i with
  | zero => simp [raiseNext,raisedPair,unpack,Raw.raise,Raw.raiseColumn]
  | succ i =>
    change ∀ x : Nat, x < i+1 → t.getD x default = raisedPair p x at h
    simp only [raiseNext,Nat.succ_ne_zero,if_false,Nat.add_one_sub_one,
      h _ (Nat.lt_succ_of_le (Nat.unpair_left_le i)),
      h _ (Nat.lt_succ_of_le (Nat.unpair_right_le i)),
      h _ (Nat.lt_succ_of_le ((Nat.unpair_right_le _).trans (Nat.unpair_right_le i))),raisedPair,eu,cu]
    conv_rhs => rw [unpack]
    rfl

theorem pr_raise : Primrec₂ (fun p : Nat × Nat => Raw.raise p.1 p.2) := by
  apply Primrec₂.mk
  refine (Primrec.fst.comp (pr_raisedPair.comp Primrec.fst (Primrec.encode.comp Primrec.snd))).of_eq ?_
  intro z; simp only [raisedPair,ofNat_encode]

theorem pr_raiseColumn : Primrec₂ (fun p : Nat × Nat => Raw.raiseColumn p.1 p.2) := by
  apply Primrec₂.mk
  refine (Primrec.snd.comp (pr_raisedPair.comp Primrec.fst (Primrec.encode.comp Primrec.snd))).of_eq ?_
  intro z; simp only [raisedPair,ofNat_encode]

section Lists
variable {α β : Type} [Primcodable α] [Primcodable β] [Inhabited β]

def lex (f : α → β × β → Ordering) (p : α × List β × List β) : Ordering :=
  lexRun (p.2.1.map (fun x y => f p.1 (x,y))) p.2.2

def lexNext (f : α → β × β → Ordering) (p : α × List β × List β) (rest : Ordering) :=
  if p.2.1 = [] then if p.2.2 = [] then Ordering.eq else .lt
  else if p.2.2 = [] then .gt else
    let d := f p.1 (p.2.1.head?.getD default,p.2.2.head?.getD default)
    if d = .eq then rest else d

theorem pr_lex (f : α → β × β → Ordering) (hf : Primrec₂ f) : Primrec (lex f) := by
  apply pr_chain _ (fun p => p.2.1.length) (fun p => (p.1,p.2.1.tail,p.2.2.tail)) (lexNext f)
  · exact Primrec.list_length.comp (Primrec.fst.comp Primrec.snd)
  · exact Primrec.fst.pair ((Primrec.list_tail.comp (Primrec.fst.comp Primrec.snd)).pair
      (Primrec.list_tail.comp (Primrec.snd.comp Primrec.snd)))
  · have l := Primrec.fst.comp (Primrec.snd.comp
      (Primrec.fst (α := α × List β × List β) (β := Ordering)))
    have r := Primrec.snd.comp (Primrec.snd.comp
      (Primrec.fst (α := α × List β × List β) (β := Ordering)))
    have hd : Primrec (fun z : List β => z.head?.getD default) :=
      Primrec.option_getD.comp Primrec.list_head? (Primrec.const default)
    have d := hf.comp (Primrec.fst.comp Primrec.fst) ((hd.comp l).pair (hd.comp r))
    have e := Primrec.eq.comp r (Primrec.const [])
    exact .mk (Primrec.ite (Primrec.eq.comp l (Primrec.const []))
      (Primrec.ite e (Primrec.const Ordering.eq) (Primrec.const Ordering.lt))
      (Primrec.ite e (Primrec.const Ordering.gt)
        (Primrec.ite (Primrec.eq.comp d (Primrec.const Ordering.eq)) Primrec.snd d)))
  · rintro ⟨a, _ | ⟨x,xs⟩, _ | ⟨y,ys⟩⟩ b h
    · rfl
    · rfl
    · rfl
    · rw [h (Nat.lt_succ_self _)]
      simp only [lexNext,lex,List.cons_ne_nil,if_false,List.tail_cons,List.head?_cons,
        Option.getD_some,List.map_cons,lexRun]
      have hif (d k : Ordering) : (if d = .eq then k else d) =
          (match d with | .eq => k | e => e) := by cases d <;> rfl
      exact hif (f a (x,y)) _
end Lists

def entryNext (t : List Ordering) (p : Entry × Entry) :=
  if p.1.1 < p.2.1 then Ordering.lt else if p.2.1 < p.1.1 then .gt else
    t.getD (encode (p.1.2,p.2.2)) default

def columnNext (t : List Ordering) (p : Column × Column) :=
  lex entryNext (t,p.1.entries,p.2.entries)

def cmpNext (p : Unit × Expr × Expr) (t : List Ordering) :=
  lex columnNext (t,p.2.1.columns,p.2.2.columns)

theorem pr_cmpNext : Primrec₂ cmpNext := by
  have e : Primrec₂ entryNext := by
    have x := Primrec.fst.comp (Primrec.snd (α := List Ordering) (β := Entry × Entry))
    have y := Primrec.snd.comp (Primrec.snd (α := List Ordering) (β := Entry × Entry))
    exact .mk (Primrec.ite (Primrec.nat_lt.comp (Primrec.fst.comp x) (Primrec.fst.comp y))
      (Primrec.const Ordering.lt)
      (Primrec.ite (Primrec.nat_lt.comp (Primrec.fst.comp y) (Primrec.fst.comp x))
        (Primrec.const Ordering.gt) ((Primrec.list_getD default).comp Primrec.fst
          (Primrec.encode.comp ((Primrec.snd.comp x).pair (Primrec.snd.comp y))))))
  have c : Primrec₂ columnNext := .mk ((pr_lex _ e).comp (Primrec.fst.pair
    ((pr_entries.comp (Primrec.fst.comp Primrec.snd)).pair
      (pr_entries.comp (Primrec.snd.comp Primrec.snd)))))
  exact .mk ((pr_lex _ c).comp (Primrec.snd.pair
    ((pr_columns.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))).pair
      (pr_columns.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))))))

theorem lex_agree {α : Type} (f g : α → α → Ordering) (xs ys : List α)
    (h : ∀ x ∈ xs, ∀ y ∈ ys, f x y = g x y) :
    lexRun (xs.map f) ys = lexRun (xs.map g) ys := by
  induction xs generalizing ys with
  | nil => rfl
  | cons x xs ih =>
    cases ys with
    | nil => rfl
    | cons y ys =>
      simp only [List.map_cons,lexRun,h x (by simp) y (by simp),
        ih ys (fun a ha b hb => h a (by simp [ha]) b (by simp [hb]))]

theorem lt_column (x : Expr) (c : Column) (h : c ∈ x.columns) : cc c < ec x := by
  match x with
  | .nil => simp [Expr.columns] at h
  | .snoc p d =>
    simp only [Expr.columns,List.mem_append,List.mem_singleton] at h
    rcases h with a|rfl
    · exact (lt_column p c a).trans (lt_init p d)
    · exact Nat.lt_succ_of_le (Nat.right_le_pair _ _)

theorem lt_entry (c : Column) (e : Entry) (h : e ∈ c.entries) : ec e.2 < cc c := by
  match c with
  | .nil => simp [Column.entries] at h
  | .snoc c v x =>
    simp only [Column.entries,List.mem_append,List.mem_singleton] at h
    rcases h with a|rfl
    · exact (lt_entry c e a).trans (Nat.lt_succ_of_le (Nat.left_le_pair _ _))
    · exact Nat.lt_succ_of_le ((Nat.right_le_pair _ _).trans (Nat.right_le_pair _ _))

theorem pr_cmp : Primrec₂ TBMS.Native.cmp := by
  have aux : Primrec₂ (fun _ : Unit => fun p : Expr × Expr => TBMS.Native.cmp p.1 p.2) := by
    apply pr_table _ cmpNext pr_cmpNext
    rintro _ ⟨x,y⟩ t h
    rw [TBMS.Native.cmp,expr_comparators]
    unfold cmpNext lex
    apply lex_agree
    intro a ha b hb
    rw [columnCmp,column_comparators]
    unfold columnNext lex
    apply lex_agree
    intro u hu v hv
    have eu := (lt_entry _ _ hu).trans (lt_column _ _ ha)
    have ev := (lt_entry _ _ hv).trans (lt_column _ _ hb)
    have lt : encode (u.2,v.2) < encode (x,y) :=
      (Nat.pair_lt_pair_left _ eu).trans (Nat.pair_lt_pair_right _ ev)
    unfold entryNext entryCmp
    rw [h _ lt, Nat.compare_eq_ite_lt]
    by_cases p : u.1 < v.1
    · simp [p]
    · by_cases q : v.1 < u.1 <;> simp [p,q]
  exact .mk (aux.comp (Primrec.const ()) Primrec.id)

end R5WCode
