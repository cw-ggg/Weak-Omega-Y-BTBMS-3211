import R4Reverse

/-! Total, computable snoc-tree coding and a bounded stack for single recursive calls. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace R5WCode
open TBMS.Native TBMSY.BTBMS.NER TBMSY.BTBMS.NER.Raw Encodable Denumerable

mutual
  def ec : Expr → Nat
    | .nil => 0
    | .snoc p c => Nat.pair (ec p) (cc c) + 1
  def cc : Column → Nat
    | .nil => 0
    | .snoc c v h => Nat.pair (cc c) (Nat.pair v (ec h)) + 1
end

def unpack : Nat → Expr × Column
  | 0 => (.nil,.nil)
  | i+1 =>
    let p := i.unpair
    let q := p.2.unpair
    ((unpack p.1).1.snoc (unpack p.2).2, (unpack p.1).2.snoc q.1 (unpack q.2).1)
termination_by i => i
decreasing_by
  all_goals first
    | exact Nat.lt_succ_of_le (Nat.unpair_left_le _)
    | exact Nat.lt_succ_of_le (Nat.unpair_right_le _)
    | exact Nat.lt_succ_of_le ((Nat.unpair_right_le _).trans (Nat.unpair_right_le _))

mutual
  theorem unpack_ec : ∀ x, (unpack (ec x)).1 = x
    | .nil => by rw [ec,unpack]
    | .snoc p c => by rw [ec,unpack]; simp only [Nat.unpair_pair,unpack_ec p,unpack_cc c]
  theorem unpack_cc : ∀ c, (unpack (cc c)).2 = c
    | .nil => by rw [cc,unpack]
    | .snoc c v h => by rw [cc,unpack]; simp only [Nat.unpair_pair,unpack_cc c,unpack_ec h]
end

theorem pack_unpack (i : Nat) : ec (unpack i).1 = i ∧ cc (unpack i).2 = i := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    cases i with
    | zero => rw [unpack]; exact ⟨rfl,rfl⟩
    | succ i =>
      have a := ih _ (Nat.lt_succ_of_le (Nat.unpair_left_le i))
      have b := ih _ (Nat.lt_succ_of_le (Nat.unpair_right_le i))
      have c := ih _ (Nat.lt_succ_of_le ((Nat.unpair_right_le _).trans (Nat.unpair_right_le i)))
      rw [unpack]
      simp only [ec,cc,a.1,a.2,b.2,c.1,Nat.pair_unpair,and_self]

scoped instance exprEnum : Denumerable Expr :=
  Denumerable.ofEquiv Nat ⟨ec,fun i => (unpack i).1,unpack_ec,fun i => (pack_unpack i).1⟩
scoped instance columnEnum : Denumerable Column :=
  Denumerable.ofEquiv Nat ⟨cc,fun i => (unpack i).2,unpack_cc,fun i => (pack_unpack i).2⟩
scoped instance orderingCode : Primcodable Ordering :=
  Primcodable.ofEquiv (Option Bool) ⟨(fun | .lt => some false | .eq => none | .gt => some true),
    (fun | some false => .lt | none => .eq | some true => .gt),
    by intro a; cases a <;> rfl,by rintro (_ | _ | _) <;> rfl⟩

theorem lt_init (p : Expr) (c : Column) : encode p < encode (p.snoc c) :=
  Nat.lt_succ_of_le (Nat.left_le_pair (ec p) (cc c))

theorem lt_height (p : Expr) (c : Column) (v : Nat) (h : Expr) :
    encode h < encode (p.snoc (c.snoc v h)) := by
  change ec h < ec _
  rw [ec,cc]
  have a := Nat.right_le_pair v (ec h)
  have b := Nat.right_le_pair (cc c) (Nat.pair v (ec h))
  have d := Nat.right_le_pair (ec p) (Nat.pair (cc c) (Nat.pair v (ec h)) + 1)
  omega

theorem pr_snoc : Primrec₂ Expr.snoc := by
  apply Primrec₂.mk
  refine ((Primrec.ofNat Expr).comp (Primrec.succ.comp (Primrec₂.natPair.comp
    (Primrec.encode.comp Primrec.fst) (Primrec.encode.comp Primrec.snd)))).of_eq ?_
  exact fun z => ofNat_encode (z.1.snoc z.2)

theorem pr_csnoc : Primrec₂ (fun c (e : Entry) => Column.snoc c e.1 e.2) := by
  apply Primrec₂.mk
  refine ((Primrec.ofNat Column).comp (Primrec.succ.comp (Primrec₂.natPair.comp
    (Primrec.encode.comp Primrec.fst) (Primrec.encode.comp Primrec.snd)))).of_eq ?_
  exact fun z => ofNat_encode (z.1.snoc z.2.1 z.2.2)

def splitE : Expr → Expr × Column
  | .nil => (.nil,.nil)
  | .snoc p c => (p,c)

def splitC : Column → Column × Entry
  | .nil => (.nil,0,.nil)
  | .snoc c v h => (c,v,h)

theorem pr_splitE : Primrec splitE := by
  refine ((Primrec.ofNat (Expr × Column)).comp
    (Primrec.nat_sub.comp Primrec.encode (Primrec.const 1))).of_eq ?_
  intro x; rw [← ofNat_encode (splitE x)]; congr 1; cases x <;> rfl

theorem pr_splitC : Primrec splitC := by
  refine ((Primrec.ofNat (Column × Entry)).comp
    (Primrec.nat_sub.comp Primrec.encode (Primrec.const 1))).of_eq ?_
  intro x; rw [← ofNat_encode (splitC x)]; congr 1; cases x <;> rfl

theorem pr_bump : Primrec₂ (fun p : Nat × Nat => bump p.1 p.2) :=
  .mk (Primrec.ite (Primrec.nat_lt.comp Primrec.snd (Primrec.fst.comp Primrec.fst))
    Primrec.snd (Primrec.nat_add.comp Primrec.snd (Primrec.snd.comp Primrec.fst)))

/-- A primitive recursive call stack can be built before folding answers back.
The terminal clause must be independent of the dummy return value. -/
theorem pr_chain {α β : Type} [Primcodable α] [Primcodable β] [Inhabited β]
    (f : α → β) (rank : α → Nat) (next : α → α) (step : α → β → β)
    (hr : Primrec rank) (hn : Primrec next) (hs : Primrec₂ step)
    (eq : ∀ a b, (rank (next a) < rank a → b = f (next a)) → step a b = f a) : Primrec f := by
  let push := fun p : α × List α => (next p.1,p.1 :: p.2)
  have hp : Primrec push := (hn.comp Primrec.fst).pair (Primrec.list_cons.comp Primrec.fst Primrec.snd)
  have stack := Primrec.nat_iterate (h := fun _ => push) (Primrec.succ.comp hr)
    (Primrec.id.pair (Primrec.const [])) (.mk (hp.comp Primrec.snd))
  refine (Primrec.list_foldl (h := fun _ z => step z.2 z.1) (Primrec.snd.comp stack)
    (Primrec.const default) (.mk (hs.comp (Primrec.snd.comp Primrec.snd)
      (Primrec.fst.comp Primrec.snd)))).of_eq ?_
  let fold := fun b a => step a b
  suffices ∀ m a (l : List α), rank a ≤ m →
      (push^[m+1] (a,l)).2.foldl fold default = l.foldl fold (f a) from
    fun a => this (rank a) a [] le_rfl
  have aux (m : Nat) (a : α) (l : List α) :
      ∃ b, (push^[m] (a,l)).2.foldl fold default = l.foldl fold b := by
    induction m generalizing a l with
    | zero => exact ⟨_,rfl⟩
    | succ m ih =>
      rw [Function.iterate_succ_apply]
      obtain ⟨b,hb⟩ := ih (next a) (a :: l)
      exact ⟨step a b,hb⟩
  intro m
  induction m with
  | zero =>
    intro a l h
    change l.foldl fold (step a default) = _
    rw [eq a _ (by omega)]
  | succ m ih =>
    intro a l h
    rw [Function.iterate_succ_apply]
    change (push^[m+1] (next a,a :: l)).2.foldl fold default = _
    by_cases e : rank (next a) < rank a
    · rw [ih _ _ (by omega), List.foldl_cons]
      exact congrArg (l.foldl fold) (eq a _ (fun _ => rfl))
    · obtain ⟨b,hb⟩ := aux (m+1) (next a) (a :: l)
      rw [hb,List.foldl_cons]
      exact congrArg (l.foldl fold) (eq a b (fun h => False.elim (e h)))

theorem pr_columns : Primrec Expr.columns := by
  apply pr_chain _ encode (fun x => (splitE x).1)
    (fun x l => if x = .nil then [] else l ++ [(splitE x).2])
    Primrec.encode (Primrec.fst.comp pr_splitE)
  · exact .mk (Primrec.ite (Primrec.eq.comp Primrec.fst (Primrec.const Expr.nil))
      (Primrec.const []) (Primrec.list_append.comp Primrec.snd (Primrec.list_cons.comp
        (Primrec.snd.comp (pr_splitE.comp Primrec.fst)) (Primrec.const []))))
  · rintro (_ | ⟨p,c⟩) l h
    · rfl
    · rw [h (lt_init p c)]; rfl

theorem pr_entries : Primrec Column.entries := by
  apply pr_chain _ encode (fun x => (splitC x).1)
    (fun x l => if x = .nil then [] else l ++ [(splitC x).2])
    Primrec.encode (Primrec.fst.comp pr_splitC)
  · exact .mk (Primrec.ite (Primrec.eq.comp Primrec.fst (Primrec.const Column.nil))
      (Primrec.const []) (Primrec.list_append.comp Primrec.snd (Primrec.list_cons.comp
        (Primrec.snd.comp (pr_splitC.comp Primrec.fst)) (Primrec.const []))))
  · rintro (_ | ⟨c,v,h⟩) l ih
    · rfl
    · rw [ih (Nat.lt_succ_of_le (Nat.left_le_pair (cc c) (Nat.pair v (ec h))))]; rfl

theorem pr_ofColumns : Primrec Expr.ofColumns :=
  Primrec.list_foldl (h := fun _ p => Expr.snoc p.1 p.2) Primrec.id (Primrec.const Expr.nil)
    (.mk (pr_snoc.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)))

theorem pr_ofEntries : Primrec Column.ofEntries :=
  Primrec.list_foldl (h := fun _ (p : Column × Entry) => Column.snoc p.1 p.2.1 p.2.2) Primrec.id (Primrec.const Column.nil)
    (.mk (pr_csnoc.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)))

end R5WCode
