import R5WTerminalQuery

/-! 裸首查询保留的整列。回复相等并不足以说明整列相等。 -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace R5WTapes
open R5WInternal R5WHistory R5WCode OneY.PairPTO.ACA Encodable Denumerable
open R5WChanges (kept remain query query_pr)
noncomputable section
variable {N : Type} [LinearOrder N] [Zero N] {W : Nat → N → N → Prop} (R : RawModel W)
  {f g h : Raw.Func}

def Bare (s t i : N) :=
  let c := get R s t
  let a := get R s i
  let y := kept R (R.pair (query R s t R.zero) i)
  let cut := fun k => R5WChanges.suffix R (R.pair a k)
  R.zero < len R c → R.right (get R c R.zero) = R.zero → R.zero < len R a →
    (R.right (get R a R.zero) = R.zero → y = cut R.one) ∧
    (R.right (get R a R.zero) ≠ R.zero → y = cut R.zero)

theorem bare_pr (u : Raw.PR f) (v : Raw.PR g) (w : Raw.PR h) :
    Raw.PRPred (fun A z => Bare A (f A z) (g A z) (h A z)) := by
  have c := get_pr u v
  have a := get_pr u w
  have z := Raw.PR.zero
  have y := (show Raw.PR kept from compute_pr _ _).comp ((query_pr u v z).pair w)
  have b := (get_pr a z).right.eq z
  have t : Raw.PR R5WChanges.suffix := compute_pr _ _
  exact (z.lt (len_pr c)).imp (((get_pr c z).right.eq z).imp ((z.lt (len_pr a)).imp
    ((b.imp (y.eq (t.comp (a.pair z.succ)))).and (b.neg.imp (y.eq (t.comp (a.pair z)))))))

open TBMS.Native TBMSY.BTBMS.NER.Raw

theorem retain_bare (r d : Nat) (a b : Entry) (l : List Entry) (e : b.2 = .nil) :
    retain r d (a::l) [b] = if a.2 = .nil then l else a::l := by
  rw [← retain_one r d]
  suffices h : ∀ xs, retain r d xs [b] = retain r d xs [(1,.nil)] from h _
  intro xs
  induction xs with
  | nil => rw [retain,retain]
  | cons x xs ih =>
    conv_rhs => rw [retain]
    conv_lhs => rw [retain,e]
    dsimp only;rw [ih]

theorem bare_std (s t i : Nat) : Bare StdM s t i := by
  obtain ⟨x,b⟩ : ∃ x : Column, get StdM s t = encode x := ⟨_,(encode_ofNat _).symm⟩
  obtain ⟨y,c⟩ : ∃ y : Column, get StdM s i = encode y := ⟨_,(encode_ofNat _).symm⟩
  have q : query StdM s t StdM.zero = encode ((s,t),encode x,1) := by rw [query,b];rfl
  simp only [Bare,b,c,q,len_col]
  intro l z j
  obtain ⟨a,u,h⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_length_pos l)
  obtain ⟨d,v,w⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_length_pos j)
  rw [get_std,cells_col,h] at z
  change StdM.right (StdM.pair a.1 (encode a.2)) = encode Expr.nil at z
  rw [StdM.right_pair,encode_injective.eq_iff] at z
  have g : StdM.right (get StdM (encode y) StdM.zero) = StdM.zero ↔ d.2 = Expr.nil := by
    rw [get_std,cells_col,w]
    change StdM.right (StdM.pair d.1 (encode d.2)) = encode Expr.nil ↔ _
    rw [StdM.right_pair,encode_injective.eq_iff]
  rw [get_std] at c
  simp only [g,kept,R5WChanges.suffix,compute_std,show StdM.pair = Nat.pair from rfl,Nat.unpair_pair,
    ofNat_encode,remain,c,h,w,List.take_succ_cons,List.take_zero,retain_bare _ _ _ _ _ z]
  exact ⟨fun e => by rw [if_pos e];rfl,fun e => by rw [if_neg (mt g.mpr e)];rfl⟩

def Guard (u : N) := ∀ z ≤ u, Bare R (R.left z) (R.left (R.right z)) (R.right (R.right z))

theorem guard_pr : Raw.PRPred (fun A z => Guard A z) := by
  have v := Raw.PR.id.right
  refine ((bare_pr v.left v.right.left v.right.right).allBound Raw.PR.id.succ).of_iff ?_
  intro M _ _ Y A z
  simp only [Guard,A.right_pair,A.s,A.M.lt_next_iff]

def bareCheck (m : Nat) : Extra m where
  check A := Guard A
  pr := guard_pr
  std _ _ _ _ := bare_std _ _ _
end
end R5WTapes
