import R5ZStableScanYBill
import R5ZTipCompressY
set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace R5ZStableScanY
open R5Z R5Z.OY R5Z.Fee R5Z.Fee.Pieces R5Z.Failure R5Z.Outer R5Z.Failure.FeeStar
open R5Z.Letter.SupportY R5ZZoneYRun R5ZHeadWF R5ZStableY R5ZStableEntryY
open OmegaY.Normalization Scale Table OmegaY.Expansion Dynamics
open R5Series.Figure.Affine (num)
variable {s : Expr} {w : Letter.Word} {x d : ℕ}

def empty : YPacket := .mk [] []
def up (u : ℕ × ℕ) : YPacket :=
  .mk (List.replicate u.1 (.mk .dual empty)) (List.replicate u.2 1)

def count : YPacket → ℕ × ℕ
  | .mk k v => (k.length,v.length)

theorem count_up (u : ℕ × ℕ) : count (up u) = u := by simp [up,count]

def order (u v : ℕ × ℕ) := decide (toLex u < toLex v)

theorem order_exact (u v : ℕ × ℕ) : order u v = true ↔ payment u < payment v := by
  have l (i j : ℕ) : light i < light j ↔ i < j := by
    rw [light,light,Prod.Lex.lt_iff];simp only [ofLex_toLex,lt_self_iff_false,true_and,false_or]
    induction i generalizing j with
    | zero => cases j <;> simp [List.replicate_succ]
    | succ i ih =>
      cases j with
      | zero => simp
      | succ j => rw [List.replicate_succ,List.replicate_succ,List.cons_lt_cons_iff];simp [ih]
  rw [order,decide_eq_true_eq,Prod.Lex.lt_iff,Prod.Lex.lt_iff]
  change _ ↔ 0 < (0 : ℕ) ∨ 0 = (0 : ℕ) ∧ toLex (u.1,light u.2) < toLex (v.1,light v.2)
  rw [Prod.Lex.lt_iff];simp [l]

def charges (us : List (ℕ × ℕ)) :=
  (group (fun _ => 0) order us).map fun u => (0,up u)

def unpack (c : ℕ × YPacket) := Projection.mark c.1 (Projection.lowFee (count c.2).1 (light (count c.2).2))

def two : R5ZTipStruct.Grade := ⟨2,by decide⟩
def evenTree : YTree := .mk (.even two (R5ZTipCompress.YSide.encode [1,2,4]) []) empty

theorem group_back (us : List (ℕ × ℕ)) : (charges us).map unpack = reduce (us.map payment) := by
  let p := fun a : Payment => (ofLex a).1
  let lt := fun a b : Payment => decide ((ofLex a).2 < (ofLex b).2)
  have test (u v) : (p (payment u) == p (payment v) && lt (payment u) (payment v)) = order u v := by
    apply Bool.eq_iff_iff.mpr
    rw [order_exact,Prod.Lex.lt_iff]
    simp only [Bool.and_eq_true,beq_iff_eq,lt,p,payment,Projection.mark,ofLex_toLex,
      lt_self_iff_false,false_or]
    exact and_congr_right' ⟨of_decide_eq_true,decide_eq_true⟩
  have step (a) (xs : List (ℕ × ℕ)) :
      push p lt (xs.map payment) (payment a) = (push (fun _ => 0) order xs a).map payment := by
    simp only [push,List.map_cons,List.dropWhile_map,Function.comp_def,test,beq_self_eq_true,Bool.true_and]
  have eq (ys xs : List (ℕ × ℕ)) : (ys.map payment).foldl (push p lt) (xs.map payment) =
      (ys.foldl (push (fun _ => 0) order) xs).map payment := by
    induction ys generalizing xs with
    | nil => rfl
    | cons a ys ih => rw [List.map_cons,List.foldl_cons,step,ih];rfl
  have e := eq us []
  have r : (us.map payment).Pairwise (fun a b => (ofLex b).1 ≤ (ofLex a).1) := by
    rw [List.pairwise_map];exact List.pairwise_of_forall (fun _ _ => le_rfl)
  rw [←pay_group _ r,charges,List.map_map]
  have u : unpack ∘ (fun v => (0,up v)) = payment := by funext v;simp [unpack,count_up,payment]
  rw [u,group,group,List.map_reverse,←e];rfl

def lower (y : Y) (x : ℕ) : Option YPacket :=
  if outerStop y x = ystop y x then some empty else
  if num y x = 8 ∧ ystop y x = x+2 ∧ num y (x+1) ≠ 9 ∧
      cell y (x+1) 2 = some secondRow ∧ cell y (x+1) x = some secondRow then
    some (.mk [evenTree] []) else none

def child (y : Y) (x : ℕ) : Option YTree := do
  let a ← amount y x
  let b ← lower y x
  return charged 0 (charges [a]) b

def read (w : Y) := (visibleRoots w).mapM (child (fullHead w))

/-- 次行孩子不能被省略。它没有可发出正次的本父。 -/
theorem lower_visible (b : SlotMax (code s) (x+1) x secondRow) :
    ¬ Skipped (code s) x (pricePlus (code s)) (priceStop (code s)) (x+1) := by
  rintro ⟨i,h,k,_,o⟩
  have l := k.elim Eq.le (fun z => z.left.le)
  obtain rfl : i = x+1 := by omega
  obtain ⟨j,_,_,_,_,_,u⟩ := o.resolve_left (no_first_loan (touch b.bit))
  obtain ⟨r,H,p,t,_⟩ := owner_iff.mp u
  obtain rfl : j = x := by have := r.1.left;have := r.2 (touch b.bit);omega
  have g := le_antisymm (b.high p.paid.1) (p.high b.bit)
  rw [g] at t;exact Nat.lt_irrefl 0 t

def Below (s : Expr) (x : ℕ) (p : YPacket) : Prop :=
  (priceStop (code s) x = ystop s.val x ∧ p = empty) ∨
  (priceStop (code s) x = x+1 ∧ ystop s.val x = x+2 ∧ ystop s.val (x+1) = x+2 ∧
    num s.val (x+1) ≠ num s.val x + 1 ∧ SlotMax (code s) (x+1) 2 secondRow ∧
    SlotMax (code s) (x+1) x secondRow ∧
    ¬ Skipped (code s) x (pricePlus (code s)) (priceStop (code s)) (x+1) ∧
    p = .mk [evenTree] [])

theorem below (r : Root s x) {p : YPacket} (run : lower s.val x = some p) : Below s x p := by
  rw [lower] at run
  split at run
  next q => exact .inl ⟨r.cut.symm.trans q,(Option.some.inj run).symm⟩
  split at run
  next h =>
    obtain ⟨a,e,b,k,l⟩ := h
    have z := cell_iff.mp l
    have u := r.bounds.2.2
    have t := ystop_range (s:=s) (x:=x+1) (by omega)
    have j : ystop s.val (x+1) = x+2 := by
      by_contra v
      have := t.nonempty
      have w := (r.span.span _).mp ((touch z.bit).trans ((t.span (x+2)).mpr ⟨by omega,by omega⟩))
      omega
    exact .inr ⟨by rw [←r.cut,outerStop,if_pos a],e,j,by omega,cell_iff.mp k,z,
      lower_visible z,(Option.some.inj run).symm⟩
  contradiction

def Correct (s : Expr) (x : ℕ) (t : YTree) : Prop :=
  Seen s x ∧ grade t = 1 ∧ ∃ cs p, join t = some (0,cs,p) ∧ Below s x p ∧
    cs.map unpack = ranked s x ∧ (cs.map unpack).map (rankSlot (unrank (code s) x)) = ledger s x

theorem child_correct (a : Input s) (v : Forest.Relative.Readable (code s) Forest.original)
    (r : Seen s x) {t : YTree} (run : child s.val x = some t) : Correct s x t := by
  simp only [child,Option.bind_eq_bind,Option.pure_def,Option.bind_eq_some_iff,Option.some.injEq] at run
  obtain ⟨u,g,p,b,rfl⟩ := run
  have eq : (charges [u]).map unpack = ranked s x := by
    rw [group_back,(amount_spec a r.root v g).1];rfl
  exact ⟨r,(split_back _ _ _).1,_,_,(split_back _ _ _).2,below r.root b,eq,by rw [eq,r.back]⟩

theorem scan (f : yFace.Fin w) (h : stable w = true) {ts : List YTree} (u : read w = some ts) :
    ∃ s : Expr, s.val = fullHead w ∧ Input s ∧ Local (code s) 2 ∧
      List.Forall₂ (Correct s) (directSites (receipts s) (code s) 2 (priceStop (code s))) ts := by
  obtain ⟨s,e,a,l,v,_,q,_,r⟩ := first f h
  refine ⟨s,e,a,l,?_⟩
  rw [←q]
  rw [read,←e] at u
  have j := Cantor.Table.map_iff.mp u
  obtain ⟨m,k⟩ := List.forall₂_iff_get.mp j
  exact List.forall₂_iff_get.mpr ⟨m,fun i b c => child_correct a v (r _ (List.getElem_mem b)) (k i b c)⟩
end R5ZStableScanY
