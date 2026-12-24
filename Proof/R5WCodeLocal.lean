import R5WCodeRows
import R5WCodeOrder

/-! Check the full column ledger. `V`, `I`, `H` and the strict bound on each
attached key are checked independently of replaying the path. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace R5WCode
open TBMS.Native R4Validity R5WColors BTBMS.Scan BTBMS.Closure
open Primrec (fst snd const)

/-- A finite conjunction with a stored parameter. -/
theorem pr_all {α β : Type} [Primcodable α] [Primcodable β] {l : α → List β} {f : α → β → Bool}
    (hl : Primrec l) (hf : Primrec₂ f) : Primrec fun a => (l a).all (f a) := by
  refine (Primrec.list_foldr (h := fun a z => f a z.1 && z.2) hl (const true)
    (.mk (Primrec.and.comp (hf.comp fst (fst.comp snd)) (snd.comp snd)))).of_eq ?_
  intro a
  induction l a with
  | nil => rfl
  | cons b bs ih => rw [List.foldr_cons,List.all_cons,ih]

def headNum (c : Column) : Nat := (c.entries.head?.getD (0,.nil)).1

def weak (x y : Entry) : Bool :=
  decide (y.1 < x.1 ∨ y.1 = x.1 ∧ ¬TBMS.Native.cmp x.2 y.2 = .lt)

def ordered : List Entry → Bool
  | [] => true
  | x :: xs => (if xs = [] then true else weak x (xs.head?.getD default)) && ordered xs

def capWord (m r : Nat) := enc (R5WColors.stack r m)

def slotOK (n r : Nat) (e : Entry) : Bool :=
  decide (0 < e.1 ∧ e.1 ≤ r) &&
    (e.2.columns.all fun c => decide (r < headNum c)) &&
    decide (TBMS.Native.cmp e.2 (capWord (n+1) r) = .lt)

def rowOK (n : Nat) (p : Nat × Column) : Bool :=
  ordered p.2.entries && p.2.entries.all (slotOK n p.1)

def check (n : Nat) : Test := fun x w =>
  decide (Encodable.encode (rows x) = w) && (rows x).all (rowOK n)

theorem pr_headNum : Primrec headNum := fst.comp
  (Primrec.option_getD.comp (Primrec.list_head?.comp pr_entries) (const (0,Expr.nil)))

theorem pr_weak : Primrec₂ weak := by
  have p : Primrec (fun z : Entry × Entry => z.1.1) := fst.comp fst
  have q : Primrec (fun z : Entry × Entry => z.2.1) := fst.comp snd
  exact .mk ((Primrec.nat_lt.comp q p).or ((Primrec.eq.comp q p).and
    ((Primrec.eq.comp (pr_cmp.comp (snd.comp fst) (snd.comp snd)) (const Ordering.lt)).not))).decide

theorem pr_ordered : Primrec ordered := by
  refine pr_chain _ List.length List.tail (fun l b => if l = [] then true else
    (if l.tail = [] then true else weak (l.head?.getD default) (l.tail.head?.getD default)) && b)
    Primrec.list_length Primrec.list_tail ?_ ?_
  · have hd : Primrec (fun l : List Entry => l.head?.getD default) :=
      Primrec.option_getD.comp Primrec.list_head? (const default)
    exact .mk (Primrec.ite (Primrec.eq.comp fst (const [])) (const true)
      (Primrec.and.comp (Primrec.ite (Primrec.eq.comp (Primrec.list_tail.comp fst) (const []))
        (const true) (pr_weak.comp (hd.comp fst) (hd.comp (Primrec.list_tail.comp fst)))) snd))
  · rintro (_ | ⟨x,l⟩) b ih
    · rfl
    · rw [ih (Nat.lt_succ_self _)]; rfl

theorem pr_capWord (m : Nat) : Primrec (capWord m) := by
  induction m with
  | zero => exact (const Expr.nil).of_eq fun r => by rw [capWord,stack,List.replicate_zero,enc_node]; rfl
  | succ m ih =>
    have e := Primrec.succ.pair (const Expr.nil)
    have c := pr_csnoc.comp (pr_csnoc.comp (const Column.nil) e) e
    refine (pr_snoc.comp ih c).of_eq ?_
    intro r
    rw [capWord,capWord,stack,stack,List.replicate_succ',enc_snoc]
    simp only [col,pair,List.map_cons,cell,enc_empty]
    rfl

theorem pr_slotOK (n : Nat) : Primrec₂ (slotOK n) := by
  have v : Primrec (fun z : Nat × Entry => z.2.1) := fst.comp snd
  have h : Primrec (fun z : Nat × Entry => z.2.2) := snd.comp snd
  exact .mk (Primrec.and.comp (Primrec.and.comp
    (((Primrec.nat_lt.comp (const 0) v).and (Primrec.nat_le.comp v fst)).decide)
    (pr_all (f := fun z c => decide (z.1 < headNum c)) (pr_columns.comp h)
      (.mk (Primrec.nat_lt.comp (fst.comp fst) (pr_headNum.comp snd)).decide)))
    (Primrec.eq.comp (pr_cmp.comp h ((pr_capWord (n+1)).comp fst)) (const Ordering.lt)).decide)

theorem pr_rowOK (n : Nat) : Primrec (rowOK n) :=
  Primrec.and.comp (pr_ordered.comp (pr_entries.comp snd))
    (pr_all (f := fun z => slotOK n z.1) (pr_entries.comp snd)
      (.mk ((pr_slotOK n).comp (fst.comp fst) snd)))

theorem pr_check (n : Nat) : Primrec₂ (check n) := .mk (Primrec.and.comp
  (Primrec.eq.comp (Primrec.encode.comp (pr_rows.comp fst)) snd).decide
  (pr_all (f := fun _ => rowOK n) (pr_rows.comp fst) (.mk ((pr_rowOK n).comp snd))))

theorem weak_iff (x y : Cell) : weak (cell x) (cell y) = true ↔ EntryLe y x := by
  have h := R4Validity.lt_iff x.2 y.2
  unfold ExprLt at h
  simp [weak,cell,EntryLe,h]

theorem ordered_iff (c : Col) : ordered (col c).entries = true ↔ ColH_D3 c := by
  rw [entries,ColH_D3]
  induction c with
  | nil => simp [ordered]
  | cons x xs ih =>
    cases xs with
    | nil => simp [ordered]
    | cons y ys =>
      rw [List.map_cons, ordered, Bool.and_eq_true, ih,List.isChain_cons_cons]
      exact and_congr (weak_iff x y) Iff.rfl

def inner (r : Nat) (c : Col) : Prop := ∃ q H rest, c = (q,H) :: rest ∧ r ≤ q

theorem inner_iff (r : Nat) (c : Col) : r < headNum (col c) ↔ inner r c := by
  cases c with
  | nil => simp [headNum,entries,inner]
  | cons e l => cases e; simp [headNum,entries,cell,inner]

theorem slot_iff (n r : Nat) (e : Cell) : slotOK n r (cell e) = true ↔
    (e.1 < r ∧ ∀ c ∈ e.2.cols, inner r c) ∧ BTBMS.relKey r e.2 < cap (n+1) := by
  have h := R4Validity.lt_iff e.2 (stack r (n+1))
  unfold ExprLt at h
  rw [← stack_key r, BTBMS.relKey_lt_iff]
  simp [slotOK,cell,columns,capWord,h,inner_iff]

def conditions (n r : Nat) (c : Col) : Prop := ColH_D3 c ∧ ∀ e ∈ c,
  (e.1 < r ∧ ∀ d ∈ e.2.cols, inner r d) ∧ BTBMS.relKey r e.2 < cap (n+1)

theorem row_iff (n r : Nat) (c : Col) : rowOK n (r,col c) = true ↔ conditions n r c := by
  rw [rowOK,Bool.and_eq_true,ordered_iff,entries,List.all_eq_true,List.forall_mem_map]
  simp only [slot_iff,conditions]

theorem conditions_iff (n : Nat) (E : BTBMS.Forest) : spxAll (conditions n) 0 E ↔
    CondV E ∧ CondI E ∧ CondH E ∧ Bounded (n+1) E := by
  rw [condV_iff_lt,condH_iff_hrel_D3]
  constructor
  · intro h
    have point (e : BTBMS.EntryAddr) (p : Nat) (H : BTBMS.Forest)
        (a : E.entryAt e = some (p,H)) : p < e.col.num 0 ∧ ∀ c ∈ H.cols, inner (e.col.num 0) c := by
      obtain ⟨c,hc,he⟩ := BTBMS.Tree.colAt_of_entryAt a
      exact ((h _ _ hc).2 (p,H) (List.mem_of_getElem? he)).1
    exact ⟨fun e _ p H a => (point e p H a).1,
      fun e _ p H a _ => (point e p H a).2,fun _ _ hc => (h _ _ hc).1,
      fun _ _ hc e he => ((h _ _ hc).2 e he).2⟩
  · rintro ⟨v,i,h,b⟩ a c hc
    refine ⟨h _ _ hc,?_⟩
    rintro ⟨p,H⟩ hp
    obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp hp
    have he : E.entryAt ⟨a,j⟩ = some (p,H) := by simp [BTBMS.Tree.entryAt,hc,hj]
    have mem := (BTBMS.Tree.mem_entryAddrs_iff E _).mpr (Option.isSome_iff_exists.mpr ⟨_,he⟩)
    refine ⟨⟨v _ mem _ _ he,?_⟩,b _ _ hc _ hp⟩
    intro d hd
    exact i _ mem _ _ he (by rintro rfl; cases hd) d hd

theorem check_iff (n w : Nat) (E : BTBMS.Forest) : check n (enc E) w = true ↔
    Encodable.encode (rows (enc E)) = w ∧ CondV E ∧ CondI E ∧ CondH E ∧ Bounded (n+1) E := by
  rw [check,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,← conditions_iff]
  have l := ledger_iff (fun r c => rowOK n (r,c) = true) 0 E
  simp only [Nat.zero_add,Prod.mk.eta,row_iff] at l
  exact and_congr Iff.rfl l

theorem total_check (n : Nat) : Total n (check n) := by
  intro x p
  obtain ⟨E,rfl,s,b⟩ := descendants p
  have t := std_inL s
  exact ⟨_,(check_iff _ _ _).mpr ⟨rfl,t.1,t.2.1,t.2.2.1,b⟩⟩

theorem reject_top (n w : Nat) : check n (WeakE.Fn n) w = false := by
  rw [← enc_top]
  exact Bool.eq_false_iff.mpr fun h => not_bounded_top n ((check_iff _ _ _).mp h).2.2.2.2

theorem compiled (n : Nat) : Nonempty (Programs n (check n)) := compile n (pr_check n)

end R5WCode
