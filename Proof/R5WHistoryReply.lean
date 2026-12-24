import R5WHistoryGraphs
import R5KRankSupport

/-! One-based replies. A query is the first k entries of a column at t.
The raw two-cursor program accepts this prefix without normalising it first. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace R5WHistory
open R5WInternal R5WCode Encodable Denumerable OneY.PairPTO.ACA
open BTBMS BTBMS.Scan BTBMS.Closure R4Validity
open Primrec (fst snd const)
noncomputable section

def Extra.and {m : Nat} (a b : Extra m) : Extra m where
  check R x := a.check R x ∧ b.check R x
  pr := a.pr.and b.pr
  std x h := ⟨a.std x h,b.std x h⟩

abbrev Args := (Nat × Nat) × Nat × Nat

def scan (a : Args) (i : Nat) : Nat :=
  let c := (ofNat TBMS.Native.Column ((cells a.1.1).getD i 0)).entries
  let q := (ofNat TBMS.Native.Column a.2.1).entries.take a.2.2
  ((TBMSY.BTBMS.NER.Raw.retain (i+1) (a.1.2-i) c q).head?.getD (0,.nil)).1

theorem scan_pr : Primrec₂ scan := by
  have a := @fst Args Nat _ _
  have c := (Primrec.list_getD 0).comp (cells_pr.comp (fst.comp (fst.comp a))) snd
  have col := pr_entries.comp (Primrec.ofNat TBMS.Native.Column)
  have q := Primrec.list_take.comp (snd.comp (snd.comp a)) (col.comp (fst.comp (snd.comp a)))
  have d := Primrec.nat_sub.comp (snd.comp (fst.comp a)) snd
  have r := R5KProgram.pr_retain.comp (((Primrec.succ.comp snd).pair d).pair ((col.comp c).pair q))
  exact .mk (fst.comp (Primrec.option_getD.comp (Primrec.list_head?.comp r) (const (0,TBMS.Native.Expr.nil))))

def asks (t : Nat) (q : Col) (k : Nat) : List (WithTop Key) :=
  cutQuery ((keys t q).map (fun x : Key => (↑x : WithTop Key))) k

def request (x t : Nat) (q : Col) (k : Nat) : Args := ((x,t),encode (col q),k)

theorem reply_std {x t i : Nat} {E : Forest} {o : ColAddr} (num : o.num 0 = i)
    (bound : i ≤ t) (eq : (cells x).getD i 0 = encode (col ((E.colAt o).getD [])))
    (q : Col) (k : Nat) : scan (request x t q k) i = encode (resp E (actualKeys E) o (asks t q k)) := by
  let c := (E.colAt o).getD []
  have key : actualKeys E o = (keys i c).map (fun x : Key => (↑x : WithTop Key)) := by
    rw [actualKeys,num,keys,List.map_map];rfl
  have query : asks t q k = nu ((keys t (q.take k)).map (fun x : Key => (↑x : WithTop Key))) := by
    simp only [asks,cutQuery,keys,List.map_take]
  simp only [scan,request,eq,ofNat_encode,entries,← List.map_take,retain_eq bound,resp,key,
    query,cursor_nu,cursor_map (α := Key) (β := WithTop Key) WithTop.coe_strictMono,← cursor_eq_scanCount,List.head?_map,List.head?_drop]
  unfold c
  generalize scanCount _ _ = j
  cases h : ((E.colAt o).getD [])[j]? <;> rfl

variable {N : Type} [LinearOrder N] [Zero N] {W : Nat → N → N → Prop} (R : RawModel W)

def args (x t c k : N) := R.pair (R.pair x t) (R.pair c k)

def respond : Raw.Func := compute (fun z => scan (ofNat Args z.unpair.1) z.unpair.2)
  (scan_pr.comp ((Primrec.ofNat Args).comp (fst.comp Primrec.unpair)) (snd.comp Primrec.unpair))

def reply (a i : N) := respond R (R.pair a i)

theorem respond_pr : Raw.PR respond := compute_pr _ _

theorem reply_eq (a : Args) (i : Nat) : reply StdM (encode a) i = scan a i := by
  rw [reply,respond,compute_std,show StdM.pair = Nat.pair from rfl,Nat.unpair_pair,ofNat_encode]

/-- Evaluate the reachability table at a fixed target. Failed replies are zero. -/
noncomputable def flag (a : Args × Nat) (i : Nat) : Nat :=
  let n := scan a.1 i
  if i = a.2 then 1 else if n = 0 then 0 else if h : n-1 < i then flag a (n-1) else 0
termination_by i

theorem flag_pr : Primrec₂ flag := by
  apply pr_table _ (fun z l =>
    let n := scan z.1.1 z.2
    if z.2 = z.1.2 then 1 else if n = 0 then 0 else
      if n-1 < z.2 then l.getD (n-1) default else 0)
  · have i := snd.comp (@fst ((Args × Nat) × Nat) (List Nat) _ _)
    have n := scan_pr.comp (fst.comp (fst.comp fst)) i
    have p := Primrec.nat_sub.comp n (const 1)
    exact .mk (Primrec.ite (Primrec.eq.comp i (snd.comp (fst.comp fst))) (const 1)
      (Primrec.ite (Primrec.eq.comp n (const 0)) (const 0)
      (Primrec.ite (Primrec.nat_lt.comp p i) ((Primrec.list_getD default).comp snd p) (const 0))))
  intro a i l h
  rw [flag]
  dsimp only
  split_ifs with _ _ lt
  all_goals first | rfl | exact h _ lt

def lookup : Raw.Func := compute (fun z => flag (ofNat (Args × Nat) z.unpair.1) z.unpair.2)
  (flag_pr.comp ((Primrec.ofNat (Args × Nat)).comp (fst.comp Primrec.unpair)) (snd.comp Primrec.unpair))

theorem lookup_pr : Raw.PR lookup := compute_pr _ _

def Reaches (a i p : N) := lookup R (R.pair (R.pair a p) i) = R.one

def Correct (a t : N) := ∀ i < t, ∀ p < t, Reaches R a i p ↔
    i = p ∨ ∃ j < i, reply R a i = R.S j ∧ Reaches R a j p

variable {f g h : Raw.Func}

theorem reaches_pr (a : Raw.PR f) (i : Raw.PR g) (p : Raw.PR h) :
    Raw.PRPred (fun A z => Reaches A (f A z) (g A z) (h A z)) :=
  (lookup_pr.comp ((a.pair p).pair i)).eq Raw.PR.zero.succ

theorem correct_pr : R5WInternal.Reads (fun A => Correct A) := by
  intro f g a t
  have i := Raw.PR.id.left.right
  have p := Raw.PR.id.right
  have v := a.comp Raw.PR.id.left.left
  have step := (((respond_pr.comp (v.pair i)).comp Raw.PR.id.left).eq p.succ).and
    (reaches_pr (v.comp Raw.PR.id.left) p Raw.PR.id.left.right)
  have c := (reaches_pr v i p).iff ((i.eq p).or (step.exBound i))
  refine ((c.allBound (t.comp Raw.PR.id.left)).allBound t).of_iff ?_
  intro M _ _ V A z
  simp only [Correct,reply,A.left_pair,A.right_pair]

theorem flag_eq (a : Args) (i p : Nat) : Reaches StdM (encode a) i p ↔ flag (a,p) i = 1 := by
  change lookup StdM (Nat.pair (encode (a,p)) i) = 1 ↔ _
  rw [lookup,compute_std,Nat.unpair_pair,ofNat_encode]

theorem flag_step (a : Args) (i p : Nat) : Reaches StdM (encode a) i p ↔
    i = p ∨ ∃ j < i, reply StdM (encode a) i = StdM.S j ∧ Reaches StdM (encode a) j p := by
  simp only [flag_eq,reply_eq,show StdM.S = Nat.succ from rfl]
  rw [flag]
  by_cases e : i = p
  · simp [e]
  cases h : scan a i with
  | zero => simp [e]
  | succ n => by_cases l : n < i <;> simp [e,l]

theorem correct_std (a t : Nat) : Correct StdM a t := by
  obtain ⟨b,rfl⟩ : ∃ b : Args, encode b = a := ⟨_,encode_ofNat a⟩
  exact fun i _ p _ => flag_step b i p
end
end R5WHistory
