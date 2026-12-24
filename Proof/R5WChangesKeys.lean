import R5WChangesBlock

/-! Delete the actual consumed heads at the child, compare against the
retained suffix at the sender, and raise all internal references there. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace R5WChanges
open BTBMS BTBMS.Closure R4Validity R5KRank
open R5WInternal R5WHistory R5WCode OneY.PairPTO.ACA Encodable Denumerable
open Primrec (fst snd const)
noncomputable section

def suffix : Raw.Func := compute (fun z => encode (TBMS.Native.Column.ofEntries
  ((ofNat TBMS.Native.Column z.unpair.1).entries.drop z.unpair.2))) (Primrec.encode.comp
    (pr_ofEntries.comp (Primrec.list_drop.comp (snd.comp Primrec.unpair)
      (pr_entries.comp ((Primrec.ofNat TBMS.Native.Column).comp (fst.comp Primrec.unpair))))))

def remain (a : Args) (i : Nat) :=
  let c := (ofNat TBMS.Native.Column ((cells a.1.1).getD i 0)).entries
  let q := (ofNat TBMS.Native.Column a.2.1).entries.take a.2.2
  TBMS.Native.Column.ofEntries (TBMSY.BTBMS.NER.Raw.retain (i+1) (a.1.2-i) c q)

theorem remain_pr : Primrec₂ remain := by
  have a := @fst Args Nat _ _
  have c := (Primrec.list_getD 0).comp (cells_pr.comp (fst.comp (fst.comp a))) snd
  have col := pr_entries.comp (Primrec.ofNat TBMS.Native.Column)
  have q := Primrec.list_take.comp (snd.comp (snd.comp a)) (col.comp (fst.comp (snd.comp a)))
  have d := Primrec.nat_sub.comp (snd.comp (fst.comp a)) snd
  exact .mk (pr_ofEntries.comp (R5KProgram.pr_retain.comp (((Primrec.succ.comp snd).pair d).pair
    ((col.comp c).pair q))))

def kept : Raw.Func := compute (fun z => encode (remain (ofNat Args z.unpair.1) z.unpair.2))
  (Primrec.encode.comp (remain_pr.comp ((Primrec.ofNat Args).comp (fst.comp Primrec.unpair))
    (snd.comp Primrec.unpair)))

variable {N : Type} [LinearOrder N] [Zero N] {W : Nat → N → N → Prop} (R : RawModel W)
  {f g h r : Raw.Func}

def child (s t k : N) := whole R s t (suffix R (R.pair (get R s t) (R.S k)))
def mother (s t k i : N) := whole R s i (kept R (R.pair (query R s t k) i))
def raised (s t k i : N) := R.left (move R (R.S i) (diff R (R.pair t i)) (mother R s t k i))

theorem query_pr (s : Raw.PR f) (t : Raw.PR g) (k : Raw.PR h) :
    Raw.PR (fun A z => query A (f A z) (g A z) (h A z)) := args_pr s t (get_pr s t) k.succ

theorem child_pr (s : Raw.PR f) (t : Raw.PR g) (k : Raw.PR h) :
    Raw.PR (fun A z => child A (f A z) (g A z) (h A z)) := whole_pr s t
  ((show Raw.PR suffix from compute_pr _ _).comp ((get_pr s t).pair k.succ))

theorem mother_pr (s : Raw.PR f) (t : Raw.PR g) (k : Raw.PR h) (i : Raw.PR r) :
    Raw.PR (fun A z => mother A (f A z) (g A z) (h A z) (r A z)) := whole_pr s i
  ((show Raw.PR kept from compute_pr _ _).comp ((query_pr s t k).pair i))

theorem raised_pr (s : Raw.PR f) (t : Raw.PR g) (k : Raw.PR h) (i : Raw.PR r) :
    Raw.PR (fun A z => raised A (f A z) (g A z) (h A z) (r A z)) :=
  (move_pr i.succ (diff_pr.comp (t.pair i)) (mother_pr s t k i)).left

variable {E F : Forest} {π : Route} {p : Line} {i j k : Nat}

theorem rowAt (v : Context E π p F) (l : i < F.cols.length) :
    get StdM (lineCode p F) (p.length+i) = encode (col F.cols[i]) :=
  stack_get (v.look (List.getElem?_eq_getElem l))

theorem child_std (src : BTBMS.Scan.InL E) (v : Context E π p F) (l : i < F.cols.length) :
    child StdM (lineCode p F) (p.length+i) k = encode (enc (residual E ⟨π,i⟩ (k+1))) := by
  rw [child,rowAt v l,suffix,compute_std,show StdM.pair = Nat.pair from rfl,Nat.unpair_pair,
    ofNat_encode,entries,← List.map_drop]
  exact whole_std src v l _

theorem query_std (v : Context E π p F) (l : i < F.cols.length) :
    query StdM (lineCode p F) (p.length+i) k = encode (request (lineCode p F) (p.length+i) F.cols[i] (k+1)) := by
  rw [query,rowAt v l];rfl

theorem remain_std (s t i k : Nat) (a : ColAddr) (c q : Col) (num : a.num 0 = i)
    (l : i ≤ t) (h : E.colAt a = some c) (g : get StdM s i = encode (col c)) :
    kept StdM (StdM.pair (encode (request s t q k)) i) =
      encode (col (c.drop (BTBMS.Scan.cursor (BTBMS.Scan.actualKeys E a) (asks t q k)))) := by
  rw [get_std] at g
  have key : BTBMS.Scan.actualKeys E a = (keys i c).map (fun x : Key => (↑x : WithTop Key)) := by
    rw [BTBMS.Scan.actualKeys,num,keys,List.map_map,h];rfl
  have a1 : asks t q k = BTBMS.Scan.nu ((keys t (q.take k)).map (fun x : Key => (↑x : WithTop Key))) := by
    simp only [asks,BTBMS.Scan.cutQuery,keys,List.map_take]
  rw [kept,compute_std,show StdM.pair = Nat.pair from rfl,Nat.unpair_pair,ofNat_encode]
  simp only [remain,request,g,ofNat_encode,entries,← List.map_take,retain_eq l,key,a1,
    BTBMS.Scan.cursor_nu,BTBMS.Scan.cursor_map (α := Key) (β := WithTop Key) WithTop.coe_strictMono,
    ← BTBMS.Scan.cursor_eq_scanCount]
  rfl

theorem mother_std (src : BTBMS.Scan.InL E) (v : Context E π p F) (l : i < F.cols.length)
    (h : j < i) :
    mother StdM (lineCode p F) (p.length+i) k (p.length+j) =
    encode (enc (residual E ⟨π,j⟩ (BTBMS.Scan.cursor (BTBMS.Scan.actualKeys E ⟨π,j⟩)
      (BTBMS.Scan.cutQuery (BTBMS.Scan.actualKeys E ⟨π,i⟩) (k+1))))) := by
  rw [mother,query_std v l,remain_std _ _ _ _ _ _ _ (v.number j) (by omega)
    (v.current (List.getElem?_eq_getElem (h.trans l))) (rowAt v (h.trans l)),whole_std src v (h.trans l),
    ← v.number i,asks_cut (v.current (List.getElem?_eq_getElem l))]
end
end R5WChanges
