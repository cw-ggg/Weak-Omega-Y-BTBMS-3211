import R5WChangesKeys
import R5WColors

/-! Compare physical prefixes by the number of entries removed by retain. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace R5WChanges
open R5WInternal R5WHistory R5WCode OneY.PairPTO.ACA Encodable Denumerable
open TBMSY.BTBMS.NER.Raw
noncomputable section
variable {N : Type} [LinearOrder N] [Zero N] {W : Nat → N → N → Prop} (R : RawModel W)
  {n : Nat} {f g h r : Raw.Func}

def count (s t k i : N) := diff R (R.pair (len R (get R s i)) (len R (kept R (R.pair (query R s t k) i))))

def Counted (s t k i : N) :=
  count R s t k i ≤ len R (get R s i) ∧
  kept R (R.pair (query R s t k) i) = suffix R (R.pair (get R s i) (count R s t k i))

theorem count_pr (s : Raw.PR f) (t : Raw.PR g) (k : Raw.PR h) (i : Raw.PR r) :
    Raw.PR (fun A z => count A (f A z) (g A z) (h A z) (r A z)) :=
  diff_pr.comp ((len_pr (get_pr s i)).pair (len_pr ((show Raw.PR kept from compute_pr _ _).comp
    ((query_pr s t k).pair i))))

theorem counted_pr (s : Raw.PR f) (t : Raw.PR g) (k : Raw.PR h) (i : Raw.PR r) :
    Raw.PRPred (fun A z => Counted A (f A z) (g A z) (h A z) (r A z)) := by
  have a := (show Raw.PR kept from compute_pr _ _).comp ((query_pr s t k).pair i)
  have c := count_pr s t k i
  have b := (show Raw.PR suffix from compute_pr _ _).comp ((get_pr s i).pair c)
  refine (((len_pr (get_pr s i)).lt c).neg.and (a.eq b)).of_iff ?_
  intro M _ _ Y B x
  simp only [Counted,not_lt]

open TBMS.Native in
theorem remaining (r d : Nat) (xs ys : List Entry) : ∃ j ≤ xs.length, retain r d xs ys = xs.drop j := by
  match xs,ys with
  | [], _ => exact ⟨0,le_rfl,by rw [retain];rfl⟩
  | _::_, [] => exact ⟨0,Nat.zero_le _,by rw [retain];rfl⟩
  | x::xs,y::ys =>
    rw [retain]
    cases cmp (raise (r) d x.2) y.2 with
    | lt =>
      obtain ⟨j,h,e⟩ := remaining r d xs (y::ys)
      exact ⟨j+1,Nat.succ_le_succ h,e⟩
    | eq =>
      obtain ⟨j,h,e⟩ := remaining r d xs ys
      exact ⟨j+1,Nat.succ_le_succ h,e⟩
    | gt => exact remaining r d (x::xs) ys
termination_by xs.length + ys.length

theorem counted_std (s t k i : Nat) : Counted StdM s t k i := by
  let a : Args := ((s,t),get StdM s t,k+1)
  let xs := (ofNat TBMS.Native.Column (get StdM s i)).entries
  let ys := (ofNat TBMS.Native.Column (get StdM s t)).entries.take (k+1)
  obtain ⟨j,l,h⟩ := remaining (i+1) (t-i) xs ys
  have e : kept StdM (StdM.pair (query StdM s t k) i) = encode (TBMS.Native.Column.ofEntries (xs.drop j)) := by
    change kept StdM (StdM.pair (encode a) i) = _
    rw [kept,compute_std,show StdM.pair = Nat.pair from rfl,Nat.unpair_pair,ofNat_encode,← h]
    simp only [remain,a,xs,ys,get_std]
  have d : len StdM (get StdM s i) = xs.length := by
    have u := len_col (ofNat TBMS.Native.Column (get StdM s i))
    rwa [encode_ofNat] at u
  have c : count StdM s t k i = j := by
    rw [count,diff_std,d,e,len_col,R4Lower.entries,List.length_drop];omega
  rw [Counted,c,d,e,suffix,compute_std,show StdM.pair = Nat.pair from rfl,Nat.unpair_pair]
  exact ⟨l,rfl⟩

open BTBMS R4Validity R5WColors

theorem count_std {s t k i : Nat} {x y : Col} (l : i ≤ t)
    (a : get StdM s i = encode (col x)) (b : get StdM s t = encode (col y)) :
    count StdM s t k i = scanCount (keys i x) (keys t (y.take (k+1))) := by
  have e : query StdM s t k = encode (request s t y (k+1)) := by rw [query,b];rfl
  have h := BTBMS.Scan.cursor_le_length (keys i x) (keys t (y.take (k+1)))
  rw [← BTBMS.Scan.cursor_eq_scanCount,show (keys i x).length = x.length by simp [keys]] at h
  rw [count,e,diff_std,a,kept,compute_std,show StdM.pair = Nat.pair from rfl,Nat.unpair_pair,
    ofNat_encode,remain]
  rw [get_std] at a
  simp only [request,a,ofNat_encode,len_col,entries,← List.map_take,retain_eq l,R4Lower.entries,
    List.length_map,List.length_drop]
  omega

theorem covers_std {s t k i j : Nat} {x y : Col} (l : i ≤ t) (n : Nat)
    (a : get StdM s i = encode (col x)) (b : get StdM s t = encode (col y)) (h : j < x.length) :
    j < count StdM s t k i ↔ slots n ((row i x).take (j+1)) ≤ slots n ((row t y).take (k+1)) := by
  rw [count_std l a b,show (row t y).take (k+1) = keys t (y.take (k+1)) by rw [keys,List.map_take];rfl]
  exact scan_iff (src := keys i x) n (by simpa only [keys,List.length_map] using h)
end
end R5WChanges
