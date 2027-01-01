import R5ZSiteRunEdge
import R5ZRaiseImageBTBound

/-! 以原生有限 ε 叶作升层整表。任意有序名册下的同册比较。 -/
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 15000
namespace R5ZSiteRun
open R5Z.Cantor R5Z.Cantor.Queries BTBMS R5ZFan R5ZZoneBTRun R5ZRaisedBT R5ZSupportBT
open R5ZRaiseImageBT (rebuildHead body)
open R5ZTreeBT (prepared book depth raiseHead)
open R5ZSiteTwo (col11)
open R5ZRenameBT (least)
open R5WReselectReview (Cut)

def top (n : ℕ) : Forest := .node ([] :: List.replicate n doubleRoot)

theorem top_native (n : ℕ) : ∃ x : Cut, x.val.val = top n ∧ Strong x.val.val := by
  cases n with
  | zero => exact R5ZBTAdmit.root_exists
  | succ n =>
    obtain ⟨x,k,h,_⟩ := finite_rank n
    exact ⟨x,k.symm,h.1⟩

theorem realB (n : ℕ) : RealHead (b n) ∧ primary (b n) = top n := by
  obtain ⟨x,e,h⟩ := top_native n
  have t := R5ZRaiseImageBT.real h
  have k := R5ZRaiseImageBT.direct_primary ((strong_raw _).mp h).1
  have r : rebuildHead x.val.val = b n := by
    rw [e,rebuildHead,body,top,Tree.cols,List.tail_cons,List.map_replicate];rfl
  rw [r] at t k;exact ⟨t,k.trans e⟩

private theorem scan_zero (m : Bool) (s : Forward) (i n : ℕ) :
    (read m s i (List.replicate n col11)).2 = [] := by
  induction n generalizing s i with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ,read_cons,show trigger m col11 = none by cases m <;> rfl]
    exact ih (s ++ [some i]) (i+1)

theorem blank (n : ℕ) : (lifted (b n)).2 = [] := scan_zero true [none,some 0] 1 n

theorem emptyB (n : ℕ) : ordinary.support (b n) = [] := by
  change Codec.forests.directory (values (b n)) = []
  have k : (zones (b n)).2 = [] := by
    rw [zones_eq,b,Tree.cols,read_cons,show trigger false doubleRoot = none by rfl]
    exact scan_zero false [some 0,some 1] 2 n
  rw [values,k];rfl

theorem scan_top (n : ℕ) : scanLetters (top n) = List.replicate n least := by
  cases n with
  | zero => rfl
  | succ n => exact R5ZRenameBT.finite_scan n

theorem upB (n : ℕ) : raiseHead (b n) = some (top n) ∧
    word (b n) = some (List.replicate n least) ∧ encode (b n) = some (List.replicate n least) ∧
    Installed (book (b n)) (b n) (List.replicate n least) ∧
    decode (depth (b n)) (book (b n)) (List.replicate n least) = some (b n) := by
  obtain ⟨t,p,r⟩ := raise (realB n).1.1
  obtain rfl : t = top n := (r.blank (blank n)).1.trans (realB n).2
  obtain ⟨u,g,_,_,w,e,h,_,d⟩ := R5ZRaiseNativeBT.run (realB n).1
  obtain rfl := Option.some.inj (g.symm.trans p)
  rw [← scan_top];exact ⟨p,w,e,h,d⟩

variable {w : Book}

theorem raisedB (q : Named.BookOrder Codec.forests B w) (n : ℕ) : Raised w (b n) (top n) := by
  have a : Paired (Charged w) (lifted (b n)).2 [] := by rw [blank];exact .nil
  obtain ⟨t,_,r⟩ := R5ZRaisedBT.mount q (realB n).1.1 a
  rw [← (realB n).2,← (r.blank (blank n)).1];exact r

theorem price_one (w : Book) : Charged w (plain rootBT) rootBT := by
  have p := prepared next_realB.1 (w:=plain rootBT) (by exact .head _)
  obtain ⟨x,e,_⟩ := R5ZBTAdmit.root_exists
  refine ⟨p,rfl,.low [.zero],x,⟨?_,p.native⟩,.low ?_ ?_,e.symm,?_⟩
  · exact .tail (a:=⟨.more .zero .zero,(Codec.forests.read rootBT).budget,by decide +kernel⟩) rfl
  · exact .add .empty .empty (fun _ k => (List.not_mem_nil k).elim) (by intro _ h;contradiction)
  · intro _ k;contradiction
  · change R5TriProbe.R x = Ordinal.omega0 ^ (0 : Ordinal.{0}) + 0
    rw [unit.mp e];simp

theorem raisedNext (q : Named.BookOrder Codec.forests B w) : Raised w nextB Seven.startB := by
  have p : Paired (Charged w) (lifted nextB).2 [rootBT] := .cons ⟨price_one w,⟨[],rfl⟩⟩ .nil
  obtain ⟨t,g,r⟩ := R5ZRaisedBT.mount q next_realB.1 p
  obtain rfl : t = Seven.startB := Option.some.inj g.symm
  exact r

theorem top_lt (n : ℕ) : top n < Seven.startB := by
  cases n with
  | zero => decide +kernel
  | succ n =>
    obtain ⟨s,t,j,k,e⟩ := Seven.begin_pair
    obtain ⟨u,g,l⟩ := Small.nativeB n
    change finite n < Seven.startB
    rw [← g,← k,← R5TriProbe.compare,l,← e]
    have r := Seven.limit_at
    rw [← j,y_score] at r
    rw [r];exact (Small.range (Small.epsilon n)).mp ⟨n,rfl⟩

theorem below_start {t : Forest} (p : ∃ x : Cut, t = x.val.val) (v : Strong t)
    (l : t < Seven.startB) : ∃ n, t = top n := by
  by_cases a : t = rootBT
  · exact ⟨0,a⟩
  obtain ⟨x,rfl⟩ := p
  have f := (leaf_iff x).mp ⟨v,a⟩
  obtain ⟨s,u,j,k,e⟩ := Seven.begin_pair
  have r := Seven.limit_at
  rw [← j,y_score,e] at r
  rw [← k,← R5TriProbe.compare,r] at l
  obtain ⟨n,q⟩ := (Small.range f).mpr l
  obtain ⟨z,m,g⟩ := Small.nativeB n
  obtain rfl : x = z := B.unique (q.symm.trans g.symm)
  exact ⟨n+1,m⟩

theorem headsB {h : Forest} (v : RealHead h) : (∃ n, h = b n) ↔ h < nextB := by
  obtain ⟨t,_,a⟩ := raise v.1
  have e := raisedNext a.order
  constructor
  · rintro ⟨n,rfl⟩
    exact ((raisedB a.order n).compare e).mpr (top_lt n)
  intro l
  obtain ⟨p,g,_⟩ := R5ZRaiseNativeBT.native a v
  obtain ⟨n,rfl⟩ := below_start p g ((a.compare e).mp l)
  have k := raisedB a.order n
  exact ⟨n,le_antisymm (le_of_not_gt (mt (k.compare a).mp (lt_irrefl _)))
    (le_of_not_gt (mt (a.compare k).mp (lt_irrefl _)))⟩

theorem monoB : StrictMono b := by
  apply strictMono_nat_of_lt_succ
  intro n
  obtain ⟨_,_,r⟩ := raise (realB n).1.1
  rw [(raisedB r.order n).compare (raisedB r.order (n+1))]
  cases n with
  | zero => decide +kernel
  | succ n =>
    obtain ⟨u,k,p⟩ := Small.nativeB n
    obtain ⟨v,l,q⟩ := Small.nativeB (n+1)
    change finite n < finite (n+1)
    rw [← k,← l,← R5TriProbe.compare,p,q]
    exact Small.increase (by omega)

end R5ZSiteRun
