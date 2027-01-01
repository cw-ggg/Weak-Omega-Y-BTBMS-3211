import R5ZFrontPrepareSeed
set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace R5ZFrontPrepare
open BTBMS BTBMS.Scan BTBMS.Closure R5Z R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History R5Z.HistRun
open R5Z.HistLocal R5Z.HistStart R5Z.HistPrefix R5Z.HistEntry
open R5ZStableCrownBT R5ZStableManyBT R5ZStableProtectBT
open R5ZFrontProtect (AtVisits Remaining)
open R5ZFrontBTReturn (Prepared Layout FlatFee TreeB)
open R5ZStableBT (decodeHead)
variable {A B P R S T U V : Stack} {b c : Column} {x z n : ℕ} {D E F G H J K W : Forest}
  {L : List Patch} {v : Bool} {ts : List TreeB}

/-- 反射高段只用已经退号的列序。 -/
theorem reflect_scan (fit : Fit (x+1) (forest P)) (sc : Scanned (x+1) one (shift x 1 (forest P)).cols) :
    Scanned x one P := by
  intro B c R eq
  have n := (read_fit fit eq).ord
  have y := sc (B.map (move x 1)) (move x 1 c) (R.map (move x 1)) (by
    rw [PhysBT.shift_cols];change P.map _ = _;rw [eq,List.map_append,List.map_cons])
  rw [List.length_map,show x+1+1+B.length=x+1+B.length+1 by omega] at y
  by_contra off
  have k := under_shift 1 (show x ≤ x+1+B.length by omega) (earlyOne x) (fail_low n off)
  exact (lt_irrefl _ (separate (History.high_iff.mpr ⟨k.1,y⟩) k))

theorem split (f : Flag A b v) (e : Earlier A.length b) (n : Noninc (tokens (priceRow A.length b)))
    (fit : Fit (A.length+1) (forest T)) (sc : Scanned A.length one P)
    (lay : T = P ++ (shift (A.length+1) P.length W).cols) (cap : HeadBound A.length b W.cols) :
    P = top A.length one T := by
  have w := (split_fit fit lay).2
  obtain ⟨S⟩ := W
  cases S with
  | nil =>
    change T = P ++ [] at lay
    rw [List.append_nil] at lay
    rw [lay,full_high sc]
  | cons c R =>
    rw [PhysBT.shift_cols] at lay
    change T = P ++ (c::R).map _ at lay
    rw [List.map_cons] at lay
    rw [lay]
    apply (splitGate sc _).1
    have ord := (read_fit fit lay).ord
    apply fail_low ord
    intro high
    have above := History.high_iff.mpr ⟨ord,high⟩
    have pay : paysFirst c A.length := by
      have line := (fit_cons.mp w).1
      obtain ⟨d,U,rfl⟩ := List.exists_cons_of_ne_nil line.live
      have l := line.ear d List.mem_cons_self
      have eq : shiftVal (A.length+1) P.length d.1 = d.1 := by rw [shiftVal,if_neg l.not_ge]
      have u := first_ge (test_below high) ((first_moved (x:=d.1) _ _).mpr rfl)
      rw [eq] at u
      exact congrArg some (show d.1 = A.length by omega)
    have bound := cap c R rfl pay
    rw [low_as_head _ f.pos] at bound
    have cmp := shift_le_shift_D3 (A.length+1) P.length bound
    change shift _ _ (forest [c]) ≤ shift _ _ (forest [headColumn A.length (A.length+1) b one]) at cmp
    rw [Phys.shift_cols,Phys.shift_cols,List.map_singleton,List.map_singleton,crown_shift e (earlyOne _)] at cmp
    exact (separate above (crown_below e n (earlyOne _) (by simp [Noninc,one]) P)).not_ge cmp

theorem gate (f : Flag A b v) (line : Line A.length b) (u : Unwrap A.length b v U T)
    (a : OrderTest A.length b U T) : Gate A.length b U T := by
  refine ⟨a,?_⟩
  have idle (eq : T = U) : [] = top A.length one T :=
    split f line.ear line.ord a.fit (P:=[]) (W:=forest U) (by simp [Scanned])
      (by rw [eq,List.length_nil,shift_zero];rfl) a.first
  unfold Unwrap at u
  unfold raised
  split at u
  · rename_i hit
    rw [if_pos hit]
    dsimp only at u
    split at u
    · rename_i off
      rw [←idle u,off.2];rfl
    obtain ⟨P,W,j,y,lay⟩ := u
    have sc := reflect_scan (split_fit a.fit lay).1 (by rw [j];exact scanned _ _ _)
    have cap : HeadBound A.length b W.cols := by
      split at y
      · rename_i gone
        obtain ⟨R,rfl⟩ := List.head?_eq_some_iff.mp hit
        rw [List.tail_cons] at y
        intro c S h m
        exact (HistRun.first_le (a.later _ W (congrArg (List.cons _) y) gone c S h m) rfl).elim
          (fun _ k => by obtain rfl := Option.some.inj k.1;exact k.2)
      rw [y];exact a.first
    rw [←split f line.ear line.ord a.fit sc lay cap,j]
  rename_i miss
  rw [if_neg miss,←idle u.2];rfl

def TailFit (A S : Stack) := (A = [] ∧ ∃ T, S = []::T ∧ Fit 1 (forest T)) ∨ Fit A.length (forest S)

theorem walked (s : Shallow J.cols) (h : LowPre [] J.cols ([]::D.cols)) (f : Fit 1 D)
    (tr : Walk [] J.cols A U) : Shallow U ∧ ∃ S, LowPre A U S ∧ TailFit A S := by
  induction tr with
  | start => exact ⟨s,_,h,.inl ⟨rfl,_,rfl,by rw [unpack];exact f⟩⟩
  | @next B U T c _ r ih =>
    obtain ⟨sh,S,p,q⟩ := ih
    cases p with
    | cons act _ _ tail =>
      obtain rfl := read_low_single r act
      refine ⟨?_,_,tail,.inr ?_⟩
      · have t : Shallow U := fun _ m => sh _ (List.mem_cons_of_mem _ m)
        rcases r with ⟨_,rfl⟩|⟨_,_,a⟩
        · exact t
        exact shallow_unwrap a t
      rw [List.length_append,List.length_singleton]
      rcases q with ⟨rfl,Y,e,g⟩|q
      · rw [(List.cons.inj e).2];exact g
      exact (fit_cons.mp q).2

theorem walk_line (s : Shallow J.cols) (h : LowPre [] J.cols ([]::D.cols)) (f : Fit 1 D)
    (tr : Walk [] J.cols A (c::U)) (flag : Flag A c v) : Line A.length c := by
  obtain ⟨sh,S,p,q⟩ := walked s h f tr
  cases p with
  | @cons A R T U b c _ eq sl _ =>
    have e := unlifted (sh c List.mem_cons_self) eq sl
    subst b
    rcases q with ⟨rfl,Y,e,_⟩|q
    · obtain rfl := (List.cons.inj e).1
      exact (List.not_lt_nil _ flag.pos).elim
    exact (fit_cons.mp q).1

def Orders (J : Forest) := ∀ B c U, Walk [] J.cols B (c::U) → ∀ v, Flag B c v →
  ∀ T, Unwrap B.length c v U T → OrderTest B.length c U T

theorem gates (s : Shallow J.cols) (h : LowPre [] J.cols ([]::D.cols)) (f : Fit 1 D)
    (o : Orders J) : Gates J :=
  fun _ _ _ tr _ flag _ u => gate flag (walk_line s h f tr flag) u (o _ _ _ tr _ flag _ u)
/-- 无正价首笔时逐列检查自动成立。只看原写表，不量化中间表。 -/
def BareFirst (R : Stack) := ∀ b ∈ R, ∀ e ∈ b.head?, e.2 = Tree.empty

theorem BareFirst.off (a : BareFirst (c::U)) (f : Flag A c v) : False := by
  have t := f.pos
  cases c with
  | nil => exact List.not_lt_nil _ t
  | cons e c =>
    obtain ⟨p,H⟩ := e
    obtain rfl : H = Tree.empty := a _ List.mem_cons_self (p,H) (by simp)
    exact lt_irrefl [Tree.empty] t

theorem BareFirst.keep (a : BareFirst J.cols) (tr : Walk [] J.cols A U) : BareFirst U := by
  induction tr with
  | start => exact a
  | next _ r ih =>
    obtain rfl := (r.resolve_right (fun ⟨_,f,_⟩ => ih.off f)).2
    exact fun _ m => ih _ (List.mem_cons_of_mem _ m)

theorem BareFirst.orders (a : BareFirst J.cols) : Orders J :=
  fun _ _ _ tr _ f => ((a.keep tr).off f).elim
end R5ZFrontPrepare
