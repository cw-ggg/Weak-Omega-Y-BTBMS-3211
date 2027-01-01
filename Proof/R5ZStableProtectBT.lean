import R5ZStableCrownBTDomain
import R5ZStableProtectBTDemo
set_option maxHeartbeats 1800000
namespace R5ZStableProtectBT
open R5Z BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History R5Z.HistRun
open R5Z.HistLocal R5Z.HistStart R5Z.HistPrefix R5Z.HistEntry R5ZStableCrownBT R5ZStableManyBT
open R5ZStableBT (decodeHead encodeHead stable decode_std)
open R5ZZoneBTRun (RealHead)
open R5ZRenameBT (FiniteLeaves)
variable {x z i p : ℕ} {A B P R T U S X Y : Stack} {a b c : Column} {d D E F G H J K V W : Forest}
  {s Q : List Key} {t : Patch} {M : Menu} {L : List Patch} {o : ColAddr} {force : Bool}

theorem bare_both (A : Stack) (m : ∀ e ∈ b, e.2 = Tree.empty) :
    LowPost A [b] [b] ∧ LowPre A [b] [b] := by
  have off : ¬∃ v, Flag A b v := by
    rintro ⟨v,_,e⟩
    cases b with
    | nil => contradiction
    | cons a b =>
      obtain ⟨p,H⟩ := a
      obtain rfl : H = Tree.empty := m _ List.mem_cons_self
      contradiction
  constructor
  · refine .cons rfl ?_ .nil (.inl ⟨off,rfl⟩)
    intro i p H K a c
    obtain rfl := (Prod.mk.inj (Option.some.inj (a.symm.trans c))).2
    obtain rfl : H = Tree.empty := m _ (List.mem_of_getElem? a)
    exact .nil
  refine .cons (.inl ⟨off,rfl⟩) rfl ?_ .nil
  intro i p H K a c
  obtain rfl := (Prod.mk.inj (Option.some.inj (c.symm.trans a))).2
  obtain rfl : H = Tree.empty := m _ (List.mem_of_getElem? c)
  exact .nil

/-- 同一实际门开启为 false，在非空高段上两方向各走完整低遍。 -/
theorem optional_pass (v : Sample b c) :
    let T := lowColumn 1 b :: (shift 1 1 (forest [c])).cols
    Flag [[]] b false ∧ T ≠ [c] ∧ LowPost [] [[],b,c] ([]::b::T) ∧ LowPre [] ([]::b::T) [[],b,c] := by
  have gate := (example_flag v).1
  obtain ⟨ne,wrap,read⟩ := optional_change v
  have line := bare_both (b:=c) [[],b] (by rw [v.2];simp)
  have inner : ∀ (i p : ℕ) (H K : Forest), b[i]? = some (p,H) → b[i]? = some (p,K) →
      LowPost [[],b] H.cols K.cols ∧ LowPre [[],b] K.cols H.cols := by
    intro i p H K a t
    obtain rfl := (Prod.mk.inj (Option.some.inj (a.symm.trans t))).2
    have m := List.mem_of_getElem? a
    rw [v.1] at m
    obtain rfl := (Prod.mk.inj (List.mem_singleton.mp m)).2
    exact bare_both _ (by simp)
  have off : ¬∃ v, Flag [] [] v := by rintro ⟨_,_,e⟩;contradiction
  refine ⟨gate,ne,.cons rfl (by simp) (.cons rfl (fun _ _ _ _ a t => (inner _ _ _ _ a t).1)
    line.1 (.inr ⟨false,gate,wrap⟩)) (.inl ⟨off,rfl⟩),.cons (.inl ⟨off,rfl⟩) rfl (by simp)
    (.cons (.inr ⟨false,gate,read⟩) rfl (fun _ _ _ _ a t => (inner _ _ _ _ t a).2) line.2)⟩

/-- 首次纯口存在但高段为空时，也能直接计算实头，不用猜测或核对首笔输出。 -/
theorem generated (K : Forest) (off : ∀ s, pureTop 0 [] K = some s → top 0 s K.cols = []) :
    let E := forest ([]::K.cols)
    R5ZStableInflate.RootTop (decodeHead (encodeHead E)) E := by
  dsimp only
  rw [R5ZStableBT.decode_encode (y:=forest ([]::K.cols)) rfl]
  refine ⟨rfl,rfl,?_⟩
  rw [show (forest ([]::K.cols)).cols.tail = K.cols from rfl,unpack]
  cases g : pureTop 0 [] K with
  | none => rfl
  | some s => exact ⟨K,by rw [R5ZStableInflate.RootShift,off s g];rfl,rfl⟩

theorem computed (seed : Seed [] [] D) (check : VisitCheck [] [] D) (low : CanLow 0 [[]] D.cols)
    (visits : ∀ L, execute [] [] D = some L → Visits (finalBody 0 D L).cols) :
    ∃! L, execute [] [] D = some L ∧ Versions [] [] D L ∧
      ∃! K : Forest, Pre ReadGuard [[]] (finalBody 0 D L).cols K.cols ∧
        ∃! V : Forest, LowPost [] ([]::D.cols) V.cols ∧
          let d := encodeHead (forest ([]::K.cols))
          RealHead d → stable d = true → FiniteLeaves d →
            (∀ s, pureTop 0 [] K = some s → top 0 s K.cols = []) → TopRest [[]] K.cols → Result d V := by
  have body : PhysBT.body 0 D.cols = D := by
    have e := root_all seed.start.entry.fit.1
    have y : stays 0 = PhysBT.below 0 := by
      funext a;cases a with
      | nil => rfl
      | cons a W => cases a;rfl
    change forest (D.cols.takeWhile (stays 0)) = D at e
    rw [y] at e;exact e
  obtain ⟨L,⟨run,_,v,_,tail⟩,_⟩ := three body seed check low
  obtain ⟨K,⟨p,_,V,⟨w,_,j⟩,_⟩,_⟩ := tail (visits _ run)
  exact ⟨_,⟨run,v,K,⟨p,V,⟨w,fun u h f off => j _ u h f (generated K off)⟩,
    fun _ y => cols_inj (low_post_unique y.1 w)⟩,fun _ y => cols_inj (pre_unique (r:=ReadGuard) read_single y.1 p)⟩,
    fun _ y => Option.some.inj (y.1.symm.trans run)⟩

open R5ZStableInflate (BTree)

def ReadThree (d : Forest) (ts : List BTree) := ∃ J, Inflate (decodeHead d) J ∧ ReadBT J ts

def WriteThree (ts : List BTree) (d : Forest) := ∃ J E, WriteBT ts J ∧ Deflate J E ∧ encodeHead E = d

theorem packets (ok : Result d V) (domain : PacketDomain V) :
    ∃! ts, ReadThree d ts ∧ ∀ e, WriteThree ts e ↔ e = d := by
  obtain ⟨ts,⟨a,w⟩,_⟩ := packet_domain.mp domain
  refine ⟨ts,⟨⟨V,(ok.1 _).mpr rfl,a⟩,fun e => ?_⟩,?_⟩
  · rw [← ok.2.2 e]
    constructor
    · rintro ⟨J,E,g,p,b⟩;obtain rfl := (w J).mp g;exact ⟨E,p,b⟩
    rintro ⟨E,p,b⟩;exact ⟨V,E,(w _).mpr rfl,p,b⟩
  rintro us ⟨⟨J,g,b⟩,_⟩
  obtain rfl := (ok.1 _).mp g
  exact b.2.1.unique a.2.1

/-- 开门试放所见的一裸高段不受底体外同层余段影响。 -/
theorem trim_high (l : x ≤ z) (R : Stack) : top z one (PhysBT.body x R).cols = top z one R := by
  have a := high_part (scanned z one (PhysBT.body x R).cols)
    ((show top z one (PhysBT.body x R).cols <+: (PhysBT.body x R).cols from (read_high _ _ _ _).1).trans
      (show (PhysBT.body x R).cols <+: R from List.takeWhile_prefix _))
  have b := high_prefix z one R
  rw [← segmentSmall l R] at b
  have u := high_part (scanned z one R) (b.trans (List.takeWhile_prefix _))
  exact a.eq_of_length_le u.length_le

theorem trim_shift (x n : ℕ) (R : Stack) :
    (R.map (move (x+1) n)).takeWhile (PhysBT.below x) = (R.takeWhile (PhysBT.below x)).map (move (x+1) n) := by
  induction R with
  | nil => rfl
  | cons c R ih =>
    have y : PhysBT.below x (move (x+1) n c) = PhysBT.below x c := by
      cases c with
      | nil => rfl
      | cons a c =>
        obtain ⟨p,H⟩ := a
        simp only [move,mapCol_eq_map,List.map_cons,PhysBT.below,shiftVal]
        split <;> simp_all only [decide_eq_decide];omega
    rw [List.map_cons,List.takeWhile_cons,List.takeWhile_cons,y]
    split
    · rw [List.map_cons,ih]
    rfl

theorem extend_low (cap : LowBound x b (PhysBT.body x R).cols) : LowBound x b R := by
  intro W e c T h pay
  unfold LowBound at cap
  rw [trim_high le_rfl] at cap
  have layout : (PhysBT.body x R).cols = top x one R ++
      (shift (x+1) (top x one R).length (PhysBT.body x W.cols)).cols := by
    conv_lhs => rw [e,PhysBT.body,Tree.cols,List.takeWhile_append_of_pos (high_below (scanned _ _ _)),
      PhysBT.shift_cols,trim_shift]
    rw [PhysBT.shift_cols];rfl
  have head : (PhysBT.body x W.cols).cols = c::(PhysBT.body x T).cols := by
    rw [PhysBT.body,Tree.cols,h,List.takeWhile_cons,if_pos (payBelow pay)];rfl
  have next := cap _ layout _ _ head pay
  rw [trim_high (Nat.le_succ x)] at next;exact next

theorem full_low (u : RealHead d) (h : stable d = true) (f : FiniteLeaves d)
    (st : StackAt (decodeHead d) o A) (get : (decodeHead d).colAt o = some b)
    (row : Phys.body (decodeHead d) o = PhysBT.body A.length R) (flag : Flag A b force)
    (legal : Legal (A.length+1) (forest R)) :
    ∃! T, Wrap A.length b force R T ∧ ∀ U, Unwrap A.length b force T U ↔ U = R := by
  have cap := native_low (decode_std u h f) st get flag
  rw [row] at cap
  obtain ⟨T,w,j⟩ := wrap_total legal.1 legal.2.1.borders b force
  have inv := wrap_back legal.1 (extend_low cap) w
  exact ⟨T,⟨w,fun _ => ⟨fun k => unwrap_unique k inv,by rintro rfl;exact inv⟩⟩,fun _ v => j _ v.1⟩
end R5ZStableProtectBT
