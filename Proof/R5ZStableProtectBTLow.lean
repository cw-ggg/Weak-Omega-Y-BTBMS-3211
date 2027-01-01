import R5ZStableManyBT
import R5ZBTSelect
import R5ZStableCrownBTNative
set_option maxHeartbeats 1800000
namespace R5ZStableProtectBT
open R5Z BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History R5Z.HistRun
open R5Z.HistLocal R5Z.HistStart R5Z.HistPrefix R5Z.HistEntry R5ZStableCrownBT R5ZStableManyBT
open R5ZStableBT (decodeHead encodeHead stable decode_std)
open R5ZZoneBTRun (RealHead)
open R5ZRenameBT (FiniteLeaves)
variable {x z i p : ℕ} {A B P R T U S X Y : Stack} {a b c : Column} {d D E F G H J K V W : Forest}
  {s Q : List Key} {t : Patch} {M : Menu} {L : List Patch} {o : ColAddr} {force : Bool}

/-- 低接只读入场父列。门开但非强制也保留为 `some false`。 -/
def Flag (A : Stack) (b : Column) (v : Bool) : Prop :=
  Public (A ++ [b]) A.length ∧
  let p := (b.head?.map Prod.fst).getD 0
  lowGate (priceRow A.length b) (priceRow p (if p = 0 then [] else A[p]?.getD [])) = some v

theorem Flag.same {v : Bool} (a : Flag A b v) (h : Flag A b force) : v = force :=
  Option.some.inj (a.2.symm.trans h.2)

theorem Flag.pos (a : Flag A b force) : [Tree.empty] < cutQuery (keys (priceRow A.length b)) 1 := by
  obtain ⟨_,e⟩ := a
  cases h : priceRow A.length b with
  | nil => rw [h] at e;contradiction
  | cons r L =>
    obtain ⟨q,g⟩ := r
    dsimp only at e
    rw [h,lowGate] at e
    split at e
    · contradiction
    rename_i ne
    have u := earlyKeys A.length b
    rw [h] at u
    obtain ⟨H,rfl⟩ := u g List.mem_cons_self
    exact List.cons_lt_cons_iff.mpr (.inl (relKey_empty_lt (a:=A.length) (Forest.empty_lt (fun y => ne (by rw [y];rfl)))))

abbrev one : List Key := [Tree.empty]

theorem earlyOne (x : ℕ) : Early x one := by
  intro k m;exact ⟨Tree.empty,List.mem_singleton.mp m⟩

/-- 在相邻坐标比较首棵，包括其全部低后体。 -/
def Blocked (x : ℕ) (b : Column) (P : Stack) (W : Forest) : Prop :=
  ∃ c T, W.cols = c::T ∧ paysFirst c x ∧
    forest (lowColumn x b :: (shift x 1 (forest P)).cols) < forest (c::(PhysBT.body (x+1) T).cols)

open Classical in
def Wrap (x : ℕ) (b : Column) (force : Bool) (R T : Stack) : Prop :=
  let P := top x one R
  if force = false ∧ P = [] then T = R else ∃ W,
    R = P ++ (shift (x+1) P.length W).cols ∧
    if Blocked x b P W then T = W.cols else
      T = lowColumn x b :: ((shift x 1 (forest P)).cols ++ (shift (x+1) (P.length+1) W).cols)

/-- 缩号时要求实际高段恰为插号像。原冠尚有低孩子时整棵仍留在原位。 -/
def Unwrap (x : ℕ) (b : Column) (force : Bool) (T R : Stack) : Prop :=
  if T.head? = some (lowColumn x b) then
    let V := top (x+1) one T.tail
    if force = false ∧ V = [] then R = T else ∃ P W,
      (shift x 1 (forest P)).cols = V ∧
      (if V = (PhysBT.body (x+1) T.tail).cols then
         T.tail = V ++ (shift (x+1) (V.length+1) W).cols else W = forest T) ∧
      R = P ++ (shift (x+1) P.length W).cols
  else force = false ∧ R = T

theorem wrap_unique (h : Wrap x b force R T) (k : Wrap x b force R U) : T = U := by
  unfold Wrap at h k;dsimp only at h k
  split at h <;> rename_i e <;> simp only [e,↓reduceIte] at k
  · exact h.trans k.symm
  obtain ⟨W,l,r⟩ := h
  obtain ⟨F,j,v⟩ := k
  obtain rfl := shift_inj _ _ (cols_inj (List.append_cancel_left (l.symm.trans j)))
  split at r <;> rename_i d <;> simp only [d,↓reduceIte] at v <;> exact r.trans v.symm

theorem unwrap_unique (h : Unwrap x b force T R) (k : Unwrap x b force T U) : R = U := by
  unfold Unwrap at h k
  by_cases hit : T.head? = some (lowColumn x b) <;> simp only [hit,↓reduceIte] at h k
  · by_cases off : force = false ∧ top (x+1) one T.tail = [] <;> simp only [off,↓reduceIte] at h k
    · exact h.trans k.symm
    obtain ⟨P,W,l,r,rfl⟩ := h
    obtain ⟨B,F,j,v,rfl⟩ := k
    obtain rfl := Tree.node.inj (shift_inj _ _ (cols_inj (l.trans j.symm)))
    split at r <;> rename_i d <;> first | rw [if_pos d] at v | rw [if_neg d] at v
    · rw [shift_inj _ _ (cols_inj (List.append_cancel_left (r.symm.trans v)))]
    rw [r,v]
  exact h.2.trans k.2.symm

theorem splitLow (fit : Fit (x+1) (forest R)) (borders : Borders x (forest R)) :
    ∃! W, R = top x one R ++ (shift (x+1) (top x one R).length W).cols := by
  obtain ⟨W,e⟩ := borders.replace fit.1 (divide x one R).symm (by
    intro c T a p pay
    have l := (read_high x (x+1) one R).2.2 c T (by rw [← a];exact (divide _ _ _).symm)
    exact le_of_not_gt fun gt => l (.inl ⟨_,(first_parent _).mpr pay,gt⟩))
  exact ⟨W,e,fun _ v => shift_inj _ _ (cols_inj (List.append_cancel_left (v.symm.trans e)))⟩

theorem wrap_total (fit : Fit (x+1) (forest R)) (borders : Borders x (forest R)) (b : Column) (v : Bool) :
    ∃! T, Wrap x b v R T := by
  obtain ⟨W,e,_⟩ := splitLow fit borders
  suffices ∃ T, Wrap x b v R T by
    obtain ⟨T,t⟩ := this;exact ⟨T,t,fun _ u => wrap_unique u t⟩
  unfold Wrap;dsimp only
  by_cases skip : v = false ∧ top x one R = []
  · exact ⟨R,by rw [if_pos skip]⟩
  simp only [if_neg skip]
  by_cases stop : Blocked x b (top x one R) W
  · exact ⟨W.cols,W,e,by rw [if_pos stop]⟩
  exact ⟨_,W,e,by rw [if_neg stop]⟩
end R5ZStableProtectBT
