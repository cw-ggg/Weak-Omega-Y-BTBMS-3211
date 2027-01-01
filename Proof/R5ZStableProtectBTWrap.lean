import R5ZStableProtectBTLow
set_option maxHeartbeats 1800000
namespace R5ZStableProtectBT
open R5Z BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History R5Z.HistRun
open R5Z.HistLocal R5Z.HistStart R5Z.HistPrefix R5Z.HistEntry R5ZStableCrownBT R5ZStableManyBT
open R5ZStableBT (decodeHead encodeHead stable decode_std)
open R5ZZoneBTRun (RealHead)
open R5ZRenameBT (FiniteLeaves)
variable {x z i p : ℕ} {A B P R T U S X Y : Stack} {a b c : Column} {d D E F G H J K V W : Forest}
  {s Q : List Key} {t : Patch} {M : Menu} {L : List Patch} {o : ColAddr} {force : Bool}

/-- 退号低段首棵的首列界与同头高段界。不要求低后体为空。 -/
def LowBound (x : ℕ) (b : Column) (R : Stack) : Prop :=
  let P := top x one R
  ∀ W, R = P ++ (shift (x+1) P.length W).cols → ∀ c T, W.cols = c::T → paysFirst c x →
    PhysBT.single c ≤ PhysBT.single (lowColumn x b) ∧
    (c = lowColumn x b → forest (top (x+1) one T) ≤ shift x 1 (forest P))

theorem split_fit (fit : Fit (x+1) (forest R)) (e : R = P ++ (shift (x+1) P.length W).cols) :
    Fit (x+1) (forest P) ∧ Fit (x+1) W := by
  rw [e,fit_append,unpack,fit_shift le_rfl] at fit;exact fit

theorem inserted (x : ℕ) (sc : Scanned x one P) (fit : Fit (x+1) W) :
    let V := (shift x 1 (forest P)).cols
    let T := V ++ (shift (x+1) (P.length+1) W).cols
    (PhysBT.body (x+1) T).cols = V ∧ top (x+1) one T = V := by
  let V := (shift x 1 (forest P)).cols
  let T := V ++ (shift (x+1) (P.length+1) W).cols
  have v : Scanned (x+1) one V := by rw [show V = _ from PhysBT.shift_cols x 1 (forest P)];exact scanShift (earlyOne _) le_rfl sc 1
  have g : (PhysBT.body (x+1) T).cols = V := by
    rw [PhysBT.body,Tree.cols,show T = V ++ (shift (x+1) (P.length+1) W).cols from rfl,List.takeWhile_append_of_pos (high_below v),PhysBT.shift_cols]
    cases W with
    | node R =>
      cases R with
      | nil => simp [Tree.cols]
      | cons a R =>
        have y := (fit_cons.mp fit).1
        obtain ⟨u,l,rfl⟩ := List.exists_cons_of_ne_nil y.live
        have e : ¬ x+1 ≤ u.1 := (y.ear _ List.mem_cons_self).not_ge
        simp [Tree.cols,move,mapCol_eq_map,PhysBT.below,shiftVal,show ¬x < u.1 by omega]
  have y := high_prefix (x+1) one T
  rw [g] at y
  exact ⟨g,(List.prefix_iff_eq_take.mp y).trans
    (List.take_of_length_le (high_part v (List.prefix_append _ _)).length_le)⟩

theorem blocked_read (fit : Fit (x+1) (forest R)) (cap : LowBound x b R)
    (eq : P = top x one R) (e : R = P ++ (shift (x+1) P.length W).cols)
    (h : Blocked x b P W) :
    ∃ T, W.cols = lowColumn x b::T ∧ (shift x 1 (forest P)).cols = top (x+1) one T ∧
      shift x 1 (forest P) < PhysBT.body (x+1) T := by
  subst P
  obtain ⟨c,T,u,p,k⟩ := h
  obtain ⟨a,l⟩ := cap _ e _ _ u p
  obtain ⟨v,j⟩ := ((compare_rows 0 _ _ _ _).mp k).resolve_left ((price_le 0 _ _).mp a).not_gt
  obtain rfl := (price_eq _ _ _).mp v
  change forest (shift _ _ _).cols < forest _ at j
  rw [unpack,unpack] at j
  obtain ⟨g,t⟩ := split_fit fit e
  rw [← unpack W,u] at t
  have f := (fit_shift (show x ≤ x+1 by omega) (d:=1)).mpr g
  have sc := scanShift (earlyOne x) le_rfl (scanned x one R) 1
  have sc2 : Scanned (x+1) one (shift x 1 (forest (top x one R))).cols := by rw [PhysBT.shift_cols];exact sc
  have y := trim_trial (fit_cons.mp t).2 (rows_band f.2 sc2) j.le
  exact ⟨_,u,congrArg Tree.cols (le_antisymm y (l rfl)),j⟩

theorem shift_len (x : ℕ) (P : Stack) : (shift x 1 (forest P)).cols.length = P.length := by
  rw [PhysBT.shift_cols,List.length_map];rfl

theorem idle_read (cap : LowBound x b R) (e : top x one R = []) : Unwrap x b false R R := by
  unfold Unwrap;split
  · rename_i hit
    obtain ⟨T,h⟩ := List.head?_eq_some_iff.mp hit
    have l := (cap (forest R) (by rw [e,List.length_nil,shift_zero];rfl) _ _ h rfl).2 rfl
    rw [e] at l
    have q : top (x+1) one T = [] := Tree.node.inj (le_antisymm l (empty_le_D3 _))
    simp only [h,List.tail_cons,q,↓reduceIte,and_self]
  exact ⟨rfl,rfl⟩

theorem wrap_back (fit : Fit (x+1) (forest R)) (cap : LowBound x b R)
    (step : Wrap x b force R T) : Unwrap x b force T R := by
  unfold Wrap at step;dsimp only at step
  split at step
  · rename_i off
    obtain ⟨rfl,z⟩ := off
    subst T;exact idle_read cap z
  rename_i active
  obtain ⟨W,e,h⟩ := step
  let P := top x one R
  have live : ¬ (force = false ∧ (shift x 1 (forest P)).cols = []) := by
    rintro ⟨k,w⟩
    have l := shift_len x P
    rw [w,List.length_nil] at l
    exact active ⟨k,List.length_eq_zero_iff.mp l.symm⟩
  split at h
  · rename_i blocked
    obtain ⟨B,t,y,l⟩ := blocked_read fit cap rfl e blocked
    have ne : (shift x 1 (forest P)).cols ≠ (PhysBT.body (x+1) B).cols := fun a => l.ne (cols_inj a)
    unfold Unwrap;dsimp only
    rw [h,t,List.head?_cons,if_pos rfl,List.tail_cons,← y,if_neg live]
    exact ⟨_,W,rfl,by rw [if_neg ne,← t,unpack],e⟩
  obtain ⟨u,v⟩ := inserted x (scanned _ _ _) (split_fit fit e).2
  unfold Unwrap;dsimp only
  rw [h,List.head?_cons,if_pos rfl,List.tail_cons,v,if_neg live]
  exact ⟨_,W,rfl,by rw [if_pos u.symm,shift_len],e⟩
end R5ZStableProtectBT
