import R5ZFrontPrepareVisits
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

/-- 收到的低冠所含的高段。没有同首列时为空。 -/
def raised (x : ℕ) (b : Column) (U : Stack) :=
  if U.head? = some (lowColumn x b) then top (x+1) one U.tail else []

def HeadBound (x : ℕ) (b : Column) (U : Stack) :=
  ∀ c R, U = c::R → paysFirst c x → PhysBT.single c ≤ PhysBT.single (lowColumn x b)

/-- 只保留局部列序、父号及两笔字典序比较。 -/
structure OrderTest (x : ℕ) (b : Column) (U T : Stack) : Prop where
  fit : Fit (x+1) (forest T)
  order : Orderly (x+1) (forest T)
  first : HeadBound x b U
  later : ∀ (V : Stack) (W : Forest), U = lowColumn x b :: (V ++ (shift (x+1) (V.length+1) W).cols) →
    V = (PhysBT.body (x+1) U.tail).cols → ∀ c R, W.cols = c::R → paysFirst c x →
    forest (c::(PhysBT.body (x+1) R).cols) ≤ forest (lowColumn x b::V)

structure Gate (x : ℕ) (b : Column) (U T : Stack) : Prop extends OrderTest x b U T where
  high : (shift x 1 (forest (top x one T))).cols = raised x b U

theorem nil_of_shift (h : (shift x 1 (forest P)).cols = []) : P = [] := by
  have l := shift_len x P
  rw [h,List.length_nil] at l
  exact List.length_eq_zero_iff.mp l.symm

theorem idle_bound (g : Gate x b U U) (e : top x one U = []) : LowBound x b U := by
  intro W f c R a m
  rw [e,List.length_nil,shift_zero,List.nil_append] at f
  have u := f.trans a
  refine ⟨g.first c R u m,?_⟩
  intro eq
  subst c
  have h := g.high
  rw [raised,u,List.head?_cons,if_pos rfl,List.tail_cons] at h
  rw [u,← h,unpack]

theorem next_bound (lay : T = top x one T ++ (shift (x+1) (top x one T).length W).cols)
    (ok : ¬ Blocked x b (top x one T) W) : LowBound x b T := by
  intro F f c R a m
  obtain rfl := shift_inj _ _ (cols_inj (List.append_cancel_left (f.symm.trans lay)))
  have le : forest (c::(PhysBT.body (x+1) R).cols) ≤
      forest (lowColumn x b::(shift x 1 (forest (top x one T))).cols) :=
    le_of_not_gt (fun g => ok ⟨_,_,a,m,g⟩)
  rcases R5ZFrontFresh.lead.mp le with lt|⟨rfl,k⟩
  · exact ⟨(board_lt [c] [lowColumn x b]).mpr (List.Lex.rel lt) |>.le,
      fun e => (lt.ne (congrArg tokens e)).elim⟩
  refine ⟨le_rfl,fun _ => ?_⟩
  rw [unpack,unpack] at k
  exact (forest_prefix (D:=forest (top (x+1) one R)) (H:=PhysBT.body (x+1) R) (high_prefix _ _ _)).trans k

theorem kept_bound (lay : T = top x one T ++ (shift (x+1) (top x one T).length W).cols)
    (a : W.cols = lowColumn x b::R)
    (k : (shift x 1 (forest (top x one T))).cols = top (x+1) one R) : LowBound x b T := by
  intro F f c S eq _
  obtain rfl := shift_inj _ _ (cols_inj (List.append_cancel_left (f.symm.trans lay)))
  obtain ⟨rfl,rfl⟩ := List.cons.inj (eq.symm.trans a)
  refine ⟨le_rfl,fun _ => ?_⟩
  rw [←k,unpack]

theorem kept_gt (k : (shift x 1 (forest P)).cols = top (x+1) one R)
    (ne : top (x+1) one R ≠ (PhysBT.body (x+1) R).cols) :
    Blocked x b P (forest (lowColumn x b::R)) := by
  refine ⟨_,_,rfl,rfl,?_⟩
  rw [k,board_lt]
  apply List.Lex.cons
  exact (board_lt (top (x+1) one R) (PhysBT.body (x+1) R).cols).mp
    (lt_of_le_of_ne (forest_prefix (D:=forest (top (x+1) one R)) (H:=forest (PhysBT.body (x+1) R).cols)
      (high_prefix _ _ _)) (fun h => ne (Tree.node.inj h)))

theorem restore (u : Unwrap x b v U T) (g : Gate x b U T) :
    Wrap x b v T U ∧ LowBound x b T := by
  have h := g.high
  unfold Unwrap at u
  unfold raised at h
  unfold Wrap
  dsimp only
  split at u
  · rename_i hit
    rw [if_pos hit] at h
    dsimp only at u
    split at u
    · rename_i wait0
      subst T
      have z := nil_of_shift (h.trans wait0.2)
      rw [if_pos (And.intro wait0.1 z)]
      exact ⟨rfl,idle_bound g z⟩
    rename_i active
    obtain ⟨P,W,j,y,eq⟩ := u
    obtain rfl := Tree.node.inj (shift_inj _ _ (cols_inj (j.trans h.symm)))
    have act : ¬ (v = false ∧ top x one T = []) := by
      rintro ⟨rfl,r⟩
      exact active ⟨rfl,by rw [←h,r];rfl⟩
    rw [if_neg act]
    obtain ⟨R,rfl⟩ := List.head?_eq_some_iff.mp hit
    rw [List.tail_cons] at h y
    split at y
    · rename_i gone
      have nb : ¬ Blocked x b (top x one T) W := by
        rintro ⟨c,S,a,m,k⟩
        rw [h] at k
        exact k.not_ge (g.later _ W (congrArg (List.cons _) y) gone c S a m)
      refine ⟨⟨W,eq,?_⟩,next_bound eq nb⟩
      rw [if_neg nb,← shift_len x (top x one T),h]
      exact congrArg (List.cons _) y
    rename_i kept
    subst W
    exact ⟨⟨_,eq,by rw [if_pos (kept_gt h kept)];rfl⟩,kept_bound eq rfl h⟩
  rename_i miss
  rw [if_neg miss] at h
  obtain ⟨rfl,rfl⟩ := u
  have z := nil_of_shift h
  rw [if_pos (And.intro rfl z)]
  exact ⟨rfl,idle_bound g z⟩
end R5ZFrontPrepare
