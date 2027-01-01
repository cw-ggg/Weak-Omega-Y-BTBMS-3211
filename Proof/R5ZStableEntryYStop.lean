import R5ZStableEntryYMachine
set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace R5ZStableEntryY
open R5Z R5Z.OY R5Z.Fee R5Z.Failure R5Z.Outer R5Z.Fee.Pieces
open OmegaY.Normalization Scale Table
open OmegaY.Expansion Dynamics
open R5Series.Figure.Affine (num)
variable {s : Expr} {i j x d : ℕ} {g h : Addr}

def copyRow (x : ℕ) : Symbol := [Outer.entry x ground, Outer.entry 2 (level 1)]

def full (w : Letter.Word) (x : ℕ) :=
  decide (copyRow x < symbol w (x+1) ∨ symbol w (x+1) = copyRow x ∧
    ¬ symbol w (x+2) < [Outer.entry (x+1) ground,Outer.entry 2 ground])

def dual (w : Letter.Word) (x : ℕ) :=
  decide (symbol w (x+1) = copyRow x ∧ cell w (x+2) (x+1) = some ground ∧
    cell w (x+2) 2 = some secondRow ∧ ¬ (cell w (x+3) (x+1)).isSome)

def extra (w : Letter.Word) (x : ℕ) :=
  decide (symbol w (x+3) = copyRow x ∧ ¬ (cell w (x+4) (x+3)).isSome)

def biggest (w : Letter.Word) (x : ℕ) (g : Addr) :=
  (symbol w x).all fun t => decide ((ofLex t).2 ≤ g)

def large (w : Letter.Word) (x : ℕ) :=
  decide (cell w (x+1) x = some ground ∧ ¬ (cell w (x+2) (x+1)).isSome ∧
    ∃ g ∈ cell w (x+1) 2, g = level g.deg ∧ 1 < g.deg ∧ biggest w (x+1) g)

def outerStop (w : Letter.Word) (x : ℕ) :=
  if num w x = 8 then x+1 else
  if full w x then
    if dual w x then if extra w x then x+4 else x+3
    else if large w x then x+2 else x+1
  else (copies w (copyRow x) w.length (x+1)).2

def outerPlus (w : Letter.Word) (x : ℕ) :=
  num w x != 8 && full w x && !(dual w x && symbol w (x+3) != copyRow x)

theorem copy_eq (x d : ℕ) : copyRow x = mirror x 2 (level d) := rfl

theorem full_iff (s : Expr) (x d : ℕ) : full s.val x = true ↔ ¬ after (code s) x < Fee.limit x 2 (level d) := by
  rw [full,symbol_eq,symbol_eq,decide_eq_true_eq,after_limit];rfl

theorem dual_iff (s : Expr) (x d : ℕ) : dual s.val x = true ↔ EmptyDual (code s) x 2 (level d) := by
  rw [dual,symbol_eq,copy_eq x d,decide_eq_true_eq,cell_iff,cell_iff,touch_iff]
  exact ⟨fun ⟨a,b,c,e⟩ => ⟨a,b,c,c,e⟩,fun t => ⟨t.copy,t.body,t.old,t.exit⟩⟩

theorem extra_iff (s : Expr) (x d : ℕ) : extra s.val x = true ↔ extraLeaf (code s) x 2 (level d) := by
  rw [extra,symbol_eq,copy_eq x d,decide_eq_true_eq,touch_iff];rfl

theorem biggest_iff : biggest s.val x g = true ↔ ¬ Continued (code s) x g := by
  rw [biggest,symbol_eq,List.all_eq_true]
  constructor
  · rintro b ⟨i,h,t,r⟩
    obtain ⟨u,a,_,l⟩ := cell_above r
    exact t.not_ge (l.trans (of_decide_eq_true (b u a)))
  intro h t k;exact decide_eq_true (le_of_not_gt fun l => h ⟨_,_,l,((has _).mp k).bit⟩)

theorem large_iff (a : Anchors (code s)) (x d : ℕ) : large s.val x = true ↔
    largeLeaf (code s) x 2 (level d) := by
  rw [large,decide_eq_true_eq,cell_iff,touch_iff]
  constructor
  · rintro ⟨b,k,h,y,e,l,z⟩
    exact ⟨b,k,h,cell_iff.mp y,by rw [e];rfl,l,biggest_iff.mp z⟩
  rintro ⟨b,k,h,y,_,l,z⟩
  obtain ⟨j,rfl⟩ := at_level a (code_order _) y.bit (a.positive (code_order _) y.bit (by omega)).1
  exact ⟨b,k,_,cell_iff.mpr y,rfl,l,biggest_iff.mpr z⟩

theorem stop_eq (a : Letter.SupportY.Input s) (r : Direct (code s) 2 x) (p : (code s).Peak x (level d) 2) :
    outerStop s.val x = priceStop (code s) x := by
  have v := Fee.relative a.first
  rw [outerStop,level_digit a r p,priceStop,principal_eq r p]
  cases d with
  | zero => rfl
  | succ d =>
    rw [if_neg (by omega : d+1+8 ≠ 8),if_neg (Nat.succ_ne_zero d)]
    simp only [cutAt]
    by_cases h : after (code s) x < Fee.limit x 2 (level (d+1))
    · rw [if_neg (mt (full_iff s x (d+1)).mp (not_not.mpr h)),if_pos h,copy_eq x (d+1),
        copies_eq (raw_ranges (code_order _) h) (by unfold len;omega)]
    rw [if_pos ((full_iff s x (d+1)).mpr h),if_neg h]
    split
    next q =>
      rw [if_pos ((dual_iff s x (d+1)).mp q)]
      split
      next q => rw [if_pos ((extra_iff s x (d+1)).mp q)]
      next q => rw [if_neg (mt (extra_iff s x (d+1)).mpr q)]
    next q =>
      rw [if_neg (mt (dual_iff s x (d+1)).mpr q)]
      split
      next q => rw [if_pos ((large_iff v x (d+1)).mp q)]
      next q => rw [if_neg (mt (large_iff v x (d+1)).mpr q)]

theorem plus_iff (a : Letter.SupportY.Input s) (r : Direct (code s) 2 x) (p : (code s).Peak x (level d) 2) :
    outerPlus s.val x = true ↔ pricePlus (code s) x := by
  rw [outerPlus,level_digit a r p]
  cases d with
  | zero =>
    refine iff_of_false (by simp) ?_
    rintro ⟨m,h,k,_⟩
    have e := principal_iff.mpr k
    rw [principal_eq r p,if_pos rfl] at e;contradiction
  | succ d =>
    have t : Issuer (code s) x 2 (level (d+1)) := ⟨r,last_paid r p,Nat.succ_pos _⟩
    rw [price_plus t,isolated_iff]
    simp only [Bool.and_eq_true,bne_iff_ne,Bool.not_eq_true',Bool.eq_false_iff,ne_eq,
      and_iff_right (by omega : d+1+8 ≠ 8),full_iff s x (d+1),dual_iff s x (d+1),symbol_eq,copy_eq x (d+1)]

end R5ZStableEntryY
