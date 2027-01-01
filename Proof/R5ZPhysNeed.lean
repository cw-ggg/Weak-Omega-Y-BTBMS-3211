import R5ZPhysCeiling

/-! 对三类必查位置同样不用宿主形状。新增列在空累计下一律先回到前一号。 -/
set_option autoImplicit false
namespace R5Z.Phys
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.PhysBT
variable {A B S T : Stack} {w d x p i n : ℕ} {c : Column} {Q : List Key}

def Consecutive (w d : ℕ) (T : Stack) : Prop :=
  ∀ p, w < p → p ≤ w+d → PhysBT.parent (PhysBT.read T p) 0 = some (p-1)

theorem consecutive (B : Stack) (len : d ≤ (closeLevel A.length c).length) :
    Consecutive A.length d (filled A c d B) := by
  intro p gt le
  let i := p - A.length - 1
  have l : i+1 ≤ d := by unfold i;omega
  have eq : p = A.length+(i+1) := by unfold i;omega
  have get := List.getElem?_eq_getElem (i := i) (l.trans len)
  obtain ⟨b,step⟩ := chain_step get
  have e := next_low step (Q := []) (by simp [Noninc]) (nil_le_list _)
  rw [PhysBT.send,if_neg (List.not_lt_nil _),g,rest,List.head?_drop,pos,cursor_nil_right] at e
  rw [eq,PhysBT.read,filled_get _ _ _ l len,List.getElem?_cons_succ,get,← Nat.add_assoc,
    Nat.add_sub_cancel]; exact e

theorem outside (l : Copies w d S T) (hp : p < T.length) (notGap : ¬(w < p ∧ p ≤ w+d)) :
    PhysBT.read T p = moved w d (PhysBT.read S (retract w d p)) := by
  rcases le_or_gt p w with a|a
  · rw [retract,if_pos a,(l.base _ a).1,(l.base _ a).2]
  rw [l.len] at hp
  have y := l.read (retract w d p) (by unfold retract;split <;> omega) (by unfold retract;split <;> omega)
  rw [show shiftVal w d (retract w d p) = p by unfold retract shiftVal;split_ifs <;> omega] at y
  exact y

theorem Copies.through (l : Copies w d S T) (gap : Consecutive w d T) (hx : x < w)
    (hp : p < T.length) (h : Through T x (fees w d Q) p) : Through S x Q (retract w d p) := by
  induction h with
  | @first p v over =>
    by_cases k : w < p ∧ p ≤ w+d
    · obtain ⟨i,par,_⟩ := over
      have e := par 0 (Nat.zero_le _)
      rw [gap p k.1 k.2,Option.some.injEq] at e;omega
    rw [outside l hp k] at over
    exact .first (by unfold retract;split <;> omega) (over_back hx over)
  | @next p q lt e _ ih =>
    have tail := ih (lt.trans hp)
    by_cases k : w < p ∧ p ≤ w+d
    · rw [gap p k.1 k.2,Option.some.injEq] at e
      rw [show retract w d p = retract w d q by unfold retract;split_ifs <;> omega]
      exact tail
    rw [outside l hp k,moved_parent] at e
    obtain ⟨y,h,rfl⟩ := Option.map_eq_some_iff.mp e
    rw [retract_shift] at tail
    refine .next ?_ h tail
    unfold shiftVal at lt
    unfold retract
    split at lt <;> split <;> omega

theorem Copies.needed (l : Copies w d S T) (gap : Consecutive w d T) (hx : x < w)
    (a : Needed T (move w d c) i x) : Needed S c i x := by
  have size := l.size
  simp only [Needed,l.len,moved_inner d size.le,moved_due] at a
  rcases a with b|⟨y,h,k,v⟩|b
  · exact .inl (parent_back hx b)
  · rw [moved_parent] at h
    obtain ⟨p,u0,rfl⟩ := Option.map_eq_some_iff.mp h
    have u := l.through gap hx (by rw [l.len];exact k) v
    rw [retract_shift] at u
    exact .inr (.inl ⟨p,u0,by unfold shiftVal at k; split at k <;> omega,u⟩)
  refine .inr (.inr (fun e => b ?_))
  rw [fees,early_fixed d hx.le e];exact e

/-- 对任何已作处理的供应列，三类旧比较就足够压住整件新目标。
    供应端无需另查给宿主的形状。 -/
theorem copied_needed {a u : Column} {k : ℕ} {F H D : Forest} {t : Trail}
    {log : List (List Key × Forest)} (base : Sound (A ++ [c])) (hx : x < A.length)
    (early : ∀ e ∈ log, Early x e.1)
    (made : (closeLevel A.length c)[i]? = some a) (slot : (p,F) ∈ a)
    (v : View (A.length+(i+1)+1) F t k B u H)
    (old : ∀ (j q : ℕ) G U b V, c[j]? = some (q,G) → View (A.length+1) G t k U b V →
      Exit (A ++ [c] ++ U) b n x → Needed (A ++ [c] ++ U) b n x →
      PhysBT.Bound x D log (A ++ [c] ++ U) b n V)
    (e : Exit (atCopy A c (i+1) B) u n x) (need : Needed (atCopy A c (i+1) B) u n x) :
    PhysBT.Bound x D log (atCopy A c (i+1) B) u n H := by
  rcases supply made slot v with rfl | ⟨j,q,G,U,b,V,m,w,rfl,rfl,rfl⟩
  · exact empty_le_D3 _
  have len : i+1 ≤ (closeLevel A.length c).length := (List.getElem?_eq_some_iff.mp made).1
  have l := filled_copies U base len
  have h := old j q G U b V m w (l.exit hx.le e) (l.needed (consecutive _ len) hx need)
  change PhysBT.Bound _ _ _ (filled A c (i+1) U) _ _ _
  unfold PhysBT.Bound
  rw [l.len,moved_inner _ l.size.le,moved_due,fees,frozen _ hx.le _ _ early,← gap_comp (i+1) hx.le l.size.le]
  exact shift_le_shift_D3 _ _ h

end R5Z.Phys
