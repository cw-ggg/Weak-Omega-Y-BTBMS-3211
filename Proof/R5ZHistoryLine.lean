import R5ZHistoryReal
/-! 实际中间件的逐列核验。所需上限只比第一实付串，条目为真实位置而非来源证明。 -/
set_option autoImplicit false
namespace R5Z.History
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT
variable {x w p z i : ℕ} {A B P R T U : Stack} {a b c : Column} {s Q : List Key}
    {D H F V E G J : Forest} {o y r : ColAddr}

def Rows (z : ℕ) (G : Forest) := ∀ B c F, Place z G B c F →
    Earlier (z+B.length) c ∧ Noninc (tokens (priceRow (z+B.length) c))

def Costs (x : ℕ) (G H : Forest) := ∀ B c F, Place (x+1) G B c F →
  ∀ i, PhysBT.parent (priceRow (x+1+B.length) c) i = some x →
    ∃ a, H.cols.head? = some a ∧ due (priceRow (x+1+B.length) c) i ≤ firstBill x a

theorem full_bill (R : Row Key) (x : ℕ) :
    bill x (keys (R.takeWhile (fun y => y.1 == x))) <+: R := by
  let Y := R.takeWhile (fun y => y.1 == x)
  have eq : bill x (keys Y) = Y := by
    rw [keys,bill,List.map_map]
    refine (List.map_congr_left (g := id) ?_).trans (List.map_id _)
    intro u m
    have z : u.1 = x := beq_iff_eq.mp (List.all_eq_true.mp
      (show Y.all (fun y => y.1 == x) = true from List.all_takeWhile) u m)
    exact Prod.ext z.symm rfl
  rw [eq];exact List.takeWhile_prefix _

theorem first_actual {v : Column} (f : H.cols.head? = some v) (l : Q ≤ firstBill x v) : FirstPay x H Q := by
  cases H with
  | node U =>
    cases U with
    | nil => contradiction
    | cons a B =>
      obtain rfl := Option.some.inj f
      exact ⟨_,_,rfl,_,full_bill _ _,l⟩

/-- 每个在当前实栈上的较晚位置确有对应的 `Place`。 -/
theorem slot_place (v : Place A.length G B c F) (lo : A.length ≤ p) (hi : p ≤ (A ++ B).length) :
    ∃ P a K, Place A.length G P a K ∧ p = A.length+P.length ∧ (A ++ B ++ [c])[p]? = some a := by
  rcases hi.eq_or_lt with h|h
  · subst p
    exact ⟨_,_,_,v,List.length_append,by rw [List.getElem?_append_right le_rfl,Nat.sub_self];rfl⟩
  have k : p-A.length < B.length := by rw [List.length_append] at h;omega
  have t := List.getElem?_eq_getElem k
  obtain ⟨K,q⟩ := before_place ((split_get t) ▸ v : Place _ _ (B.take (p-A.length) ++ B[p-A.length]::B.drop (p-A.length+1)) c F)
  exact ⟨_,_,_,q,by rw [List.length_take,min_eq_left k.le];omega,
    by rw [List.getElem?_append_left h,List.getElem?_append_right lo,t]⟩

theorem row_checks (base : Sound (A ++ [b])) (n : Rows (A.length+1) G)
    (cap : Costs A.length G H) : Checks A.length H (A ++ [b]) G := by
  rw [show A.length+1 = (A ++ [b]).length by simp] at n
  constructor
  · intro B c F v p l
    rw [List.length_append,List.length_singleton] at l
    rcases lt_or_ge p (A ++ [b]).length with k|k
    · rw [List.getElem?_append_left (by rw [List.length_append];omega : p < (A ++ [b] ++ B).length),List.getElem?_append_left k]
      exact base _ k
    obtain ⟨P,a,K,q,r,t⟩ := slot_place v k (Nat.le_of_lt_succ l)
    rw [t,Option.getD_some,r];exact (n _ _ _ q).1
  intro B c F i v _ _ _ _
  rw [List.length_append]
  refine ⟨(n _ _ _ v).2,?_⟩
  intro p lo hi j h
  obtain ⟨P,a,K,q,r,t⟩ := slot_place v (by simp;omega) hi
  rw [PhysBT.read,t,Option.getD_some,r,List.length_append,List.length_singleton] at h ⊢
  rw [List.length_append,List.length_singleton] at q
  obtain ⟨_,f,l⟩ := cap _ _ _ q _ h
  exact first_actual f l

theorem rows_band (n : Rows (x+1) G) (f : Scanned x s G.cols) : Band x s G.cols := by
  intro P c T k
  have v : Place (x+1) G P c (PhysBT.body (x+1+P.length) T) := by
    cases G with
    | node R => change R = _ at k;rw [k];exact here _ _ _ _
  exact high_iff.mpr ⟨(n _ _ _ v).2,f P c T k⟩

end R5Z.History
