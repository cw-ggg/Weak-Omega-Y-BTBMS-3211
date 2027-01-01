import R5ZHistLocalGap
/-! 若使用退路 Q 严格早于首欠，则最低末路的比较不需另证 Needed。 -/
set_option autoImplicit false
namespace R5Z.HistLocal
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History R5Z.HistRun
variable {w d x y z i j p q : ℕ} {A B P R T U X Y : Stack} {a b c l r : Column}
  {D E F G H J K V : Forest} {s Q : List Key} {t u : Patch} {L : List Patch} {o : ColAddr}

theorem walk_limit (u : Limit A.length (A ++ [a]).length F Q) (v : Place (A ++ [a]).length F B c H)
    (l : p < (A ++ [a] ++ B).length) (n : Noninc s) (e : Walk (A ++ [a] ++ B) s A.length p) :
    p = A.length ∨ s ≤ Q := by
  induction e with
  | stop => exact .inl rfl
  | @next p q z y _ ih =>
    rcases ih (z.trans l) with rfl|t
    · obtain ⟨j,k,m⟩ := send_witness n y
      obtain ⟨P,b,G,w,f,g⟩ := slot_place v (by simp;omega : (A ++ [a]).length ≤ p) l.le
      rw [List.getElem?_append_left l] at g
      rw [PhysBT.read,g,Option.getD_some,f] at k m
      exact .inr (m.trans (u _ _ _ w _ k))
    exact .inr t

theorem exit_limit (u : Limit A.length (A ++ [a]).length F Q) (v : Place (A ++ [a]).length F B c H)
    (e : Exit (A ++ [a] ++ B) c i A.length) : due (priceRow (A ++ [a] ++ B).length c) i ≤ Q := by
  obtain ⟨p,f,l,y,_⟩ := e
  rcases walk_limit u v l (cutQuery_noninc _ _) y with rfl|t
  · rw [List.length_append] at f ⊢;exact u _ _ _ v _ f
  exact t

theorem front_pay (u : Front A.length F) (v : Place (A ++ [a]).length F B c H)
    (e : Exit (A ++ [a] ++ B) c i A.length) (hi : two < due (priceRow (A ++ [a] ++ B).length c) i) :
    FirstPay A.length F (due (priceRow (A ++ [a] ++ B).length c) i) := by
  have ne : F.cols ≠ [] := fun g => place_present v (cols_inj g)
  have hd := List.head?_eq_some_head ne
  have l := u _ hd
  rw [← show (A ++ [a]).length=A.length+1 by simp] at l
  exact first_actual hd ((le_max_iff.mp (exit_limit l v e)).resolve_left hi.not_ge)

theorem clear_terminal (base : Earlier A.length a) (lo : forest (closeLevel A.length a) ≤ F)
    (u : Front A.length F) (n : Rows (A ++ [a]).length F) (v : Place (A ++ [a]).length F B c H)
    (e : ReturnAt A.length a (A ++ [a] ++ B) c i) (small : H ≤ forest (closeLevel (A ++ [a] ++ B).length c)) :
    H ≤ shift A.length ((A ++ [a] ++ B).length-A.length) F := by
  obtain ⟨r,h,k⟩ := e
  have len : A.length < (A ++ [a] ++ B).length := by simp
  apply small.trans
  by_cases u0 : Cleared (priceRow (A ++ [a] ++ B).length c) (due (priceRow (A ++ [a] ++ B).length c) i)
  · have eq := exit_rest r
    rw [PhysBT.read,read_prefix (List.prefix_append _ B)] at eq
    exact same_minimum_le len.le base (cutQuery_noninc _ _) eq.symm k u0 lo
  obtain ⟨b,U,l,pay⟩ := front_pay u v r h
  have well : Earlier (A ++ [a] ++ B).length c := by rw [List.length_append];exact (n _ _ _ v).1
  obtain ⟨p,f,_,w,_⟩ := r
  rw [l];exact min_at len well pay f (walk_le w) u0 U

theorem return_copy {S T : Stack} (u : Copies w d S T) (l : x ≤ w)
    (e : ReturnAt x a T (move w d c) i) : ReturnAt x a S c i := by
  obtain ⟨f,h,r⟩ := e
  have m := moved_inner d u.size.le c
  unfold PhysBT.row at m
  rw [u.len,m,moved_due] at h r
  refine ⟨u.exit l f,?_,?_⟩
  · rw [← fees_two w d,fees_lt] at h;exact h
  intro j k
  apply (fees_lt w d _ _).mp
  rw [show fees w d (due (priceRow x a) j) = due (priceRow x a) j from early_fixed _ l (due_early _)]
  exact r _ k

end R5Z.HistLocal
