import R5WMixedForms

/-! Standard interpretation of complete mixed children, across origins. -/
set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace R5WMixed
open R5WCode R5WInternal R5WPool R5WBranches R5WHistory
open BTBMS BTBMS.Scan BTBMS.Closure R4Validity R5KRank R5WBodies
open R5WSiblings (pad pad_lt_iff)
open scoped R5WCode R5WBlocks.Standard
noncomputable section
variable {m : Nat} (D : Decoder m)

theorem of_form {x y : Nat} {A B : Forest} {u v : Key}
    (a : Form x A u) (b : Form y B v)
    (clean : Shut StdM x → Shut StdM y → (CleanLT StdM D x y ↔ u < v))
    (before : Before StdM D x y ↔ text x < text y) :
    Mixed StdM D x y ↔ A < B := by
  cases a with
  | closed r hx f g =>
    cases b with
    | closed s hy j k =>
      simp only [Mixed,hx,hy,not_true,false_or,false_and,true_and,or_false,clean hx hy,g,k,
        relKey_lt_iff,f,j]
      rfl
    | next _ _ _ _ hy _ j _ | high _ _ _ _ hy _ j _ =>
      simp only [Mixed,hx,hy,not_false_eq_true,true_or,and_self,true_or,not_true,false_and,or_false,true_iff,f,j]
      rfl
  | next _ _ _ _ hx bx f g | high _ _ _ _ hx bx f g =>
    cases b with
    | closed s hy j _ =>
      simp only [Mixed,hx,hy,not_true,false_and,or_self,and_false,false_iff,f,j]
      exact fun e => e.not_ge (le_of_lt (by rfl))
    | next _ _ _ _ hy by' j k | high _ _ _ _ hy by' j k =>
      simp [Mixed,hx,hy,bx,by',before,g,k,pad_lt_iff,f,j]
      all_goals first | rfl | exact fun e => Ordering.noConfusion e

theorem lt_std {E F E' F' : Forest} {π ρ : Route} {p q : Line} {i j : Nat}
    (src : InL E) (v : Context E π p F) (hi : i < F.cols.length) (ci : F.cols[i] ≠ [])
    (src' : InL E') (w : Context E' ρ q F') (hj : j < F'.cols.length) (cj : F'.cols[j] ≠ []) :
    lt D StdM (StdM.pair (site StdM (code F) p.length i) (site StdM (code F') q.length j)) ↔
      full E ⟨π,i⟩ < full E' ⟨ρ,j⟩ := by
  rw [lt_pair]
  refine of_form D (form src v hi ci) (form src' w hj cj) ?_
    (before_std D _ _ _ _ _ _ (by rw [length];exact hj))
  exact fun a b => clean_paid D src v ((shut_iff p hi).mp a) src' w ((shut_iff q hj).mp b)
end
end R5WMixed
