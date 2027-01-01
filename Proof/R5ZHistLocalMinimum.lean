import R5ZHistLocalBack
/-! 在最低补链内，横列只带最低后体。若目标在抄入价内，退回供应件后宿主两裸限额排除高额命中。 -/
set_option autoImplicit false
namespace R5Z.HistLocal
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History R5Z.HistRun
variable {w d x y z i j p q : ℕ} {A B P R T U X Y : Stack} {a b c l r : Column}
  {D E F G H J K V : Forest} {s Q : List Key} {t u : Patch} {L : List Patch} {o : ColAddr}

theorem sound_head (base : Sound A) (n : Fit A.length (forest (a::T))) : Sound (A ++ [a]) := by
  have h := column_sound base n.2 (here _ [] _ _)
  simpa using h

theorem minimum_margin (base : Sound A) (n : Fit A.length (forest (a::closeLevel A.length a)))
    (paid : Paid [] A.length (forest (a::closeLevel A.length a))) : Margin A a (forest (closeLevel A.length a)) := by
  intro B c H i v t
  have rows := (fit_cons.mp n).2.2
  rw [← show (A ++ [a]).length=A.length+1 by simp] at rows
  rcases v.cases' with ⟨T,h,rfl⟩|⟨P,d,T,p,F,U,f,k,u,rfl⟩
  · apply clear_terminal (fit_cons.mp n).1.ear le_rfl (min_front (fit_cons.mp n).1) rows v t
    simp only [List.length_append,List.length_singleton,show A.length+1+B.length=A.length+B.length+1 by omega]
    rw [← chain_tail h]
    exact body_le_all _ _
  have made : (closeLevel A.length a)[P.length]? = some d := by
    rw [f,List.getElem?_append_right le_rfl,Nat.sub_self];rfl
  rw [show (A ++ [a]).length+P.length+1=A.length+(P.length+1)+1 by simp;omega] at u
  obtain ⟨tr,j,y⟩ := u
  rcases supply made k y with rfl|⟨l,q,V,W,b,J,m,g,rfl,rfl,rfl⟩
  · exact empty_le_D3 _
  have cp := filled_copies W (sound_head base n) (List.getElem?_eq_some_iff.mp made).1
  have eq : added A a (P.length+1) = P ++ [d] := by rw [added,List.take_add_one,made,f,List.take_left];rfl
  rw [← eq,← List.append_assoc (A ++ [a])] at t
  have e := return_copy cp le_rfl t
  have r := paid_limits paid _ _ _ (here _ [] _ _) q V (List.mem_of_getElem? m)
  have pos : Place (A ++ [a]).length V W b J := by simpa using (show Place (A.length+1) V W b J from ⟨_,_,g⟩)
  exact (e.2.1.not_ge (exit_limit (by simpa using r) pos e.1)).elim

theorem minimum_margins (base : Sound A) (n : Fit A.length (forest (a::closeLevel A.length a)))
    (paid : Paid [] A.length (forest (a::closeLevel A.length a))) : Margins A (a::closeLevel A.length a) := by
  induction m : debt (priceRow A.length a) using Nat.strongRecOn generalizing A a with
  | ind i ih =>
    rw [margins_cons]
    refine ⟨fun _ => minimum_margin base n paid,?_⟩
    have u := (fit_cons.mp n).2
    have r := (paid_cons.mp paid).2
    rw [close_eq] at u r ⊢
    cases e : nextMin A.length a with
    | none => simp [Margins]
    | some b =>
      rw [e] at u r
      have k : debt (priceRow (A ++ [a]).length b) < i := by simpa using (debt_min e).trans_eq m
      have y := ih _ k (sound_head base n) (by simpa using u) (by simpa using r) rfl
      simpa using y

end R5Z.HistLocal
