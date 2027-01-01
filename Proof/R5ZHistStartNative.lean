import R5ZHistStartNames
/-! 由原件先序区间保证所有实际读写口的深层退号。 -/
set_option autoImplicit false
namespace R5Z.HistStart
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History R5Z.HistRun R5Z.HistLocal
variable {x y z p i : ℕ} {A B P R T U : Stack} {a b c : Column} {D E F G H V : Forest}
  {s Q : List Key} {t : Patch} {L : List Patch} {o : ColAddr}

theorem native_clear (std : IsStd E) (st : StackAt E o A) (get : E.colAt o = some b)
    (eq : (Phys.body E o).cols = P ++ a::T) (first : paysFirst a p) (small : p ≤ x) :
    Clear x (A.length+1+P.length) (a::T) := by
  let S := A ++ [b] ++ P
  have sz : S.length = A.length+1+P.length := by simp [S];omega
  rw [← sz]
  intro B c H v q F m
  have sub : P ++ (forest (a::T)).cols <+: (Phys.body E o).cols := by rw [eq];exact List.prefix_refl _
  have v' := v
  rw [show S.length=(A ++ [b]).length+P.length from List.length_append] at v'
  obtain ⟨K,k,_⟩ := in_segment sub v'
  obtain ⟨y,u,g,_⟩ := actual_place st get (List.prefix_refl _) k
  rw [← List.append_assoc] at u
  obtain ⟨i,r⟩ := List.mem_iff_getElem?.mp m
  have paid : (parents E y)[i]? = some q := by
    rw [← parent_row,same_native g rfl,PhysBT.parent,priceRow,List.getElem?_map,r];rfl
  have hd : (B ++ [c]).head? = some a := by
    rcases v.cases' with ⟨R,f,_⟩|⟨R,d,U,z,G,W,f,_,_,rfl⟩
    · cases B <;> exact congrArg List.head? f.symm
    cases R <;> exact congrArg List.head? f.symm
  by_cases le : S.length ≤ q
  · exact .inr le
  left
  cases B with
  | nil =>
    obtain rfl := Option.some.inj hd
    have h : (parents E y)[0]? = some p := by rw [← parent_row,same_native g rfl];exact (first_parent _).mpr first
    exact (parent_order (std_inL std) h paid (Nat.zero_le _)).trans small
  | cons d B =>
    obtain rfl := Option.some.inj hd
    obtain ⟨w,res,t⟩ := u.slot S.length (by change S.length < (S ++ _).length;simp)
    change (S ++ _)[S.length]? = _ at t
    rw [List.getElem?_append_right le_rfl,Nat.sub_self] at t
    have z : cutStart E y (i+1) = q := by simp [cutStart,paid]
    obtain ⟨j,f,l⟩ := Phys.span (W := []) (std_inL std) (Nat.succ_pos i)
      (List.getElem?_eq_some_iff.mp paid).1 (by rw [z]) (lt_of_not_ge le) res
    rw [← parent_row,same_native t.symm rfl,first_parent] at f
    exact l.trans ((Option.some.inj (f.symm.trans first)).trans_le small)

theorem native_borders (std : IsStd E) (st : StackAt E o A) (get : E.colAt o = some b) :
    Borders A.length (Phys.body E o) := fun _ _ _ eq _ f l => native_clear std st get eq f l

end R5Z.HistStart
