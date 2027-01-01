import R5ZHistLocalOrdered
/-! 只用原生向上比较在初表建立同胞序及逐根限额。 -/
set_option autoImplicit false
namespace R5Z.HistLocal
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History R5Z.HistRun
variable {w d x y z i j p q : ℕ} {A B P R T U X Y : Stack} {a b c l r : Column}
  {D E F G H J K V : Forest} {s Q : List Key} {t u : Patch} {L : List Patch} {o : ColAddr}

theorem native_visible (st : StackAt E o A) (e : A = B ++ a::R) :
    ∃ y, o.resolve 0 B.length = some y ∧ E.colAt y = some a ∧ y.num 0 = B.length := by
  obtain ⟨y,r,h⟩ := st.slot B.length (by simp [e])
  rw [e,List.getElem?_append_right le_rfl,Nat.sub_self] at h
  exact ⟨y,r,h.symm,ColAddr.resolve_num r⟩

theorem same_native (get : E.colAt o = some a) (len : o.num 0 = z) : Phys.row E o = priceRow z a := by
  simp [Phys.row,raw,get,len]

theorem native_ranked (std : IsStd E) (st : StackAt E o A) (get : E.colAt o = some b) :
    Ranked (A.length+1) (Phys.body E o).cols := by
  intro P a R e x m B c U u k
  let T := P ++ [a] ++ B
  have v : Place (A ++ [b]).length (Phys.body E o) T c (PhysBT.body ((A ++ [b]).length+T.length) U) := by
    rw [← unpack (Phys.body E o),e,u,show P ++ a::(B ++ c::U) = T ++ c::U by simp [T]]
    exact here _ _ _ _
  obtain ⟨y,f,g,_⟩ := actual_place st get (List.prefix_refl _) v
  obtain ⟨r,r0,r1,r2⟩ := native_visible (B := A ++ [b] ++ P) (a := a) (R := B) f (by simp [T])
  have l : y.num 0 = A.length+1+P.length+1+B.length := by rw [← f.len];simp [T];omega
  simp only [List.length_append,List.length_singleton] at r2
  have p := (first_parent (A.length+1+P.length)).mpr m
  have q := (first_parent (A.length+1+P.length+1+B.length)).mpr k
  rw [← same_native r1 r2,parent_row] at p
  rw [← same_native g l,parent_row] at q
  rw [← same_native g l,← same_native r1 r2]
  exact native_sibling std q r0 p

theorem native_front (std : IsStd E) (st : StackAt E o A) (get : E.colAt o = some b)
    (layout : (Phys.body E o).cols = P ++ D.cols) (len : (A ++ [b] ++ P).length = x+1) : Front x D := by
  intro a hd B c F v i pay
  obtain ⟨T,rfl⟩ := first_of hd
  rw [← len,List.length_append] at v
  obtain ⟨K,q,_⟩ := in_segment (D := Phys.body E o) (P := P) (by rw [layout]) v
  obtain ⟨y,h,g,_⟩ := actual_place st get (List.prefix_refl _) q
  rw [← List.append_assoc] at h
  have sz : y.num 0 = x+1+B.length := by rw [← h.len,List.length_append,len]
  rw [← same_native g sz,parent_row] at pay
  rw [← same_native g sz]
  suffices Pays (priceRow (x+1) a) x (query E y (i+1)) from
    (le_first this).trans (le_max_right _ _)
  have eq : (B ++ [c]).head? = some a := by
    rcases v.cases' with ⟨R,u,_⟩|⟨R,d,U,p,G,W,u,_,_,rfl⟩
    · cases B with
      | nil => exact congrArg some (List.cons.inj u).1.symm
      | cons b B => exact congrArg some (List.cons.inj u).1.symm
    cases R with
    | nil => exact congrArg some (List.cons.inj u).1.symm
    | cons b R => exact congrArg some (List.cons.inj u).1.symm
  cases B with
  | nil =>
    obtain rfl := Option.some.inj eq
    simp only [List.length_nil,Nat.add_zero] at sz
    rw [← same_native g sz];exact first_budget std pay .refl sz (.inl rfl)
  | cons d B =>
    obtain rfl := Option.some.inj eq
    obtain ⟨r,z,g',p⟩ := native_visible (B := A ++ [b] ++ P) h rfl
    rw [len] at z p
    rw [← same_native g' p];exact first_budget std pay .refl p (.inr z)

theorem native_store (std : IsStd E) (st : StackAt E o A) (get : E.colAt o = some b) :
    Store A b (Phys.body E o) := by
  refine ⟨native_front (P := []) std st get rfl (by simp),?_⟩
  intro P c T e _
  exact native_front (P := P ++ [c]) std st get (by rw [e,List.append_assoc];rfl) (by simp;omega)

end R5Z.HistLocal
