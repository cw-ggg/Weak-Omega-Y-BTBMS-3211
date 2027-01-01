import R5ZHistRunFunds
/-! 在标准入口，每件附高只查首列对宿主的首段。非首实付通过原生实际地址比较归到此处。 -/
set_option autoImplicit false
namespace R5Z.HistRun
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History
variable {x z i : ℕ} {A B P : Stack} {a b c : Column} {D G V E F : Forest} {s : List Key} {t : Patch}
    {r y : ColAddr}

def Tops (z : ℕ) (G : Forest) := ∀ P a H, Place z G P a H → ∀ p F, (p,F) ∈ a →
    ∀ v, F.cols.head? = some v → firstBill (z+P.length) v ≤ two

theorem anchored (std : IsStd E) (st : StackAt E y A) (g : E.colAt y = some a)
    {p : ℕ} (m : (p,G) ∈ a) (v : Place (A.length+1) G B c F)
    (pay : PhysBT.parent (priceRow (A.length+1+B.length) c) i = some A.length) :
    ∃ b, G.cols.head? = some b ∧ due (priceRow (A.length+1+B.length) c) i ≤ firstBill A.length b := by
  obtain ⟨k,slot⟩ := List.mem_iff_getElem?.mp m
  let e : EntryAddr := ⟨y,k⟩
  have entry : E.forestAt e.heightPath = some G := by
    simp [Tree.forestAt_heightPath,Tree.heightAt,Tree.entryAt,e,g,slot]
  have ne : G.cols ≠ [] := fun q => (place_present v) (cols_inj q)
  let b := G.cols.head ne
  have head : G.cols.head? = some b := List.head?_eq_some_head ne
  let o : ColAddr := ⟨e.heightPath,0⟩
  have go : E.colAt o = some b := by simp [Tree.colAt,o,entry];simpa [← List.head?_eq_getElem?] using head
  have num : o.num 0 = A.length+1 := by
    rw [st.len];simp [o,e,ColAddr.num,EntryAddr.heightPath,Nat.add_assoc]
  obtain ⟨tr,j,h⟩ := v
  rw [show A.length+1=(A ++ [a]).length by simp] at h
  obtain ⟨d,hp,u,w,_⟩ := view_at (st.push g k) entry h
  have eq : priceRow (A.length+1+B.length) c = Phys.row E d := by
    rw [← u.equation w,List.length_append,List.length_append,List.length_singleton]
  rw [eq,parent_row] at pay
  have vis : d = o ∨ d.resolve 0 (A.length+1) = some o := by
    obtain ⟨T,hT⟩ := hp
    cases T with
    | nil =>
      rw [List.append_nil] at hT
      cases d with
      | mk path col =>
        change e.heightPath = path at hT
        subst path
        cases col with
        | zero => exact .inl rfl
        | succ j => exact .inr ((ColAddr.resolve_spec _ _ _ _).mpr ⟨.inr ⟨rfl,Nat.succ_pos _⟩,num⟩)
    | cons v T =>
      right
      apply (ColAddr.resolve_spec _ _ _ _).mpr
      refine ⟨.inl ⟨e.heightPath.length,v.1,v.2,?_,?_,Nat.zero_le _⟩,num⟩
      · rw [← hT,List.getElem?_append_right (by exact le_rfl)];simp [e]
      rw [← hT,List.take_left]
  have h := first_budget std pay .refl num vis
  have ew : Phys.row E o = priceRow (A.length+1) b := by simp [Phys.row,raw,go,num]
  rw [ew] at h
  rw [eq]
  exact ⟨_,head,le_first h⟩

theorem native_paid (std : IsStd E) (st : StackAt E r A) (get : E.colAt r = some b)
    (h : Tops (A.length+1) (Phys.body E r)) : Paid [] (A.length+1) (Phys.body E r) := by
  rw [pay_iff]
  intro P a H u p G m B c F v i pay
  have eq : A.length+1 = (A ++ [b]).length := by simp
  obtain ⟨y,t,g,_⟩ := actual_place st get (List.prefix_refl _) (eq ▸ u)
  have len : A.length + 1 + P.length = (A ++ [b] ++ P).length := by rw [List.length_append,eq]
  rw [len] at v pay
  obtain ⟨a0,f,k⟩ := anchored std t g m v pay
  rw [len]
  exact k.trans (by rw [← len];exact h _ _ _ u _ _ m _ f)

end R5Z.HistRun
