import R5ZPhysStack

/-! (6.8) 的起始比较来自标准入口。整价内部出现由原生栈取回。 -/
set_option autoImplicit false
namespace R5Z.Phys
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.PhysBT
variable {E F H : Forest} {c o : ColAddr} {A B : Stack} {C : Column} {t : Trail}
  {i j x p : ℕ} {W : List Key}

theorem StackAt.equation (s : StackAt E c A) (get : E.colAt c = some C) :
    PhysBT.row A.length C = row E c := by rw [s.len,row,raw,get];rfl

theorem StackAt.earlier (s : StackAt E c A) (r : c.resolve 0 x = some o) :
    PhysBT.read A x = row E o := by
  have l := ColAddr.resolve_lt r
  rw [← s.len] at l
  obtain ⟨q,rq,u⟩ := s.slot _ l
  obtain rfl := Option.some.inj (r.symm.trans rq)
  rw [PhysBT.read,u,row,ColAddr.resolve_num r];rfl

theorem StackAt.walk (s : StackAt E c A) (h : InL E) (ne : W ≠ [])
    (lp : p < A.length) (path : Walk A W x p) : FPath E c W p x := by
  induction path with
  | stop => exact .refl
  | @next a b l e _ ih =>
    obtain ⟨o,r,_⟩ := s.slot a lp
    rw [PhysBT.send,s.earlier r] at e
    split at e
    · exact .head ⟨o,r,e⟩ (ih (l.trans lp))
    · exact (g_refines h ne ((read_edge _ _ _ _ _).mpr ⟨o,r,e⟩)).trans (ih (l.trans lp))

theorem parent_row (E : Forest) (c : ColAddr) (i : ℕ) :
    parent (row E c) i = (parents E c)[i]? := by
  simp [row,raw,PhysBT.parent,priceRow,parents,Function.comp_def]

theorem query_pos (e : (parents E c)[i]? = some p) : query E c (i+1) ≠ [] := by
  have l := (List.getElem?_eq_some_iff.mp e).1
  rw [length_parents_F7,length_actualKeys] at l
  have l' : i < (keys (row E c)).length := by simpa [keys,row,raw,priceRow] using l
  exact ((nil_le_list _).trans_lt (cutQuery_lt_succ (keys (row E c)) l')).ne'

theorem exits (std : IsStd E) (s : StackAt E c A) (get : E.colAt c = some C)
    (r : c.resolve 0 x = some o) (e : Exit A C i x) :
    body E c < shift x (A.length-x) (body E o) := by
  simp only [Exit,s.equation get,s.earlier r,parent_row] at e
  obtain ⟨p,pay,l,path,earlier,eq⟩ := e
  have ne := query_pos pay
  have start : cutStart E c (i+1) = p := by simp [cutStart,pay]
  rw [s.len]
  apply native_body std ne _ _ r eq
  · apply isUpward_iff_parents_D7.mpr
    refine ⟨mem_colAddrs_of_parents pay,(List.getElem?_eq_some_iff.mp pay).1,?_⟩
    intro q g
    rw [← parent_row] at g
    obtain ⟨y,m,rfl⟩ := Option.map_eq_some_iff.mp g
    exact earlier y (List.mem_of_getElem? (i := 0) (by rw [List.getElem?_drop,Nat.add_zero];exact m))
  · rw [start]
    exact s.walk (std_inL std) ne l path

def VisibleRoot (c : ColAddr) (x : ℕ) (o : ColAddr) : Prop :=
  c.resolve 0 x = some o ∨ x = c.num 0 ∧ o = c

theorem real_source (std : IsStd E) (s : StackAt E c A) (get : E.colAt c = some C)
    (r : VisibleRoot c x o) {C' : Column} {m q : ℕ} (slot : C[m]? = some (q,F))
    (v : View (A.length+1) F t j B C' H)
    (e : Exit (A ++ [C] ++ B) C' i x) :
    H < shift x ((A ++ [C] ++ B).length-x) (body E o) := by
  let d : EntryAddr := ⟨c,m⟩
  have hf : E.forestAt d.heightPath = some F := by
    simp [Tree.forestAt_heightPath,Tree.heightAt,Tree.entryAt,d,get,slot]
  rw [show A.length+1 = (A ++ [C]).length by simp] at v
  obtain ⟨u,pre,st,here,eq⟩ := view_at (s.push get m) hf v
  rw [← eq]
  apply exits std st here _ e
  have loc : u.resolve 0 (c.num 0) = some c := EntryAddr.resolve_host (e := d) pre
  rcases r with a|⟨rfl,rfl⟩
  · rw [← ColAddr.resolve_of_resolve_lt loc (ColAddr.resolve_lt a),a]
  exact loc

/-- (6.8) 在原生入口生成的整件抄入目标。无需给出任何旧匹配上界，
    只须被抄入列各内价在给该宿主时有一、两裸形状。 -/
theorem native_copy (std : IsStd E) (s : StackAt E c A) (get : E.colAt c = some C)
    (shape : Shaped A.length C) (r : VisibleRoot c x o)
    {C' b : Column} {q k n : ℕ} (made : (closeLevel A.length C)[i]? = some C')
    (slot : (q,F) ∈ C') (v : View (A.length+(i+1)+1) F t k B b H)
    (e : Exit (atCopy A C (i+1) B) b n x) :
    H ≤ shift x ((atCopy A C (i+1) B).length-x) (body E o) := by
  have l : x ≤ A.length := by
    rw [s.len]
    rcases r with a|⟨a,_⟩
    · exact (ColAddr.resolve_lt a).le
    exact a.le
  apply transfer (D := body E o) (log := []) (s.sound (std_inL std).1 get) shape l
    (by simp) made slot v _ e
  intro _ _ _ _ _ _ old view found
  exact (real_source std s get r old view found).le

end R5Z.Phys
