import R5ZHistoryReduce
/-! 真地址的单一输入，仅给本根的原生列和真实底体前段。 -/
set_option autoImplicit false
namespace R5Z.History
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT
variable {x z p : ℕ} {X A S B P R T U : Stack} {a b c l : Column} {L : Log}
  {D H E F V G : Forest} {o r : ColAddr}

theorem follow_place (s : StackAt E o A) (g : E.colAt o = some a)
    (m : follow E o = B ++ c::T) :
    ∃ y, StackAt E y (A ++ [a] ++ B) ∧ E.colAt y = some c ∧ y.resolve 0 A.length = some o ∧
      Phys.body E y = PhysBT.body ((A ++ [a]).length+B.length) T := by
  let y : ColAddr := ⟨o.path,o.col+1+B.length⟩
  have num : y.num 0 = A.length+1+B.length := by rw [s.len];simp [y,ColAddr.num,Nat.add_assoc]
  have r : y.resolve 0 A.length = some o := (ColAddr.resolve_spec _ _ _ _).mpr
    ⟨.inr ⟨rfl,by simp [y];omega⟩,s.len.symm⟩
  obtain ⟨D,v,get⟩ := Option.bind_eq_some_iff.mp g
  have t : D.cols.drop (o.col+1) = B ++ c::T := by simpa [follow,v] using m
  refine ⟨y,⟨by rw [num];simp;omega,?_⟩,?_,r,?_⟩
  · intro p l
    rw [List.length_append,List.length_append,List.length_singleton] at l
    rcases lt_trichotomy p A.length with h|h|h
    · obtain ⟨u,b,e⟩ := s.slot _ h
      exact ⟨_,(ColAddr.resolve_of_resolve_lt r h).symm.trans b,by
        rw [List.getElem?_append_left (by simp;omega : p < (A ++ [a]).length),List.getElem?_append_left h,e]⟩
    · subst p;exact ⟨o,r,by simp [g]⟩
    let j := p - (A.length+1)
    have k : j < B.length := by unfold j;omega
    let u : ColAddr := ⟨o.path,o.col+1+j⟩
    have u0 : u.num 0 = A.length+1+j := by rw [s.len];simp [u,ColAddr.num,Nat.add_assoc]
    refine ⟨u,(ColAddr.resolve_spec _ _ _ _).mpr ⟨.inr ⟨rfl,by simp [u,y,k]⟩,
      u0.trans (Nat.add_sub_of_le h)⟩,?_⟩
    rw [List.getElem?_append_right (by simp;omega : (A ++ [a]).length ≤ p),List.length_append,
      List.length_singleton,Tree.colAt,show u.path = o.path from rfl,v,Option.bind_some]
    change B[j]? = D.cols[o.col+1+j]?
    rw [← List.getElem?_drop,t,List.getElem?_append_left k]
  · rw [Tree.colAt,show y.path = o.path from rfl,v,Option.bind_some]
    change D.cols[o.col+1+B.length]? = _
    rw [← List.getElem?_drop,t,List.getElem?_append_right le_rfl,Nat.sub_self];rfl
  have u : follow E y = T := by
    simp only [follow,y,v,Option.getD_some,Nat.add_assoc (o.col+1),← List.drop_drop,t,
      List.drop_left,List.drop_succ_cons,List.drop_zero]
  have b : stays (A.length+1+B.length) = PhysBT.below (A.length+1+B.length) := by
    funext a;cases a with
    | nil => rfl
    | cons p a => cases p;rfl
  rw [Phys.body,u,num,segment,b,PhysBT.body,List.length_append,List.length_singleton]

theorem actual_place (s : StackAt E o A) (g : E.colAt o = some a)
    (sub : V.cols <+: (Phys.body E o).cols) (p : Place (A ++ [a]).length V B c H) :
    ∃ y, StackAt E y (A ++ [a] ++ B) ∧ E.colAt y = some c ∧ y.resolve 0 A.length = some o ∧
      H ≤ Phys.body E y := by
  have t : V.cols <+: follow E o := sub.trans (List.takeWhile_prefix _)
  obtain ⟨W,t⟩ := t
  cases V with
  | node R =>
    change R ++ W = _ at t
    change Place _ (forest R) _ _ _ at p
    rcases p.cases' with ⟨T,rfl,rfl⟩|⟨P,d,T,q,F,U,rfl,m,k,rfl⟩
    · rw [List.append_assoc,List.cons_append] at t
      obtain ⟨y,v,here',r,b⟩ := follow_place s g t.symm
      exact ⟨y,v,here',r,(body_prefix _ _ _).trans_eq b.symm⟩
    rw [List.append_assoc,List.cons_append] at t
    obtain ⟨y,v,here',r,_⟩ := follow_place s g t.symm
    obtain ⟨j,slot⟩ := List.mem_iff_getElem?.mp m
    let e : EntryAddr := ⟨y,j⟩
    have f : E.forestAt e.heightPath = some F := by
      simp [Tree.forestAt_heightPath,Tree.heightAt,Tree.entryAt,e,here',slot]
    have l : (A ++ [a] ++ P ++ [d]).length = (A ++ [a]).length + P.length + 1 := by
      simp [Nat.add_assoc];omega
    rw [← l] at k
    obtain ⟨u,i,w⟩ := k
    obtain ⟨b,pre,z,h,eq⟩ := view_at (v.push here' j) f w
    have ry := EntryAddr.resolve_host (e := e) pre
    rw [← List.append_assoc,← List.append_assoc]
    exact ⟨b,z,h,(ColAddr.resolve_of_resolve_lt ry (ColAddr.resolve_lt r)).symm.trans r,eq.ge⟩

theorem prefix_resolution (h : VisibleRoot o x r) (s : StackAt E o A)
    {y : ColAddr} (t : y.resolve 0 A.length = some o) : y.resolve 0 x = some r := by
  rw [s.len] at t
  rcases h with e|⟨rfl,rfl⟩
  · exact (ColAddr.resolve_of_resolve_lt t (ColAddr.resolve_lt e)).symm.trans e
  exact t

theorem actual_checks (std : IsStd E) (s : StackAt E o A) (g : E.colAt o = some a)
    (sub : V.cols <+: (Phys.body E o).cols) (h : VisibleRoot o x r) :
    Checks x (Phys.body E r) (A ++ [a]) V := by
  constructor
  · intro B c F v
    obtain ⟨_,y,c',_⟩ := actual_place s g sub v
    exact y.sound (std_inL std).1 c'
  intro B c F i v _ _ e _
  obtain ⟨z,y,c',q,_⟩ := actual_place s g sub v
  refine ⟨?_,native_covers std y c' (prefix_resolution h s q) e⟩
  have u := y.equation c'
  unfold PhysBT.row at u;rw [u];exact native_order std z

end R5Z.History
