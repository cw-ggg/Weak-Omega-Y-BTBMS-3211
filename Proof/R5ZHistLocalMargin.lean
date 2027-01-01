import R5ZHistLocalCaps
/-! 只对高于两裸且严格早于根首欠的同出口，保留相对于该根实尾的界。 -/
set_option autoImplicit false
namespace R5Z.HistLocal
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History R5Z.HistRun
variable {w d x y z i j p q : ℕ} {A B P R T U X Y : Stack} {a b c l r : Column}
  {D E F G H J K V : Forest} {s Q : List Key} {t u : Patch} {L : List Patch} {o : ColAddr}

def ReturnAt (x : ℕ) (a : Column) (S : Stack) (c : Column) (i : ℕ) :=
  Exit S c i x ∧ two < due (priceRow S.length c) i ∧ Cleared (priceRow x a) (due (priceRow S.length c) i)

def Margin (A : Stack) (a : Column) (G : Forest) :=
  ∀ B c H i, Place (A ++ [a]).length G B c H → ReturnAt A.length a (A ++ [a] ++ B) c i →
    H ≤ shift A.length ((A ++ [a] ++ B).length-A.length) G

def Margins (A R : Stack) := ∀ P a T, R = P ++ a::T → Public (A ++ P ++ [a]) (A ++ P).length →
    Margin (A ++ P) a (forest T)

theorem margin_prefix (h : Margin A a G) (e : F.cols <+: G.cols) : Margin A a F := by
  intro B c H i v t
  obtain ⟨W,g⟩ := (show F.cols <+: G.cols from e)
  obtain ⟨K,q,l⟩ := in_segment (P := []) (z := (A ++ [a]).length) (D := G) (show F.cols <+: G.cols from ⟨W,g⟩) v
  obtain ⟨_,_,y⟩ := v
  apply trim_low W y.short.le
  rw [g,show Tree.node G.cols = G by cases G;rfl];exact l.trans (h _ _ _ i q t)

theorem margins_prefix (h : Margins A R) (e : P <+: R) : Margins A P := by
  obtain ⟨W,rfl⟩ := e
  intro U c T u p
  exact margin_prefix (h U c (T ++ W) (by rw [u,List.append_assoc,List.cons_append]) p) (List.prefix_append _ _)

theorem margins_drop (h : Margins A (P ++ R)) : Margins (A ++ P) R := by
  intro U c T u
  simpa only [List.append_assoc] using h (P ++ U) c T (by rw [u,List.append_assoc])

theorem margins_cons : Margins A (c::T) ↔
    (Public (A ++ [c]) A.length → Margin A c (forest T)) ∧ Margins (A ++ [c]) T := by
  constructor
  · intro h
    refine ⟨by simpa using h [] c T rfl,fun P a R e => ?_⟩
    simpa using h (c::P) a R (by rw [e];rfl)
  rintro ⟨u,h⟩ P a R e
  cases P with
  | nil => obtain ⟨rfl,rfl⟩ := List.cons.inj e;simpa using u
  | cons d P =>
    obtain ⟨rfl,k⟩ := List.cons.inj e
    simpa using h P a R k

-- 依 History.follow_place 与 actual_place 的地址构造，保留底体截取以前的整个同层尾串。
theorem follow_full (s : StackAt E o A) (g : E.colAt o = some a)
    (m : follow E o = B ++ c::T) :
    ∃ y, StackAt E y (A ++ [a] ++ B) ∧ E.colAt y = some c ∧ y.resolve 0 A.length = some o ∧
      follow E y = T := by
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
  show follow E y = T
  simp only [follow,y,v,Option.getD_some,Nat.add_assoc (o.col+1),← List.drop_drop,t,
      List.drop_left,List.drop_succ_cons,List.drop_zero]

theorem actual_follow (s : StackAt E o A) (g : E.colAt o = some a)
    (t : V.cols <+: follow E o) (p : Place (A ++ [a]).length V B c H) :
    ∃ y, StackAt E y (A ++ [a] ++ B) ∧ E.colAt y = some c ∧ y.resolve 0 A.length = some o ∧
      H ≤ Phys.body E y := by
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

theorem native_margins (std : IsStd E) (st : StackAt E o A) (get : E.colAt o = some b) :
    Margins (A ++ [b]) (Phys.body E o).cols := by
  intro P a T e _ B c H i v t
  obtain ⟨W,r⟩ := show (Phys.body E o).cols <+: follow E o from List.takeWhile_prefix _
  rw [e,List.append_assoc,List.cons_append] at r
  obtain ⟨y,h,g,_,u⟩ := follow_full st get r.symm
  have m : (forest T).cols <+: follow E y := ⟨W,u.symm⟩
  obtain ⟨j,t0,g0,r0,k⟩ := actual_follow h g m v
  obtain ⟨_,_,v0⟩ := v
  apply trim_low W v0.short.le
  have l := k.trans (exits std t0 g0 r0 t.1).le
  have z : Phys.body E y ≤ forest (T ++ W) := by
    apply forest_prefix;rw [← u];exact List.takeWhile_prefix _
  exact l.trans (shift_le_shift_D3 _ _ z)

end R5Z.HistLocal
