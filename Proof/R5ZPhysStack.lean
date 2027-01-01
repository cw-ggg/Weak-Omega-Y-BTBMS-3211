import R5ZPhysBody
import R5ZPhysBTTransfer

/-! 将按原生 ColAddr 解析的栈与补全、投影使用的实际栈对接。 -/
set_option autoImplicit false
namespace R5Z.Phys
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.PhysBT
variable {E F H : Forest} {c o : ColAddr} {A B : Stack} {C : Column} {π t : Trail} {j : ℕ}

structure StackAt (E : Forest) (c : ColAddr) (A : Stack) : Prop where
  len : A.length = c.num 0
  slot : ∀ p, p < A.length → ∃ o, c.resolve 0 p = some o ∧ A[p]? = E.colAt o

def visible (E : Forest) (c : ColAddr) : Stack :=
  (List.range (c.num 0)).map fun p => ((c.resolve 0 p).bind E.colAt).getD []

theorem actual_stack (hc : c ∈ E.colAddrs) : StackAt E c (visible E c) := by
  constructor
  · simp [visible]
  intro p l
  simp only [visible,List.length_map,List.length_range] at l
  obtain ⟨o,r⟩ := Option.isSome_iff_exists.mp ((ColAddr.resolve_isSome_iff 0 c p).mpr ⟨Nat.zero_le _,l⟩)
  have ho := mem_colAddrs_of_onStack hc ((ColAddr.resolve_spec 0 _ _ _).mp r).1
  obtain ⟨b,hb⟩ := Option.isSome_iff_exists.mp ((Tree.mem_colAddrs_iff _ _).mp ho)
  exact ⟨o,r,by simp [visible,l,r,hb]⟩

structure Frame (E : Forest) (π : Trail) (A : Stack) : Prop where
  len : A.length = (π.map (·.1+1)).sum
  slot : ∀ d : ColAddr, π <+: d.path → ∀ p, p < A.length →
    ∃ o, d.resolve 0 p = some o ∧ A[p]? = E.colAt o

private theorem here_num (f : Frame E π A) (i : ℕ) :
    (⟨π,i⟩ : ColAddr).num 0 = A.length+i := by simp [ColAddr.num,f.len]

private theorem at_extended (f : Frame E π A) (g : E.forestAt π = some F)
    (pre : π <+: c.path) (u : ℕ) (st : ∀ i < u, c.OnStack ⟨π,i⟩)
    (p : ℕ) (l : p < (A ++ F.cols.take u).length) :
    ∃ o, c.resolve 0 p = some o ∧ (A ++ F.cols.take u)[p]? = E.colAt o := by
  rcases lt_or_ge p A.length with k|k
  · obtain ⟨o,r,h⟩ := f.slot c pre p k
    exact ⟨o,r,by rwa [List.getElem?_append_left k]⟩
  rw [List.length_append,List.length_take] at l
  have b : p-A.length < u := by omega
  refine ⟨⟨π,p-A.length⟩,(ColAddr.resolve_spec 0 _ _ _).mpr ⟨st _ b,?_⟩,?_⟩
  · rw [here_num f];omega
  rw [List.getElem?_append_right k,List.getElem?_take_of_lt b]
  simp [Tree.colAt,g]

theorem Frame.inner (f : Frame E π A) (g : E.forestAt π = some F)
    {k : ℕ} (get : F.cols[j]? = some C) : Frame E (π ++ [(j,k)]) (A ++ F.cols.take (j+1)) := by
  constructor
  · have l := (List.getElem?_eq_some_iff.mp get).1
    simp [f.len,l]
  intro d pre
  apply at_extended f g ((List.prefix_append _ _).trans pre)
  intro i h
  left
  obtain ⟨t,ht⟩ := pre
  refine ⟨π.length,j,k,?_,?_,Nat.le_of_lt_succ h⟩
  · rw [← ht,List.append_assoc,List.getElem?_append_right le_rfl,Nat.sub_self];rfl
  rw [← ht,List.append_assoc,List.take_left]

theorem view_at (f : Frame E π A) (g : E.forestAt π = some F)
    (v : View A.length F t j B C H) :
    ∃ d : ColAddr, π <+: d.path ∧ StackAt E d (A ++ B) ∧ E.colAt d = some C ∧ body E d = H := by
  induction t generalizing π A F B C H with
  | nil =>
    cases v with
    | here get =>
      refine ⟨⟨π,j⟩,List.prefix_refl _,⟨?_,?_⟩,?_,?_⟩
      · have l := (List.getElem?_eq_some_iff.mp get).1
        rw [List.length_append,List.length_take,here_num f,min_eq_left l.le]
      · exact at_extended f g (List.prefix_refl _) _ (fun _ i => .inr ⟨rfl,i⟩)
      · simp [Tree.colAt,g,get]
      · rw [body,here_num f]
        simp only [follow,g,Option.getD_some,segment,PhysBT.body]
        have u : stays (A.length+j) = PhysBT.below (A.length+j) := by
          funext x;cases x with
          | nil => rfl
          | cons a t => cases a;rfl
        rw [u]
  | cons e t ih =>
    cases v with
    | @down _ i k _ _ _ u _ B _ _ get get' sub =>
      have fr := f.inner (k := k) g get
      have z : E.forestAt (π ++ [(i,k)]) = some u.2 := by
        rw [Tree.forestAt_append,g,Option.bind_some,Tree.forestAt,get,Option.bind_some,get']
        cases u;rfl
      have l := (List.getElem?_eq_some_iff.mp get).1
      have len : (A ++ F.cols.take (i+1)).length = A.length+(i+1) := by simp [l]
      rw [← len] at sub
      rw [← List.append_assoc]
      obtain ⟨d,h,res⟩ := ih fr z sub
      exact ⟨d,(List.prefix_append _ _).trans h,res⟩

theorem StackAt.push (s : StackAt E c A) (get : E.colAt c = some C) (j : ℕ) :
    Frame E (EntryAddr.heightPath ⟨c,j⟩) (A ++ [C]) := by
  constructor
  · simp [s.len,ColAddr.num,EntryAddr.heightPath,Nat.add_assoc]
  intro d pre p l
  have r := EntryAddr.resolve_host (e := ⟨c,j⟩) (c := d) pre
  rw [List.length_append,List.length_singleton] at l
  rcases lt_or_ge p A.length with h|h
  · obtain ⟨o,z,eq⟩ := s.slot p h
    refine ⟨o,?_,by rwa [List.getElem?_append_left h]⟩
    rw [← ColAddr.resolve_of_resolve_lt r (by change p < c.num 0;rwa [← s.len])]
    exact z
  · have eq : p = A.length := by omega
    subst p
    refine ⟨c,by rw [s.len];exact r,?_⟩
    rw [List.getElem?_append_right le_rfl,Nat.sub_self,get];rfl

theorem StackAt.sound (s : StackAt E c A) (v : CondV E) (get : E.colAt c = some C) :
    Sound (A ++ [C]) := by
  intro p l
  rw [List.length_append,List.length_singleton] at l
  rcases lt_or_ge p A.length with h|h
  · obtain ⟨o,z,eq⟩ := s.slot p h
    rw [List.getElem?_append_left h,eq]
    exact early_row v (ColAddr.resolve_num z)
  have eq : p = A.length := by omega
  subst p
  rw [List.getElem?_append_right le_rfl,Nat.sub_self]
  have u : raw E c = C := by rw [raw,get];rfl
  rw [List.getElem?_cons_zero,Option.getD_some,← u]
  exact early_row v s.len.symm

end R5Z.Phys
