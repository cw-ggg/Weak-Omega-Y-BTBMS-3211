import R5ZHistLocalReceipt
/-! 原生附高的每条底父链留在宿主以内。单裸起首时，直接挂在宿主上的同胞也是单裸。 -/
set_option autoImplicit false
namespace R5Z.HistLocal
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History R5Z.HistRun
variable {w d x y z i j p q : ℕ} {A B P R T U X Y : Stack} {a b c l r : Column}
  {D E F G H J K V : Forest} {s Q : List Key} {t u : Patch} {L : List Patch} {o : ColAddr}

theorem inner_frame (g : CondI E) (st : StackAt E o A) (get : E.colAt o = some b) (m : (p,F) ∈ b) :
    ∀ c ∈ F.cols, PhysBT.below A.length c = true := by
  intro c r
  obtain ⟨k,slot⟩ := List.mem_iff_getElem?.mp m
  let e : EntryAddr := ⟨o,k⟩
  have entry : E.entryAt e = some (p,F) := by simp [Tree.entryAt,e,get,slot]
  have at0 := (Tree.mem_entryAddrs_iff E e).mpr (Option.isSome_iff_exists.mpr ⟨_,entry⟩)
  obtain ⟨q,H,R,rfl,l⟩ := g _ at0 _ _ entry (by rintro rfl;contradiction) c r
  exact decide_eq_true (st.len.trans_le l)

theorem native_framed (std : IsStd E) (st : StackAt E o A) (get : E.colAt o = some b) :
    Framed (A.length+1) (Phys.body E o) := by
  rw [show A.length+1=(A ++ [b]).length by simp]
  intro P a H v p F m
  obtain ⟨y,f,g,_⟩ := actual_place st get (List.prefix_refl _) v
  rw [← List.length_append]
  exact inner_frame (std_inL std).2.1 f g m

theorem inner_address (st : StackAt E o A) (get : E.colAt o = some b) (m : (p,F) ∈ b)
    (v : Place (A.length+1) F B c G) : ∃ y, StackAt E y (A ++ [b] ++ B) ∧ E.colAt y = some c := by
  obtain ⟨k,slot⟩ := List.mem_iff_getElem?.mp m
  let e : EntryAddr := ⟨o,k⟩
  have entry : E.forestAt e.heightPath = some F := by
    simp [Tree.forestAt_heightPath,Tree.heightAt,Tree.entryAt,e,get,slot]
  obtain ⟨tr,j,h⟩ := v
  rw [show A.length+1=(A ++ [b]).length by simp] at h
  obtain ⟨y,_,u,w,_⟩ := view_at (st.push get k) entry h
  exact ⟨_,u,w⟩

theorem inner_within (std : IsStd E) (st : StackAt E o A) (get : E.colAt o = some b) (m : (p,F) ∈ b) :
    Within A.length F := by
  have g := (std_inL std).2.1
  refine within ?_ ?_ (inner_frame g st get m)
  · obtain ⟨k,slot⟩ := List.mem_iff_getElem?.mp m
    exact Protect.inner_formed (e := ⟨o,k⟩) (p := p) g (by simp [Tree.entryAt,get,slot])
  intro B c G v q V y
  obtain ⟨i,r,h⟩ := inner_address st get m v
  rw [← show (A ++ [b] ++ B).length=A.length+1+B.length by simp;omega]
  exact inner_frame g r h y

theorem unit_sibling (std : IsStd E) (st : StackAt E o A) (get : E.colAt o = some b) (m : (p,F) ∈ b)
    (head : F.cols.head? = some [(A.length,Tree.empty)]) (v : Place (A.length+1) F B c G)
    (fst : paysFirst c A.length) : c = [(A.length,Tree.empty)] := by
  have eq : (B ++ [c]).head? = some [(A.length,Tree.empty)] := by
    rw [← unpack F] at v
    rcases v.cases' with ⟨R,u,_⟩|⟨R,d,U,q,H,W,u,_,_,rfl⟩
    · rw [u] at head
      cases B <;> exact head
    rw [u] at head
    cases R <;> exact head
  obtain ⟨y,h,g⟩ := inner_address st get m v
  cases B with
  | nil => exact Option.some.inj eq
  | cons d B =>
    obtain rfl := Option.some.inj eq
    obtain ⟨r,z,f,n⟩ := native_visible (B := A ++ [b]) h rfl
    rw [List.length_append,List.length_singleton] at n
    have a := (first_parent (y.num 0)).mpr fst
    rw [← same_native g rfl,parent_row] at a
    have b0 : (parents E r)[0]? = some A.length := by rw [← parent_row,same_native f n];rfl
    have l := native_sibling std a z b0
    rw [same_native g rfl,same_native f n] at l
    cases c with
    | nil => contradiction
    | cons u c =>
      obtain ⟨q,V⟩ := u
      have e : q = A.length := Option.some.inj fst
      subst q
      change toLex (A.length,relKey (y.num 0) V) :: tokens (priceRow (y.num 0) c) ≤
        [toLex (A.length,relKey (A.length+1) Tree.empty)] at l
      have low : toLex (A.length,relKey (A.length+1) Tree.empty) ≤ toLex (A.length,relKey (y.num 0) V) :=
        Prod.Lex.le_iff.mpr (.inr ⟨rfl,by
          by_cases t : V = Tree.empty
          · rw [t];exact le_rfl
          exact (relKey_empty_lt (Forest.empty_lt t)).le⟩)
      obtain ⟨e,k⟩ := (cons_cases l).resolve_left low.not_gt
      have off : V = Tree.empty := relKey_injective _ (Prod.mk.inj (toLex.injective e)).2
      cases c with
      | nil => rw [off]
      | cons => exact (k.not_gt (List.nil_lt_cons _ _)).elim

end R5Z.HistLocal
