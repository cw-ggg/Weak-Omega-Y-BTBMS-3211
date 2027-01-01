import R5ZHistEntrySite
set_option autoImplicit false
namespace R5Z.HistEntry
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History R5Z.HistRun R5Z.HistLocal R5Z.HistStart R5Z.HistGrowth R5Z.HistPrefix R5Z.Phys.Protect R5Z.HistPending
variable {w x z n k i p q d : ℕ} {A B P R T U S : Stack} {a b c l : Column} {D E F G H J K V : Forest}
  {s Q : List Key} {g j : Port} {t : Patch} {M : Menu}

variable {o : ColAddr}

/-- 内价的真实地址没有截短。最低回复只查各地址的首个孩子。 -/
theorem sealedHeight (ends : Ends E) (st : StackAt E o A) (get : E.colAt o = some b) (m : (p,F) ∈ b) :
    Sealed (A ++ [b]) F := by
  induction n : sizeOf F using Nat.strongRecOn generalizing A o b p F with
  | ind n ih =>
    obtain ⟨k,slot⟩ := List.mem_iff_getElem?.mp m
    let e : EntryAddr := ⟨o,k⟩
    have entry : E.forestAt e.heightPath = some F := by
      simp [Tree.forestAt_heightPath,Tree.heightAt,Tree.entryAt,e,get,slot]
    rw [← unpack F]
    apply sealSites
    intro P c T eq
    have v : Place (A ++ [b]).length F P c (PhysBT.body ((A ++ [b]).length+P.length) T) := by
      rw [← unpack F,eq];exact here _ _ _ _
    obtain ⟨_,_,v⟩ := v
    obtain ⟨r,_,f,t,y⟩ := view_at (st.push get k) entry v
    constructor
    · rintro ⟨q,H⟩ u
      apply ih _ _ f t u rfl
      have v := List.sizeOf_lt_of_mem (show c ∈ F.cols by rw [eq];simp)
      have a := List.sizeOf_lt_of_mem u
      cases F;rw [Tree.node.sizeOf_spec] at n;rw [Prod.mk.sizeOf_spec] at a;rw [Tree.cols] at v;omega
    intro a pub m0
    have w := (ends _ _ _ f t pub).2
    rw [y,← List.length_append] at w;exact trimNext w a pub m0

theorem slotsAt (ends : Ends E) (st : StackAt E o A) (get : E.colAt o = some b) : Slots A b := by
  rintro ⟨_,_⟩ m;exact sealedHeight ends st get m

/-- 附高两裸上限与换父的实际余串。 -/
def Height (E : Forest) : Prop := ∀ r S l, StackAt E r S → E.colAt r = some l →
    ∀ p F, (p,F) ∈ l → HistRun.Switch S.length (S.length+1) F ∧ HistRun.Direct S.length (S.length+1) F two

theorem innerAt (height : Height E) (st : StackAt E o A) (get : E.colAt o = some b) :
    Interior (A.length+1) (Phys.body E o) := by
  rw [show A.length+1=(A ++ [b]).length by simp]
  intro P a H v p F m
  obtain ⟨y,f,g,_⟩ := actual_place st get (List.prefix_refl _) v
  rw [← List.length_append];exact height _ _ _ f g _ _ m
theorem withinAt (path : Roads E) (st : StackAt E o A) (get : E.colAt o = some b) (m : (p,F) ∈ b) :
    Within A.length F := by
  have g := path.2.1
  refine within ?_ ?_ (inner_frame g st get m)
  · obtain ⟨k,slot⟩ := List.mem_iff_getElem?.mp m
    exact Protect.inner_formed (e := ⟨o,k⟩) (p := p) g (by simp [Tree.entryAt,get,slot])
  intro B c G v q V y
  obtain ⟨i,r,h⟩ := inner_address st get m v
  rw [← show (A ++ [b] ++ B).length=A.length+1+B.length by simp;omega]
  exact inner_frame g r h y

theorem oneAt (sib : SameFather E) (st : StackAt E o A) (get : E.colAt o = some b) (m : (p,F) ∈ b)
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
    have l := sib _ r _ a (by rw [n];simpa using z) b0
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

end R5Z.HistEntry
