import R5ZHistEntrySlots
set_option autoImplicit false
namespace R5Z.HistEntry
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History R5Z.HistRun R5Z.HistLocal R5Z.HistStart R5Z.HistGrowth R5Z.HistPrefix R5Z.Phys.Protect R5Z.HistPending
variable {w x z n k i p q d : ℕ} {A B P R T U S : Stack} {a b c l : Column} {D E F G H J K V : Forest}
  {s Q : List Key} {g j : Port} {t : Patch} {M : Menu}

variable {o : ColAddr}

theorem oneLimit (path : Roads E) (sorted : Ordered E) (sib : SameFather E) (height : Height E)
    (st : StackAt E o A) (get : E.colAt o = some b) (m : (p,F) ∈ b)
    (head : F.cols.head? = some [(A.length,Tree.empty)]) :
    Limit A.length (A.length+1) F [Tree.empty] := by
  apply limit _ (height _ _ _ st get _ _ m).1
  · intro B c G v e
    obtain rfl := oneAt sib st get m head v ((first_parent _).mp e)
    change charge A.length (priceRow _ [(A.length,Tree.empty)]) ≤ [Tree.empty]
    simp [charge,priceRow];rfl
  intro B c G v
  obtain ⟨y,u,g⟩ := inner_address st get m v
  have l := u.sound path.1 g (A ++ [b] ++ B).length (by simp)
  have n := sorted y
  rw [← u.equation g,List.length_append] at n
  rw [read_prefix (List.prefix_refl _),List.length_append] at l
  simp only [List.length_append,List.length_singleton] at l n
  exact ⟨l,n⟩
theorem earlierAt {y : ColAddr} (path : Roads E) (first : (parents E y)[i]? = some p)
    (last : (parents E y)[i+1]? = some q) : GPath E y (query E y (i+1)) p q := by
  have a := path.2.2.2 y (mem_colAddrs_of_parents first) _ _ last
  rw [query_eq] at a
  have start : cutStart E y (i+1) = p := by simp [cutStart,first]
  change GPath E y (query E y (i+1)) (cutStart E y (i+1)) q at a
  rw [start] at a;exact a

theorem bareAt (path : Roads E) (sorted : Ordered E) (sib : SameFather E) (height : Height E) (st : StackAt E o A) (get : E.colAt o = some b) (m : (p,F) ∈ b)
    (head : F.cols.head? = some [(A.length,Tree.empty)]) (v : Place (A.length+1) F B c G)
    (pay : PhysBT.parent (priceRow (A.length+1+B.length) c) i = some q) : A.length ≤ q := by
  induction d : B.length using Nat.strongRecOn generalizing B c G i q with
  | ind n ih =>
    subst n
    obtain ⟨y,t,g⟩ := inner_address st get m v
    have reach : ∀ z, A.length < z → z < (A ++ [b] ++ B).length → ∀ j q,
        PhysBT.parent (PhysBT.read (A ++ [b] ++ B) z) j = some q → A.length ≤ q ∧
          (A.length = q → due (PhysBT.read (A ++ [b] ++ B) z) j ≤ [Tree.empty]) := by
      intro z lo hi j q r
      have l : (A ++ [b]).length = A.length+1 := by simp
      have u := v
      rw [← l] at u
      obtain ⟨P,a,H,k,eq,at0⟩ := slot_place u (show (A ++ [b]).length ≤ z by omega) hi.le
      rw [List.getElem?_append_left hi] at at0
      rw [PhysBT.read,at0,Option.getD_some] at r ⊢
      rw [l] at k eq
      rw [eq] at r ⊢
      have less : P.length < B.length := by rw [List.length_append,l] at hi;omega
      exact ⟨ih _ less k r rfl,fun e => oneLimit path sorted sib height st get m head _ _ _ k _ (e.symm ▸ r)⟩
    induction i generalizing q with
    | zero =>
      obtain ⟨_,e,l⟩ := withinAt path st get m _ _ _ v
      exact l.trans_eq (Option.some.inj (e.symm.trans pay))
    | succ i step =>
      have eq : priceRow (A.length+1+B.length) c = Phys.row E y := by
        rw [← t.equation g,List.length_append,List.length_append,List.length_singleton]
      have u := pay
      rw [eq,parent_row] at u
      have len := (List.getElem?_eq_some_iff.mp u).1
      have f := List.getElem?_eq_getElem (l := parents E y) (i := i) (by omega)
      have z := f
      rw [← parent_row,← eq] at z
      rcases (step z).eq_or_lt with l|l
      · rw [← l] at z
        obtain rfl := one_index z (oneLimit path sorted sib height st get m head _ _ _ v _ z)
        obtain rfl := oneAt sib st get m head v ((first_parent _).mp z)
        contradiction
      exact (g_above t reach (cutQuery_noninc _ _) (query_pos f) l (earlierAt path f u)).le

/-- 由实地址的列序、同父、换父、附高和最高档数据产生一般读入。 -/
theorem physical (path : Roads E) (sorted : Ordered E) (sib : SameFather E) (after : AfterFirst E)
    (st : StackAt E o A) (get : E.colAt o = some b) (pub : Public (A ++ [b]) A.length)
    (ends : Ends E) (height : Height E)
    (surface : ∀ s ∈ menu A.length (Phys.body E o), Surface E o s) :
    InitialAt A b (Phys.body E o) := by
  apply siteEntry path sorted sib after st get pub (fun _ _ _ => slotsAt ends) ends _ (innerAt height st get) surface
  intro r S l y a p F m head B c H v q G u
  obtain ⟨i,t⟩ := List.mem_iff_getElem?.mp u
  exact bareAt (i := i) path sorted sib height y a m head v (by rw [PhysBT.parent,priceRow,List.getElem?_map,t];rfl)
end R5Z.HistEntry
