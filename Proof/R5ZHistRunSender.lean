import R5ZHistorySync
/-! 在未完成的森林内只按本列同父段和换父时的实余列读费。 -/
set_option autoImplicit false
namespace R5Z.HistRun
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History
variable {x z i j : ℕ} {R : Row Key} {F H : Forest} {c : Column} {B : Stack} {Q : List Key}

theorem interval_due (n : Noninc (tokens R)) (a : PhysBT.parent R j = some x)
    (b : PhysBT.parent R i = some x) (l : j ≤ i) :
    ∃ V, V ≠ [] ∧ bill x V <+: R.drop j ∧ due R i = OY.credit (cutQuery (keys R) j) V := by
  have f : PhysBT.parent (R.drop j) 0 = some x := by simpa [PhysBT.parent] using a
  have t : PhysBT.parent (R.drop j) (i-j) = some x := by
    rw [PhysBT.parent,List.getElem?_drop,Nat.add_sub_of_le l];exact b
  have order : Noninc (tokens (R.drop j)) := by rw [tokens_drop];exact n.drop
  let V := due (R.drop j) (i-j)
  have e : bill x V = (R.drop j).take (i-j+1) := initial_bill order f t le_rfl
  refine ⟨V,?_,by rw [e];exact List.take_prefix _ _,?_⟩
  · obtain ⟨_,k,_⟩ := Option.map_eq_some_iff.mp t
    have y := (List.getElem?_eq_some_iff.mp k).1
    have d := congrArg List.length e
    simp only [bill,List.length_map,List.length_take,min_eq_left (Nat.succ_le_of_lt y)] at d
    exact List.length_pos_iff.mp (by omega)
  unfold V
  rw [due,due,cutQuery,cutQuery,keys_drop,show i+1=j+(i-j+1) by omega,List.take_add,
    ← nu_append_nu,Guard.nu_reduce,OY.reduce_append (nu_noninc _),← Guard.nu_reduce];rfl

/-- 只在父号降到 x 的第一槽查条件 B 的最后发送者。 -/
def Switch (x z : ℕ) (F : Forest) :=
  ∀ B c H, Place z F B c H → ∀ j p,
  PhysBT.parent (priceRow (z+B.length) c) j = some p → x < p →
  PhysBT.parent (priceRow (z+B.length) c) (j+1) = some x →
  ∃ P a T, B = P ++ a::T ∧
    let W := due (priceRow (z+B.length) c) j
    let Y := priceRow (z+P.length) a
    g Y W = some x ∧ tokens ((priceRow (z+B.length) c).drop (j+1)) ≤ tokens (rest Y W)

def Direct (x z : ℕ) (F : Forest) (Q : List Key) :=
  ∀ B c H, Place z F B c H → PhysBT.parent (priceRow (z+B.length) c) 0 = some x →
    charge x (priceRow (z+B.length) c) ≤ Q

def Limit (x z : ℕ) (F : Forest) (Q : List Key) :=
  ∀ B c H, Place z F B c H → ∀ i, PhysBT.parent (priceRow (z+B.length) c) i = some x →
    due (priceRow (z+B.length) c) i ≤ Q

theorem first_in_group (n : Noninc (tokens R)) (a : PhysBT.parent R i = some x) :
    ∃ j, j ≤ i ∧ PhysBT.parent R j = some x ∧
      (j = 0 ∨ ∃ k p, j = k+1 ∧ PhysBT.parent R k = some p ∧ x < p) := by
  have ex : ∃ j, PhysBT.parent R j = some x := ⟨i,a⟩
  let j := Nat.find ex
  have f : PhysBT.parent R j = some x := Nat.find_spec ex
  refine ⟨j,Nat.find_min' ex a,f,?_⟩
  rcases Nat.eq_zero_or_pos j with h|h
  · exact .inl h
  obtain ⟨_,s,_⟩ := Option.map_eq_some_iff.mp f
  have len := ((Nat.sub_lt h (show 0 < 1 by decide)).trans (List.getElem?_eq_some_iff.mp s).1)
  have e := List.getElem?_eq_getElem len
  have y : PhysBT.parent R (j-1) = some R[j-1].1 := by rw [PhysBT.parent,e];rfl
  refine .inr ⟨_,_,(Nat.sub_add_cancel h).symm,y,(ordered n y f (by omega)).lt_of_ne ?_⟩
  exact fun q => Nat.find_min ex (show j-1 < j by omega) (q.symm ▸ y)

theorem limit (ord : Rows z F) (sw : Switch x z F) (u : Direct x z F Q) : Limit x z F Q := by
  intro B c H v i pay
  induction m : B.length using Nat.strongRecOn generalizing B c H i with
  | ind d ih =>
    subst d
    have n := (ord _ _ _ v).2
    obtain ⟨j,l,f,rfl|⟨k,p,rfl,gp,lt⟩⟩ := first_in_group n pay
    · apply le_trans _ (u _ _ _ v f)
      apply le_of_not_gt
      intro bad
      have v' : Over (priceRow (z+B.length) c) x (charge x (priceRow (z+B.length) c)) := by
        refine ⟨i,?_,bad⟩
        intro k hk
        obtain ⟨_,r,_⟩ := Option.map_eq_some_iff.mp pay
        have len := (hk.trans_lt (List.getElem?_eq_some_iff.mp r).1)
        have e := List.getElem?_eq_getElem len
        have h : PhysBT.parent (priceRow (z+B.length) c) k = some ((priceRow (z+B.length) c)[k]).1 := by
          rw [PhysBT.parent,e];rfl
        rw [h,le_antisymm (ordered n f h (Nat.zero_le _)) (ordered n h pay hk)]
      exact (lt_irrefl _) ((charge_over _).mpr v')
    obtain ⟨P,a,T,cut,g,h⟩ := sw _ _ _ v _ _ gp lt f
    obtain ⟨V,ne,sub,eq⟩ := interval_due n f pay l
    have b : tokens (bill x V) ≤ tokens ((priceRow (z+B.length) c).drop (k+1)) := by
      obtain ⟨W,e⟩ := sub
      rw [← e,tokens_append];exact OY.pre_le _ _
    obtain ⟨K,q⟩ := before_place (cut ▸ v : Place _ _ (P ++ a::T) _ _)
    obtain ⟨r,hp,u⟩ := sender_reprice (b.trans h) (cutQuery_noninc _ _) g (ord _ _ _ q).2 ne
    exact eq.trans_le (u.trans (ih P.length (by simp [cut]) P a K q r hp rfl))

end R5Z.HistRun
