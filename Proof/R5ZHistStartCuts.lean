import R5ZHistStartNative
/-! 从第一个低根到两种删点，实物退号在任一分支都可构造。 -/
set_option autoImplicit false
namespace R5Z.HistStart
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History R5Z.HistRun R5Z.HistLocal
variable {x y z p i : ℕ} {A B P R T U : Stack} {a b c : Column} {D E F G H V : Forest}
  {s Q : List Key} {t : Patch} {L : List Patch} {o : ColAddr}

theorem match_layout (m : Matched x b s D) :
    ∃ P R, P = top x s D.cols ∧ bottom x s D.cols = crown x b s P :: R ∧
      D.cols = P ++ crown x b s P :: R := by
  obtain ⟨R,e⟩ := List.head?_eq_some_iff.mp m.2
  exact ⟨_,_,rfl,e,(divide x s D.cols).symm.trans (by rw [e])⟩

theorem Borders.draw (h : Borders x D) (k : KeyOK x s) (m : Matched x b s D) :
    ∃ P R V, Draw x b s D P R V := by
  obtain ⟨P,R,first,low,lay⟩ := match_layout m
  obtain ⟨W,t⟩ := (h _ _ _ lay x (first_crown k.2.2 k.2.1 b P) le_rfl).image
  have j := congrArg Tree.cols t
  rw [PhysBT.shift_cols] at j
  let U := top (x+1+P.length) s R
  have eq : U = R.take U.length := List.prefix_iff_eq_take.mp (read_high _ _ _ _).1
  refine ⟨P,R,forest ((W.cols.drop 1).take U.length),m.1,first,low,?_⟩
  rw [PhysBT.shift_cols,Tree.cols,List.map_take,List.map_drop,j,Tree.cols,List.drop_succ_cons,List.drop_zero]
  exact eq.symm

theorem child_split (t : Patch) (x : ℕ) : ∃ R, t.rest = t.child x ++ R ∧
    ∀ c T, R = c::T → ∀ p, paysFirst c p → p < x+1+t.kept.length := by
  let y := x+1+t.kept.length
  let U := bottom y t.fee t.rest
  let L := U.takeWhile (PhysBT.below y)
  obtain ⟨R,g⟩ := show L <+: U from List.takeWhile_prefix _
  refine ⟨R,?_,?_⟩
  · change t.rest = (top y t.fee t.rest ++ L) ++ R
    rw [List.append_assoc,g];exact (divide _ _ _).symm
  intro c T e p pay
  subst R
  have len : L.length < U.length := by rw [← g,List.length_append,List.length_cons];omega
  have f := stopped (R := U) (f := PhysBT.below y) len
  change PhysBT.below y U[L.length] ≠ true at f
  have at0 : U[L.length]? = some c := by rw [← g,List.getElem?_append_right le_rfl,Nat.sub_self];rfl
  rw [(List.getElem?_eq_some_iff.mp at0).2] at f
  cases c with
  | nil => contradiction
  | cons a c =>
    rw [← Option.some.inj pay]
    exact lt_of_not_ge (fun h => f (decide_eq_true h))

theorem Borders.patch (h : Borders x t.before) (form : Formed t.before) (k : KeyOK x t.fee)
    (d : Draw x b t.fee t.before t.kept t.rest t.read) : replaceable x t.before (t.cut x b) := by
  have first := first_crown k.2.2 k.2.1 b t.kept
  have l := h _ _ _ d.layout _ first le_rfl
  by_cases e : t.cut x b = t.kept
  · obtain ⟨W,w⟩ := l.image
    exact ⟨W,by rw [e,w];exact d.layout⟩
  obtain ⟨R,y,low⟩ := child_split t x
  rw [deleted e]
  apply h.replace form (R := R) (by rw [d.layout,List.append_assoc,List.cons_append,← y])
  intro c T eq p pay
  have z := low c T eq p pay
  subst R
  cases c with
  | nil => contradiction
  | cons a c =>
    rw [y] at l
    have g := l _ _ _ (here _ ([crown x b t.fee t.kept] ++ t.child x) (a::c) T)
    obtain ⟨q,F⟩ := a
    have r : q = p := Option.some.inj pay
    exact (g _ _ List.mem_cons_self).elim (fun m => r ▸ m) (fun m => (z.not_ge (m.trans_eq r)).elim)

end R5Z.HistStart
