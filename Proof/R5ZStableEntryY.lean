import R5ZStableEntryYRead
set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace R5ZStableEntryY
open R5Z R5Z.OY R5Z.Fee R5Z.Fee.Pieces R5Z.Failure R5Z.Outer R5Z.Failure.FeeStar
open R5Z.Letter.SupportY R5ZTreeY R5ZZoneYRun R5ZHeadWF R5ZStableY R5ZRaisedY
open OmegaY.Normalization Scale Table
open OmegaY.Expansion Dynamics
open R5Series.Figure.Affine (num)
variable {s : Expr} {i j x : ℕ} {w : Letter.Word}

theorem Root.owner (a : Root s x) {l : Addr} : Owner (code s) i x l ↔
    i = 2 ∧ l = publicRow ∧ 8 < num s.val x := by
  obtain ⟨d,h,p,_⟩ := a.peak
  rw [owner_iff,h]
  constructor
  · rintro ⟨u,g,v,k,rfl,_⟩
    obtain ⟨rfl,rfl⟩ := v.unique (last_paid a.direct p)
    change 0 < d at k
    exact ⟨rfl,rfl,by omega⟩
  rintro ⟨rfl,rfl,b⟩
  exact ⟨a.direct,_,last_paid a.direct p,show 0 < d by omega,rfl,rfl⟩

theorem Root.issued (a : Root s x) (u : Input s) : main (code s) x publicRow ≠ none ↔ 8 < num s.val x := by
  obtain ⟨d,h,p,_⟩ := a.peak
  rw [h]
  constructor
  · intro v
    obtain ⟨g,e⟩ := Option.ne_none_iff_exists'.mp v
    obtain ⟨⟨k,l,_⟩,_⟩ := main_some.mp e
    have b := Fee.relative u.first
    have y := (p.high k.1).1
    cases d with
    | zero =>
      have z := k.1
      change (code s) g 2 x at z
      rcases le_or_gt g secondRow with q|q
      · rcases b.low (code_order _) z q with rfl|rfl <;> exact (Nat.lt_irrefl 0 l).elim
      obtain ⟨n,rfl⟩ := at_level b (code_order _) z q
      have := level_mono.le_iff_le.mp y;change 0 < n at l;omega
    | succ => omega
  intro l
  obtain ⟨_,g,e,_⟩ := (a.owner (i:=2) (l:=publicRow)).mpr ⟨rfl,rfl,by omega⟩
  rw [e];exact Option.some_ne_none _

def lastPublic (w : Letter.Word) (x : ℕ) :=
  biggest w x publicRow && (symbol w x).any fun t => decide ((ofLex t).2 = publicRow)

theorem last_iff : lastPublic s.val x = true ↔ ∃ m, LastPaid (code s) x m publicRow := by
  simp only [lastPublic,Bool.and_eq_true,biggest_iff,symbol_eq,List.any_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨h,t,v,e⟩
    have y := ((has _).mp v).bit
    rw [e] at y
    obtain ⟨m,g,b,l⟩ := lastPaid y
    obtain rfl := le_antisymm l (le_of_not_gt fun z => h ⟨m,g,z,b.paid.1⟩)
    exact ⟨_,b⟩
  rintro ⟨m,k⟩
  obtain ⟨t,v,_,l⟩ := cell_above k.paid.1
  exact ⟨fun ⟨_,_,a,z⟩ => a.not_ge (k.high z),t,v,le_antisymm (k.high ((has _).mp v).bit) l⟩

def omitRoot (w : Letter.Word) (x : ℕ) :=
  let y := fullHead w
  decide (8 < num y x ∧ ¬ outerPlus y x ∧ outerStop y x = ystop y x ∧ lastPublic y (x-1) ∧
    ∃ j ∈ roots w, 8 < num y j ∧ j < x-1 ∧ ystop y j = x)

def visibleRoots (w : Letter.Word) := (roots w).filter fun x => !(omitRoot w x)

theorem Root.spent (a : Root s x) : Spent (code s) (pricePlus (code s)) (priceStop (code s)) x ↔
    ¬ outerPlus s.val x ∧ outerStop s.val x = ystop s.val x := by
  have b := a.bounds
  rw [Spent,←a.kind,←a.cut,Inside,a.span.span];apply and_congr_right';omega

theorem Root.no_link (a : Root s x) (u : Input s) : ¬ ∃ i, Collected (code s) (priceStop (code s)) i x := by
  rintro ⟨i,m,g,k,p,_,o⟩
  obtain ⟨rfl,e,_⟩ := a.owner.mp o
  rcases (Fee.relative u.first).early (code_order _) k.paid.1 (Table.lt k.paid.1) with rfl|rfl <;> exact Nat.lt_irrefl 0 p

theorem omit_iff (u : Input s) (e : s.val = fullHead w) (r : ∀ i, i ∈ roots w ↔ Root s i)
    (a : Root s x) : omitRoot w x = true ↔ Omitted (code s) (pricePlus (code s)) (priceStop (code s)) x := by
  have k := a.direct.1.left
  have y : x-1+1=x := by omega
  have m := (roots_spec u e).2
  simp only [omitRoot,←e,decide_eq_true_eq,last_iff,Omitted,a.spent,or_iff_left (a.no_link u),Borrow,Loan,y]
  constructor
  · rintro ⟨l,p,z,b,j,c,t,d,v⟩
    have q := (r j).mp c
    exact ⟨⟨p,z⟩,2,publicRow,b,rfl,⟨j,⟨q.direct,.inr ((q.span.span _).mpr ⟨d,by omega⟩)⟩,
      (q.issued u).mpr t,d.ne,by rw [Inside,q.span.span];omega⟩,a.owner.mpr ⟨rfl,rfl,l⟩⟩
  rintro ⟨⟨p,z⟩,i,g,b,_,⟨j,⟨d,c⟩,t,ne,n⟩,o⟩
  obtain ⟨rfl,rfl,l⟩ := a.owner.mp o
  have v := (m j).mpr d
  have q := (r j).mp v
  have h := (q.span.span _).mp (c.resolve_left ne)
  rw [Inside,q.span.span] at n
  exact ⟨l,p,z,b,j,v,(q.issued u).mp t,h.1,by omega⟩

theorem Root.skip (a : Root s x) : Skipped (code s) 2 (pricePlus (code s)) (priceStop (code s)) x ↔
    Omitted (code s) (pricePlus (code s)) (priceStop (code s)) x := by
  refine ⟨?_,fun v => ⟨x,a.direct.1.left,.inl rfl,v⟩⟩
  rintro ⟨j,t,rfl|h,v⟩
  · exact v
  exact (t.not_ge (a.direct.2 h)).elim

/-- 补入锚后，第一列始终保留。其后逐棵过滤整树省略。 -/
theorem first_layer (f : yFace.Fin w) (h : stable w = true) :
    ∃ s : Expr, s.val = fullHead w ∧ Input s ∧ Local (code s) 2 ∧
      (visibleRoots w).head? = some 3 ∧ (visibleRoots w).Pairwise (· < ·) ∧
      ∀ x, x ∈ visibleRoots w ↔ Root s x ∧
        ¬ Skipped (code s) 2 (pricePlus (code s)) (priceStop (code s)) x := by
  obtain ⟨s,e,_,u,t,_,a,k,z,r⟩ := readY f h
  have g : ¬ Omitted (code s) (pricePlus (code s)) (priceStop (code s)) 3 :=
    fun v => (v.2.resolve_right (a.no_link u)) |> no_first_loan (q:=2) a.direct.1
  refine ⟨s,e,u,t,?_,z.filter _,fun x => ?_⟩
  · have q := mt (omit_iff u e r a).mp g
    obtain ⟨l,m⟩ := List.head?_eq_some_iff.mp k
    simp [visibleRoots,m,Bool.eq_false_iff.mpr q]
  rw [visibleRoots,List.mem_filter,r]
  apply and_congr_right
  intro v
  rw [Bool.not_eq_true',Bool.eq_false_iff,v.skip,←omit_iff u e r v]

end R5ZStableEntryY
