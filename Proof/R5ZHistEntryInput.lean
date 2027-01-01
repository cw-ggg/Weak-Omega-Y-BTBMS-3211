import R5ZHistEntryRoad
set_option autoImplicit false
namespace R5Z.HistEntry
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History R5Z.HistRun R5Z.HistLocal R5Z.HistStart R5Z.HistGrowth R5Z.HistPrefix R5Z.Phys.Protect R5Z.HistPending
variable {w x z n k i p q d : ℕ} {A B P R T U S : Stack} {a b c l : Column} {D E F G H J K V : Forest}
  {s Q : List Key} {g j : Port} {t : Patch} {M : Menu}

variable {o : ColAddr}

/-- 实路只取同层同胞的首列比较和所有实槽的顺序。 -/
def SameFather (E : Forest) : Prop := ∀ (y r : ColAddr) p,
  (parents E y)[0]? = some p → y.resolve 0 (r.num 0) = some r → (parents E r)[0]? = some p →
    tokens (Phys.row E y) ≤ tokens (Phys.row E r)

def Ordered (E : Forest) : Prop := ∀ y, Noninc (tokens (Phys.row E y))

/-- 条件 B 的紧邻分支。查完非空同父首段后的原父余串。 -/
def AfterFirst (E : Forest) : Prop := ∀ (y r : ColAddr) x a,
  E.colAt y = some a → y.num 0 = x+1 → y.resolve 0 x = some r → firstBill x a ≠ [] →
    tokens ((priceRow (x+1) a).drop (firstBill x a).length) ≤ tokens (rest (Phys.row E r) (firstBill x a))
theorem rankAt (sib : SameFather E) (st : StackAt E o A) (get : E.colAt o = some b) :
    Ranked (A.length+1) (Phys.body E o).cols := by
  intro P a R e x m B c U u k
  let T := P ++ [a] ++ B
  have v : Place (A ++ [b]).length (Phys.body E o) T c (PhysBT.body ((A ++ [b]).length+T.length) U) := by
    rw [← unpack (Phys.body E o),e,u,show P ++ a::(B ++ c::U) = T ++ c::U by simp [T]]
    exact here _ _ _ _
  obtain ⟨y,f,g,_⟩ := actual_place st get (List.prefix_refl _) v
  obtain ⟨r,r0,r1,r2⟩ := native_visible (B := A ++ [b] ++ P) (a := a) (R := B) f (by simp [T])
  have l : y.num 0 = A.length+1+P.length+1+B.length := by rw [← f.len];simp [T];omega
  simp only [List.length_append,List.length_singleton] at r2
  have p := (first_parent (A.length+1+P.length)).mpr m
  have q := (first_parent (A.length+1+P.length+1+B.length)).mpr k
  rw [← same_native r1 r2,parent_row] at p
  rw [← same_native g l,parent_row] at q
  rw [← same_native g l,← same_native r1 r2]
  exact sib _ _ _ q (by rw [r2];simpa only [List.length_append,List.length_singleton] using r0) p

theorem fitAt (path : Roads E) (sorted : Ordered E) (st : StackAt E o A) (get : E.colAt o = some b) :
    Fit (A.length+1) (Phys.body E o) := by
  refine ⟨Protect.native_body_formed path.2.1 _,?_⟩
  rw [show A.length+1=(A ++ [b]).length by simp]
  intro P c G v
  obtain ⟨y,u,g,_⟩ := actual_place st get (List.prefix_refl _) v
  have m := u.sound path.1 g (A ++ [b] ++ P).length (by simp)
  have n := sorted y
  rw [← u.equation g,List.length_append] at n
  rw [read_prefix (List.prefix_refl _),List.length_append] at m
  exact ⟨m,n⟩

theorem ceilingsAt (path : Roads E) (sorted : Ordered E) (after : AfterFirst E) (st : StackAt E o A) (get : E.colAt o = some b)
    (cap : Caps (A ++ [b]) (Phys.body E o).cols) : Ceilings (A ++ [b]) (Phys.body E o).cols := by
  intro P c T e pub
  have rows := fitAt path sorted st get
  rw [← unpack (Phys.body E o),e] at rows
  have r := (fit_cons.mp (fit_append.mp rows).2).2.2
  rw [← show (A ++ [b] ++ P).length = A.length+1+P.length by simp;omega] at r
  apply upper_of_checks (cap _ _ _ e pub) _ r pub
  intro i m a y eq
  obtain ⟨U,rfl⟩ := List.head?_eq_some_iff.mp y
  have sub : (Phys.body E o).cols <+: follow E o := List.takeWhile_prefix _
  obtain ⟨R,f⟩ := sub
  rw [e,List.append_assoc,List.cons_append,List.cons_append,← List.singleton_append,← List.append_assoc] at f
  obtain ⟨d,t,g,_⟩ := follow_place st get f.symm
  rw [← List.append_assoc] at t
  obtain ⟨y,r0,r1,r2⟩ := native_visible (B := A ++ [b] ++ P) (a := c) (R := []) t rfl
  have num : d.num 0 = (A ++ [b] ++ P).length+1 := by rw [← t.len,List.length_append,List.length_singleton]
  rw [← same_native r1 r2]
  refine after _ _ _ _ g num r0 ?_
  have l : i < (keys (priceRow (A ++ [b] ++ P).length c)).length := by rw [keys_length];exact (mark_spec m).1
  rw [eq];exact ((nil_le_list _).trans_lt (cutQuery_lt_succ _ l)).ne'

def InitialAt (A : Stack) (b : Column) (D : Forest) : Prop :=
  Start A b D ∧ Entrance A b D ∧ Ranked (A.length+1) D.cols ∧ Orderly (A.length+1) D ∧
    ∀ s ∈ menu A.length D, Exact (A ++ [b]) D s

theorem InitialAt.domain (h : InitialAt A b D) : Domain A b (Reach A b D) :=
  exactDomain h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2

theorem InitialAt.total (h : InitialAt A b D) : ∃ L, execute A b D = some L ∧ Finished A b D L :=
  HistRun.total h.1 h.domain .start

/-- 公用根的初始检查。低额同出口及标准性均未使用。 -/
theorem entry (path : Roads E) (sorted : Ordered E) (sib : SameFather E) (after : AfterFirst E)
    (st : StackAt E o A) (get : E.colAt o = some b) (pub : Public (A ++ [b]) A.length)
    (sealed : Sealed A (forest (b::(Phys.body E o).cols)))
    (cap : ActualCap A.length b (Phys.body E o)) (more : HistLocal.Caps (A ++ [b]) (Phys.body E o).cols)
    (shape : Nested (A.length+1) (Phys.body E o)) (inner : Interior (A.length+1) (Phys.body E o))
    (surface : ∀ s ∈ menu A.length (Phys.body E o), Surface E o s) :
    InitialAt A b (Phys.body E o) := by
  have f := fitAt path sorted st get
  have h := sorted o
  rw [← st.equation get] at h
  obtain ⟨slots,_,se⟩ := seal_cons.mp sealed
  rw [HistRun.unpack] at se
  have low : Local A (b::(Phys.body E o).cols) := by cases sealed with | node l _ => exact l
  have start : Start A b (Phys.body E o) :=
    ⟨⟨st.sound path.1 get,h,pub,slots⟩,⟨f,se,cap⟩,low,pay_iff.mpr (interior_limits f.2 inner)⟩
  exact ⟨start,⟨ceilingsAt path sorted after st get more,shape⟩,rankAt sib st get,path.order st get,
    fun _ m => actualExact st get start.host f (menu_ok m) (surface _ m)⟩
end R5Z.HistEntry
