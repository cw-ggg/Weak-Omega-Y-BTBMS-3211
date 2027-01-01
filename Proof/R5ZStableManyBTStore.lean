import R5ZStableManyBTRun
set_option maxHeartbeats 1800000
namespace R5ZStableManyBT
open R5Z BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History R5Z.HistRun
open R5Z.HistLocal R5Z.HistStart R5Z.HistPrefix R5Z.HistEntry R5ZStableCrownBT
variable {w x z i p q d j : ℕ} {A B P R T U S X Y : Stack} {a b c l : Column} {D E F G H J K V : Forest}
  {s Q : List Key} {t u : Patch} {M : Menu} {L : List Patch} {o : ColAddr}

/-- 后段的所有列和深层附件都取自实地址。 -/
def AtRows (E : Forest) (A : Stack) (b : Column) (D : Forest) : Prop :=
  ∀ B c F, Place (A.length+1) D B c F →
    ∃ y, StackAt E y (A ++ [b] ++ B) ∧ E.colAt y = some c

theorem AtRows.rows (path : Roads E) (real : AtRows E A b D) : Rows (A.length+1) D := by
  intro B c G v
  obtain ⟨y,u,g⟩ := real _ _ _ v
  have l := u.sound path.1 g (A ++ [b] ++ B).length (by simp)
  have n := sorted_row path.2.2.1 y
  rw [← u.equation g,List.length_append] at n
  rw [read_prefix (List.prefix_refl _),List.length_append] at l
  simp only [List.length_append,List.length_singleton] at l n
  exact ⟨l,n⟩

theorem AtRows.switch (path : Roads E) (h : PathB E) (real : AtRows E A b F) : HistRun.Switch A.length (A.length+1) F := by
  intro B c H v i q y lt u
  obtain ⟨r,t,g⟩ := real _ _ _ v
  have eq : priceRow (A.length+1+B.length) c = Phys.row E r := by
    rw [← t.equation g,List.length_append,List.length_append,List.length_singleton]
  rw [eq,parent_row] at y u
  have w := earlierAt path y u
  cases w with
  | refl => omega
  | @tail j _ back send =>
    obtain ⟨a,res,pay⟩ := (read_edge _ _ _ _ _).mp send
    have l := (ColAddr.resolve_lt res).trans_eq t.len.symm
    rw [← t.earlier res] at pay
    have d := giveEarlier path t l pay
    have up : IsUpward E r (i+1) j := by
      refine isUpward_iff_parents_D7.mpr ⟨mem_colAddrs_of_parents y,(List.getElem?_eq_some_iff.mp y).1,?_⟩
      intro z e;rw [u] at e;exact (Option.some.inj e) ▸ d
    have bound := h _ _ _ _ (query_pos y) up (by simp [cutStart,y];exact back) res
    rw [← t.earlier res] at bound
    rw [List.length_append,List.length_append,List.length_singleton] at l
    let n := j-(A.length+1)
    have l0 : n < B.length := by omega
    have e := List.getElem?_eq_getElem l0
    refine ⟨B.take n,B[n],B.drop (n+1),split_get e,?_⟩
    have k : PhysBT.read (A ++ [b] ++ B) j = priceRow (A.length+1+(B.take n).length) B[n] := by
      rw [PhysBT.read,List.getElem?_append_right (by simp;omega),List.length_append,List.length_singleton,e,
        List.length_take,min_eq_left l0.le,show A.length+1+n=j by omega];rfl
    rw [k,Phys.query,← eq] at pay bound
    exact ⟨pay,bound⟩

theorem AtRows.siblings (path : Roads E) (sib : SameFather E) (real : AtRows E A b F) :
    Siblings A.length F := by
  intro B c G v e a head
  have eq : (B ++ [c]).head? = some a := by
    rw [← unpack F] at v
    rcases v.cases' with ⟨R,u,_⟩|⟨R,d,U,q,H,W,u,_,_,rfl⟩
    · rw [u] at head;cases B <;> exact head
    rw [u] at head;cases R <;> exact head
  obtain ⟨y,h,g⟩ := real _ _ _ v
  cases B with
  | nil => obtain rfl := Option.some.inj eq;exact le_rfl
  | cons d B =>
    obtain rfl := Option.some.inj eq
    obtain ⟨r,z,f,n⟩ := native_visible (B := A ++ [b]) h rfl
    rw [List.length_append,List.length_singleton] at n z
    have len : y.num 0 = A.length+1+(d::B).length := by rw [← h.len,List.length_append,List.length_append,List.length_singleton]
    rw [← same_native g len,parent_row] at e
    obtain ⟨p,u,l⟩ := path.span e (by omega) z
    have k := early_row (o:=r) path.1 n
    rw [raw,f,Option.getD_some] at k
    have k0 := first_lt k ((first_parent _).mp (by rw [← same_native f n,parent_row];exact u))
    obtain rfl : p = A.length := by omega
    rw [← same_native g len,← same_native f n]
    exact sib _ _ _ e (by rw [n];exact z) u

theorem store_at (path : Roads E) (sib : SameFather E) (last : LastB E)
    (st : StackAt E o A) (get : E.colAt o = some b) : Store A b (Phys.body E o) := by
  have front : ∀ {P X : Stack} {a : Column} {F : Forest}, A ++ [b] ++ P = X ++ [a] →
      (Phys.body E o).cols = P ++ F.cols → Front X.length F := by
    intro P X a F eq layout
    have real : AtRows E X a F := by
      intro B c H v
      have len : X.length+1 = (A ++ [b]).length + P.length := by
        rw [← List.length_append,eq,List.length_append,List.length_singleton]
      rw [len] at v
      obtain ⟨K,q,_⟩ := in_segment (D:=Phys.body E o) (P:=P) (by rw [layout]) v
      obtain ⟨y,f,g,_⟩ := actual_place st get (List.prefix_refl _) q
      rw [← List.append_assoc,eq] at f
      exact ⟨y,f,g⟩
    intro c hd
    have rows := real.rows path
    exact limit_mono (limit rows (real.switch path (last.route path)) (leading rows (real.siblings path sib) hd))
      (le_max_right _ _)
  refine ⟨front (P:=[]) (a:=b) (X:=A) (by simp) rfl,?_⟩
  intro P c T e _
  exact front (P:=P ++ [c]) (a:=c) (X:=A ++ [b] ++ P) (by simp) (by rw [e,List.append_assoc];rfl)

end R5ZStableManyBT
