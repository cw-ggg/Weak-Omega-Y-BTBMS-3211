import R5ZFeeActive
/-! §7.1 第一副列根的首后裔，按发出者的次行名表取最后实付 B 的旧父。 -/
set_option autoImplicit false
set_option maxHeartbeats 2300000
namespace R5Z.Fee.Pieces
open Classical OY OmegaY.Normalization.Scale Table Failure Failure.FeeStar
noncomputable section
variable {A : Table} {r i j k m x q d : ℕ} {H h g : Addr}
    {γ β ν : Type} {a : Heavy γ β ν} {s : Material γ β ν}

def firstList (A : Table) (r : ℕ) (H : Addr) :=
  (pathOf A r ++ [r]).filter (fun i => decide (A ground (r+1) (r+2) ∧
    A (initial H r) r (r+2) ∧ A ground (r+2) (r+3) ∧ A secondRow i (r+3)))

theorem firstList_sorted (A : Table) (r : ℕ) (H : Addr) : (firstList A r H).Pairwise (· < ·) := by
  have o : (pathOf A r ++ [r]).Pairwise (· < ·) := List.pairwise_append.mpr
    ⟨path_sorted _ _,by simp,fun _ y _ k => by obtain rfl := List.mem_singleton.mp k;exact (path_mem.mp y).1⟩
  exact o.filter _

theorem firstList_mem (a0 : Anchors A) (o : A.Ordered) (z : A publicRow 2 r)
    (p : LastPaid A r m H) (t : 0 < H.deg) (u : Quiet A r r ground (initial H r)) :
    i ∈ firstList A r H ↔ 2 ≤ i ∧ witness A r H i := by
  rw [firstList,List.mem_filter,List.mem_append,List.mem_singleton,decide_eq_true_eq]
  constructor
  · rintro ⟨y,v,b,c,w⟩
    have l : 2 ≤ i := y.elim (fun k => ((a0.path_iff o z).mp k).1)
      (fun e => (Table.lt z).le.trans_eq e.symm)
    exact ⟨l,v,b,c,secondRow,first_lt,w⟩
  rintro ⟨l,v,b,c,h,g,w⟩
  have lt := lt_of_not_ge fun a => g.not_ge (u.silent v b c a w)
  have e := (ground_gap p.paid.1 t).trans (start_lt H r)
  have p0 := Table.trans a0.first.bit (Table.trans a0.second.bit z public_lt.le) first_lt.le
  have low := Table.trans (Table.lower b (Loc.of_bit p0) e.le) c
  obtain ⟨_,y,m⟩ := on_entry a0 o z low w l lt g
  exact ⟨.inl m,v,b,c,y⟩

theorem firstList_last (a0 : Anchors A) (o : A.Ordered) (z : A publicRow 2 r)
    (p : LastPaid A r m H) (t : 0 < H.deg) (u : Quiet A r r ground (initial H r))
    (v : (firstList A r H).getLast? = some i) :
    Pays (col A (r+3)) secondRow i ∧ i ∈ pathOf A r := by
  obtain ⟨L,e⟩ := List.getLast?_eq_some_iff.mp v
  have a : i ∈ firstList A r H := by rw [e];simp
  obtain ⟨b,y⟩ := List.mem_filter.mp a
  obtain ⟨l,g,h,d⟩ := of_decide_eq_true y
  have f : i < r := lt_of_not_ge fun a => first_lt.not_ge (u.silent l g h a d)
  refine ⟨⟨d,?_⟩,(List.mem_append.mp b).resolve_right (by simp [f.ne])⟩
  intro j k
  by_contra! i0
  have m := ((firstList_mem a0 o z p t u).mp a).1
  have w := (firstList_mem a0 o z p t u).mpr ⟨m.trans i0.le,l,g,h,secondRow,first_lt,k⟩
  have order := firstList_sorted A r H
  rw [e] at order w
  exact i0.asymm ((List.pairwise_append.mp order).2.2 j
    ((List.mem_append.mp w).resolve_right (by simp [i0.ne'])) i List.mem_cons_self)

/-- `ychild` 在物理外号上写出的首头，先保留 D/S 的末位。 -/
def firstTag (A : Table) (r : ℕ) (H : Addr) :=
  (firstList A r H).getLast?.map (fun i => 2*i + if A publicRow 2 (r+3) then 1 else 0)

def FirstTag (A : Table) (r : ℕ) (H : Addr) (s : Material γ β ν) :=
  (ofLex s).1.head?.map label = firstTag A r H

theorem FirstTag.late (k : FirstTag A r H s) (a0 : Anchors A) (o : A.Ordered)
    (z : A publicRow 2 r) (p : LastPaid A r m H) (t : 0 < H.deg)
    (u : Quiet A r r ground (initial H r)) (l : 2 ≤ q) :
    Late q s ↔ ∃ i, q ≤ i ∧ witness A r H i := by
  rw [FirstTag,firstTag] at k
  have eq : Late q s ↔ ∃ i, (firstList A r H).getLast? = some i ∧ q ≤ i := by
    cases e : (ofLex s).1 <;> cases b : (firstList A r H).getLast? <;>
      simp only [e,List.head?_nil,List.head?_cons,b,Option.map_some,Option.map_none,Option.some.injEq] at k
    · simp [Late,e]
    · contradiction
    · contradiction
    next a L i =>
      simp only [Late,e,List.cons.injEq,Option.some.injEq]
      constructor
      · rintro ⟨_,_,⟨rfl,rfl⟩,w⟩
        change 2*q ≤ label a at w
        refine ⟨i,rfl,?_⟩;split at k <;> omega
      rintro ⟨_,rfl,w⟩
      refine ⟨a,L,⟨rfl,rfl⟩,?_⟩
      change 2*q ≤ label a
      split at k <;> omega
  rw [eq]
  constructor
  · rintro ⟨i,w,e⟩
    obtain ⟨L,b⟩ := List.getLast?_eq_some_iff.mp w
    exact ⟨i,e,((firstList_mem a0 o z p t u).mp (by rw [b];simp)).2⟩
  rintro ⟨i,w,e⟩
  have b := (firstList_mem a0 o z p t u).mpr ⟨l.trans w,e⟩
  refine ⟨_,List.getLast?_eq_some_getLast (List.ne_nil_of_mem b),w.trans ?_⟩
  have order : (firstList A r H).Pairwise (· ≤ ·) :=
    (firstList_sorted A r H).imp (fun v => v.le)
  exact order.rel_getLast b
end
end R5Z.Fee.Pieces
