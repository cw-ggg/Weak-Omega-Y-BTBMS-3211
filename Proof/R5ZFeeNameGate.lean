import R5ZFeeBodyRank
/-! 去副列根后，查名只需检验本父界、次行和旧号自身公用性。 -/
set_option autoImplicit false
set_option maxHeartbeats 2300000
namespace R5Z.Fee.Pieces
open Classical OY OmegaY.Normalization.Scale Table Failure Failure.FeeStar Outer
noncomputable section
variable {A : Table} {x y i u v m f n : ℕ} {g h H : Addr}

theorem body_ground (p : Issuer A f m h) (a : RootRange A (mirror f m h) u v)
    (l : u < i) (r : i < v) : A ground m i := by
  obtain ⟨_,t,_⟩ := (mirror_iff p).mp a.starts
  have k := t.endAt.paid.1
  have e := ground_le (Table.valid k)
  have y := Table.lower k ((Table.localize (g:=ground) k (Nat.zero_le m) e).mpr (Table.root t.lowChild.bit)) e
  obtain ⟨_,b⟩ := (a.span _).mpr ⟨l,r⟩
  exact Table.trans y b (ground_le (Table.valid b))

theorem body_parent (s : Anchors A) (o : A.Ordered) (k : A ground m (u+1)) :
    i ∈ bodyNames A m u ↔ i ≤ m ∧ A secondRow i (u+1) ∧ (publicAt A i ∨ i = m) := by
  rw [bodyNames,List.mem_filter,List.mem_append,List.mem_singleton,decide_eq_true_eq]
  constructor
  · rintro ⟨a|rfl,y⟩
    · exact ⟨(path_mem.mp a).1.le,y,.inl (public_in_path a)⟩
    exact ⟨le_rfl,y,.inr rfl⟩
  rintro ⟨l,b,h⟩
  rcases l.eq_or_lt with rfl|l
  · exact ⟨.inr rfl,b⟩
  exact ⟨.inl (path_mem.mpr ⟨l,(h.resolve_right l.ne).imp_right (fun a => ⟨a,s.ground_chain o b k l⟩)⟩),b⟩

theorem extended_path (A : Table) (m : ℕ) : (pathOf A m ++ [m]).Pairwise (· < ·) :=
  List.pairwise_append.mpr ⟨path_sorted _ _,by simp,fun _ a _ y => by
    obtain rfl := List.mem_singleton.mp y;exact (path_mem.mp a).1⟩

theorem extended_index (k : i ∈ pathOf A m ++ [m]) : unrank A m ((pathOf A m ++ [m]).idxOf i) = i := by
  rcases List.mem_append.mp k with a|a
  · rw [name_drop_last a,unrank_index a]
  have t := List.mem_singleton.mp a;subst i
  have e := (extended_path A m).nodup.idxOf_getElem (pathOf A m).length (by simp)
  rw [List.getElem_append_right le_rfl] at e;simp only [Nat.sub_self,List.getElem_cons_zero] at e
  rw [e];exact unrank_end _ _

def bodyNumber (A : Table) (m u v : ℕ) := if u+1 < v ∧ A secondRow 2 (u+1) then
  (bodyNames A m u).getLast?.map (fun i => 2*i + if A publicRow 2 (u+1) then 1 else 0) else none

theorem expand_body (A : Table) (m u v : ℕ) : (bodyTag A m u v).map (rankTag (unrank A m)) = bodyNumber A m u v := by
  rw [bodyTag,bodyNumber];split
  · cases e : (bodyNames A m u).getLast? with
    | none => rfl
    | some i =>
      obtain ⟨L,k⟩ := List.getLast?_eq_some_iff.mp e
      have w := (List.mem_filter.mp (show i ∈ bodyNames A m u by rw [k];simp)).1
      have y := extended_index w
      rw [Option.map_some,Option.map_some,Option.map_some,Option.some.injEq,rankTag]
      generalize (pathOf A m ++ [m]).idxOf i = n at y ⊢
      rw [show (2*n + if A publicRow 2 (u+1) then 1 else 0) / 2 = n by split <;> omega,y]
      split <;> omega
  rfl
end
end R5Z.Fee.Pieces
