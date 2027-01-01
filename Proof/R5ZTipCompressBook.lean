import R5ZTipCompressAtoms

namespace R5ZTipCompress
open R5Z.Cantor R5Z.Cantor.Named
open R5Z.ChargeLabel (Layer Valid budget oldLeaves)
variable {X K : Type} {C : Codec X} {N : Names X} {m n : ℕ}
  {hs : List K} {t : Named K X} {u : Layer} {x : X}

def book (C : Codec X) (m : ℕ) (hs : List K) : Books K X :=
  ⟨hs,(List.range m).map C.tag⟩

theorem old_len (C : Codec X) (m : ℕ) (hs : List K) : (book C m hs).old.length = m := by
  simp [book]

theorem old_lookup {i : ℕ} : (book C m hs).old[i]? = some x ↔ i < m ∧ C.tag i = x := by
  simp only [book,List.getElem?_map,Option.map_eq_some_iff]
  constructor
  · rintro ⟨a,e,h⟩
    have b := (List.getElem?_eq_some_iff.mp e).choose
    rw [List.length_range] at b
    rw [List.getElem?_range b] at e
    exact ⟨b,Option.some.inj e ▸ h⟩
  exact fun ⟨l,h⟩ => ⟨i,List.getElem?_range l,h⟩

def indices [LinearOrder X] (C : Codec X) (xs : List X) := (C.directory xs).filterMap C.index

def Bounded (C : Codec X) (m : ℕ) (x : X) :=
  ∀ y ∈ leaves (C.read x).term, ∃ i < m, C.tag i = y

variable [LinearOrder X] [LinearOrder K]

omit [LinearOrder K] in
theorem old_valid (p : C.Ready N) (m : ℕ) (hs : List K) : Table.Valid N.score (book C m hs).old := by
  constructor
  · exact List.pairwise_map.mpr (List.pairwise_lt_range.imp (fun h => p.tag_order h))
  · intro y h
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
    rw [p.tag,Small.epsilon]
  intro x a y b
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp a
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp b
  rw [p.tag,p.tag,Small.increase.lt_iff_lt,p.tag_order.lt_iff_lt]

theorem assignable (a : t.heads ⊆ hs) (b : ∀ x ∈ t.values, Bounded C m x)
    (o : hs.Pairwise (· < ·)) : ∃ u, Assigned C (book C m hs) t u := by
  induction t with
  | tail x =>
    obtain ⟨v,e⟩ := Table.accepts_iff (w:=(book C m hs).old) (s:=C.read x) |>.mpr (by
      intro y k
      obtain ⟨i,l,g⟩ := b x (List.mem_singleton_self _) _ k
      exact List.mem_map.mpr ⟨i,List.mem_range.mpr l,g⟩)
    exact ⟨_,.tail e⟩
  | node h s t l r =>
    change h :: (s.heads ++ t.heads) ⊆ _ at a
    change ∀ x ∈ s.values ++ t.values, _ at b
    rw [List.cons_subset,List.append_subset] at a
    rw [List.forall_mem_append] at b
    obtain ⟨_,u⟩ := l a.2.1 b.1
    obtain ⟨_,v⟩ := r a.2.2 b.2
    exact ⟨_,.node ((Table.lookup o).mpr (List.getElem?_idxOf a.1)) u v⟩

theorem unassignable (p : C.Ready N) (o : hs.Pairwise (· < ·)) (v : Valid m u)
    (cap : ∀ j ∈ R5Z.Charge.trace u, j < hs.length) :
    ∃ t, Matched C N (book C m hs) t u ∧ t.height ≤ budget u ∧ t.heads ⊆ hs := by
  have d := old_valid p m hs
  induction v with
  | @low l a b =>
    obtain ⟨z,e⟩ := (Table.expand_iff (w:=(book C m hs).old) (t:=R5Z.ChargeLabel.sized (number l))).mpr
      (fun i h => by rw [old_len];exact b i h)
    have reg := (Across.change e).lawful d.back a
    obtain ⟨y,f,_⟩ := p.write z reg
    have q : (C.read (N.raw y)).term = z.term := by rw [← f,p.toCorrect.fixed_write reg]
    obtain ⟨t,g,h⟩ := (Table.roundtrip d.order (C.read (N.raw y)) (R5Z.ChargeLabel.sized (number l))).mpr
      ⟨_,e,q.symm⟩
    change t.term = number l at h
    have zt := Assigned.tail (C:=C) (w:=book C m hs) g
    rw [h,parts_number] at zt
    refine ⟨_,⟨zt,?_⟩,by rw [budget]; exact depth_pos _,List.nil_subset _⟩
    intro x k
    obtain rfl := List.mem_singleton.mp k
    exact ⟨_,rfl⟩
  | @tree i a b _ _ _ _ l r =>
    change ∀ j ∈ i :: (R5Z.Charge.trace a ++ R5Z.Charge.trace b), _ at cap
    rw [List.forall_mem_cons,List.forall_mem_append] at cap
    obtain ⟨s,⟨e,g⟩,u,k⟩ := l cap.2.1
    obtain ⟨t,⟨f,h⟩,v,w⟩ := r cap.2.2
    refine ⟨.node hs[i] s t,⟨.node ((Table.lookup o).mpr (List.getElem?_eq_getElem cap.1)) e f,?_⟩,
      by rw [budget];exact Nat.succ_le_succ (max_le_max u v),?_⟩
    · exact fun x h' => (List.mem_append.mp h').elim (g x) (h x)
    exact List.cons_subset.mpr ⟨List.getElem_mem _,List.append_subset.mpr ⟨k,w⟩⟩
end R5ZTipCompress
