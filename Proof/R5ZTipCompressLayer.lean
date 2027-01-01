import R5ZTipCompressBook

namespace R5ZTipCompress
open R5Z.Cantor R5Z.Cantor.Named
open R5Z.ChargeLabel (Layer Valid budget oldLeaves)
variable {X K : Type} [LinearOrder X] [LinearOrder K]
  {C : Codec X} {N : Names X} {m n : ℕ} {hs : List K} {t : Named K X} {x : X}
  {ts : List (Named K X)} {xs : List X}

def Link (C : Codec X) (N : Names X) (m : ℕ) (hs : List K) (t : Named K X) (x : X) :=
  ∃ u, Matched C N (book C m hs) t u ∧ Valid m u ∧
    ∀ i, budget u ≤ i → C.writeLayer m i u = some x

theorem link_out (p : C.Ready N) (q : RawOrder N) (o : hs.Pairwise (· < ·))
    (a : t.heads ⊆ hs) (b : ∀ x ∈ t.values, Bounded C m x)
    (d : Codec.Native N t.values) (r : Ordered t) :
    ∃ x, Link C N m hs t x ∧ (∃ y : N.point, N.raw y = x) ∧ N.score x < Small.limit := by
  obtain ⟨u,e⟩ := assignable a b o
  have z : BookOrder C N (book C m hs) := ⟨p.toCorrect,q,old_valid p _ _,o⟩
  have v := (z.ordered ⟨e,d⟩).mp r
  rw [old_len] at v
  obtain ⟨y,_,_,l,k⟩ := p.toCorrect.place v le_rfl
  refine ⟨_,⟨u,⟨e,d⟩,v,?_⟩,⟨y,rfl⟩,by rwa [N.read]⟩
  intro i h
  rw [Codec.writeLayer,R5Z.ChargeLabel.write_exact h,p.toCorrect.build_tag k]

theorem assigned_bound {u : Layer} (g : Assigned C (book C m hs) t u) :
    ∀ z ∈ t.values, Bounded C m z := by
  induction g with
  | tail f =>
    intro z q
    obtain rfl := List.mem_singleton.mp q
    intro y k
    simpa [book] using Table.accepts_iff.mp ⟨_,f⟩ y k
  | node _ _ _ i k => exact List.forall_mem_append.mpr ⟨i,k⟩

theorem link_indices (p : C.Ready N) (o : hs.Pairwise (· < ·)) (e : Link C N m hs t x)
    (j : ℕ) : j ∈ indices C [x] ↔
      (j < m ∧ j ∈ t.values.flatMap (fun z => indices C [z])) ∨
      ∃ i, j = m+i ∧ ∃ a ∈ t.heads, hs[i]? = some a := by
  obtain ⟨u,h,v,r⟩ := e
  have inside (z : X) (j : ℕ) : j ∈ indices C [z] ↔ ∃ y ∈ leaves (C.read z).term, C.index y = some j := by
    simp [indices,Codec.directory,Table.inside]
  have spec (y : X) := p.toCorrect.layer_member v le_rfl (r _ le_rfl) y
  have low := h.1.low p.toCorrect (old_valid p m hs) h.2 j
  have high := h.1.high o
  rw [inside,List.mem_flatMap]
  constructor
  · rintro ⟨y,w,z⟩
    obtain ⟨i,g,_,f⟩ := (spec y).mp w
    obtain rfl := Option.some.inj (z.symm.trans f)
    rcases g with g|⟨k,g,b⟩
    · obtain ⟨s,l,a,c,d⟩ := low.mp g
      obtain ⟨k,rfl⟩ := old_lookup.mp d
      exact .inl ⟨k,s,l,(inside _ _).mpr ⟨_,c,p.index _⟩⟩
    exact .inr ⟨k,b,(high k).mp g⟩
  rintro (⟨l,s,b,e⟩|⟨k,rfl,a⟩)
  · obtain ⟨y,c,d⟩ := (inside _ _).mp e
    have tag : C.tag j = y := by
      have val := assigned_bound h.1
      obtain ⟨i,_,rfl⟩ := val s b y c
      rw [p.index] at d
      rw [Option.some.inj d]
    exact ⟨_,(spec y).mpr ⟨j,.inl (low.mpr ⟨s,b,y,c,old_lookup.mpr ⟨l,tag⟩⟩),tag.symm,d⟩,d⟩
  exact ⟨_,(spec _).mpr ⟨_,.inr ⟨k,(high k).mpr a,rfl⟩,rfl,p.index _⟩,p.index _⟩

theorem link_in (p : C.Ready N) (o : hs.Pairwise (· < ·)) (a : N.point)
    (l : N.rank a < Small.limit)
    (cap : ∀ i, m+i ∈ indices C [N.raw a] → i < hs.length) :
    ∃ t, Link C N m hs t (N.raw a) ∧ t.height ≤ (C.read (N.raw a)).budget + 1 ∧ t.heads ⊆ hs := by
  obtain ⟨u,e,v,_,k,g⟩ := p.toCorrect.layer l m
  obtain ⟨s,b,d,c,_⟩ := p.toCorrect.integer l
  have h : s.budget = (C.read (N.raw a)).budget := by
    unfold Codec.labels changeNames at b
    split at b <;> cases b
    rfl
  have y : R5Z.ChargeLabel.read m s = u := by
    rw [Codec.readLayer,b,Option.map_some] at e; exact Option.some.inj e
  have bound : budget u ≤ (C.read (N.raw a)).budget + 1 := by
    rw [← y,← h]; exact R5Z.ChargeLabel.read_budget c (.inl s.bound)
  have z : ∀ j ∈ R5Z.Charge.trace u, j < hs.length := by
    intro j w
    apply cap j
    have q := (p.toCorrect.exact k (C.tag (m+j))).mpr ⟨_,(v.high _).mpr w,rfl,p.index _⟩
    exact List.mem_filterMap.mpr ⟨_,Table.inside.mpr ⟨_,by simp,q⟩,p.index _⟩
  obtain ⟨t,r,i,j⟩ := unassignable p o v z
  exact ⟨t,⟨_,r,v,g⟩,i.trans bound,j⟩
end R5ZTipCompress
