import R5ZFeeSubsidiary
/-! 严格记录的镜像恰为一次终止的同组副列，包含最后低位父检查。 -/
set_option autoImplicit false
set_option maxHeartbeats 2300000
namespace R5Z.Fee.Pieces
open OY OmegaY.Normalization.Scale Table Failure Failure.FeeStar Outer
noncomputable section
variable {A : Table} {x y i j m f : ℕ} {g h H P : Addr}

theorem mirror_iff (p : Issuer A f m h) : records A x = mirror f m h ↔
    ∃ g, Subsidiary A f m h x g ∧ g.deg = 1 := by
  have lt := p.direct.1.left
  constructor
  · intro y
    have a := (has (entry f ground)).mp (by rw [y];simp [mirror])
    have b := (has (entry m (raisedOne m h))).mp (by rw [y];simp [mirror])
    have e : ∀ ⦃g i⦄, A g i x → i ≤ f ∧ g ≤ raisedOne m h := by
      intro g i w
      obtain ⟨c,t,u,v⟩ := cell_above w
      rw [y] at t
      rcases List.mem_cons.mp t with rfl|z
      · exact ⟨u,v.trans ((ground_le (Table.valid (owner_low p.last.paid.1 p.positive).1)).trans
          (raised_spec p.last.paid.1 p.positive).2.2.1.le)⟩
      obtain rfl := List.mem_singleton.mp z
      exact ⟨u.trans lt.le,v⟩
    have z := raised_spec p.last.paid.1 p.positive
    have n : 0 < (raisedOne m h).deg := by rw [z.2.1];decide
    refine ⟨_,⟨⟨⟨_,a.bit⟩,fun ⦃_⦄ v => (e v.choose_spec).1⟩,⟨a.bit,fun ⦃_⦄ v => a.top v⟩,
      ⟨⟨b.bit,?_⟩,fun ⦃_ _⦄ v => (e v).2⟩,n,?_⟩,z.2.1⟩
    · exact fun ⦃_⦄ v => le_of_not_gt fun l => lt_irrefl _ (b.later l v)
    exact (base_interval p.last.paid.1 p.positive z.1 z.2.2.1 z.2.2.2).1
  rintro ⟨g,k,t⟩
  rw [p.sub_record k,mirror,same_base p.last.paid.1 p.positive k.endAt.paid.1 k.positive k.group.symm,
    at_one k.endAt.paid.1 t]

def programSub (A : Table) (f m : ℕ) (h : Addr) (x : ℕ) (g : Addr) := Direct A f x ∧
    LastPaid A x m g ∧ 0 < g.deg ∧ SlotMax A x f ground ∧ low g m = low h m ∧
    ∃ a, LastLow A x m a

theorem sub_iff (s : Anchors A) (o : A.Ordered) (p : Issuer A f m h) :
    programSub A f m h x g ↔ Subsidiary A f m h x g := by
  refine ⟨fun ⟨a,b,c,d,e,_⟩ => ⟨a,d,b,c,e⟩,fun y => ?_⟩
  exact ⟨y.direct,y.endAt,y.positive,y.lowChild,y.group,_,p.lastLow s o y.direct y.lowChild y.endAt y.positive⟩

theorem one_sub (s : Anchors A) (o : A.Ordered) (p : Issuer A f m h) :
    records A x = mirror f m h ↔ ∃ g, programSub A f m h x g ∧ g.deg = 1 := by
  rw [mirror_iff p];exact exists_congr fun _ => and_congr_left' (sub_iff s o p).symm

theorem large_iff (s : Anchors A) (o : A.Ordered) (p : Issuer A f m h) :
    largeLeaf A f m h ↔ ¬ A.BelowCol (f+1) (f+2) ∧ ∃ g, programSub A f m h (f+1) g ∧ 1 < g.deg := by
  constructor
  · rintro ⟨k,u,g,b,c,d,e⟩
    have t : 0 < g.deg := by omega
    have j := p.last_parent k b ((ground_le (Table.valid b.bit)).lt_of_ne (by
      intro a;rw [← a] at t;exact Nat.lt_irrefl _ t))
    exact ⟨u,g,(sub_iff s o p).mpr ⟨⟨⟨_,k.bit⟩,fun ⦃_⦄ y => Nat.lt_succ_iff.mp y.left⟩,k,
      ⟨j.paid,fun ⦃_ _⦄ v => le_of_not_gt fun t => e ⟨_,_,t,v⟩⟩,t,c⟩,d⟩
  rintro ⟨b,g,u,l⟩
  have k := (sub_iff s o p).mp u
  refine ⟨k.lowChild,b,g,⟨k.endAt.paid.1,fun ⦃_⦄ y => k.endAt.high y⟩,k.group,l,?_⟩
  rintro ⟨_,_,t,v⟩;exact t.not_ge (k.endAt.high v)
end
end R5Z.Fee.Pieces
