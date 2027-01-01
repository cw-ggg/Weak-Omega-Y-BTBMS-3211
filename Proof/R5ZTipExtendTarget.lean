import R5ZTipExtendLow

namespace R5ZTipExtend
open R5Z.Cantor R5Z.Cantor.Queries
open R5ZTipStruct (Tip Packet Grade collect tails fresh_le)
open R5ZTipOrder
open R5ZTipCompress (book old_valid old_lookup old_len Link Shape Entry demand)
variable {X : Type} [LinearOrder X] {C : Codec X} {N : Names X} {hs : List ℕ} {m : ℕ}
  {x y z : X}

/-- 纯尾的低名册正是原 tag 列，因此重装不改变尾值。 -/
theorem tail_link (c : C.Ready N) (e : Link C N m hs (.tail x) y) : x = y := by
  obtain ⟨_,⟨a,n⟩,v,g⟩ := e
  obtain ⟨p,rfl⟩ := n _ (List.mem_singleton_self _)
  cases a with
  | tail b =>
    have o := old_valid c m hs
    have t := g _ le_rfl
    rw [Codec.writeLayer,R5Z.ChargeLabel.write_exact le_rfl] at t
    refine Option.some.inj (Eq.trans (Eq.symm (c.toCorrect.build_tag ?_)) t)
    unfold Codec.Encoded
    rw [v.written,R5Z.ChargeLabel.promote,R5Z.ChargeLabel.sized]
    simp only [(Table.compressed o (c.read p).1 b).1.rebuild]
    exact (Across.change b).reverse.sub (fun _ _ h => (old_lookup.mp ((Table.lookup o.order).mp h)).2.symm)

variable [SizeOf X] {A : Book X} {F : Face X} {k : Grade} {as : List (Tip X)} {w : List (Packet X)}
set_option maxHeartbeats 1400000

theorem Frames.values (f : Frames A F) (h : F.Fin z)
    (b : demand A.C (A.side.F.values z) ≤ A.fuel) :
    Entry A.C A.N A.fuel (A.side.F.values z) := by
  have a := f.native _ h.1
  apply R5ZTipCompress.entry_budget a _ b
  have v : Tagged A.C (A.C.directory (A.side.F.values z)) := by rw [f.support,f.codec];exact h.2
  intro x i
  obtain ⟨_,rfl,l⟩ := (R5ZTipTails.batch_domain A.native.ready a).mpr v _ i
  rwa [A.N.read]

theorem Frames.output (f : Frames A F) (h : F.real z)
    (a : Entry A.C A.N A.fuel (A.side.F.values z)) (o : A.Ordered as)
    (cap : ∀ i, m+i ∈ A.code.headLeaves z → i < as.length)
    (e : A.code.expandTip m k z as = some (y,w)) : A.Image m as y w z := by
  have u := Book.sorted o
  obtain ⟨ts,l,b,c⟩ := R5ZTipCompress.links_in A.native.ready u a (m:=m)
    (fun i g => by rw [List.length_map];exact cap i g)
  obtain ⟨v,s,t⟩ := R5ZTipCompress.shape_exists c
  have r := (R5ZTipCompress.run_links A.native.ready u l b).2
  change R5ZTipCompress.expandTip A.C A.side.F A.cost A.fuel m k z as = _ at e
  simp [R5ZTipCompress.expandTip,r,R5ZTipCompress.shape_back s b u t] at e
  obtain ⟨rfl,rfl⟩ := e
  refine ⟨f.valid _ h,rfl,f.back _ h,fun _ i => o.1 (t i),?_,R5ZTipOrder.join s l⟩
  intro x i
  exact A.native.positive x (a.1 x i) (fun q => f.live _ h (q ▸ i))

theorem image_data (o : A.Ordered as) (a : A.Image m as y w z) {p : Packet X} (h : p ∈ w) :
    Low A.side p ∧ ∀ x ∈ p.walk (fun _ => []) (fun y => [y]), R5ZTipTails.Tail A.N x ∧
      ∀ i ∈ A.code.leaves x, i < m := by
  obtain ⟨_,_,_,g,_,d,v,_⟩ := Table.memberLeft a.actual h
  have j : Named.BookOrder A.C A.N (book A.C m (as.map A.cost)) :=
    ⟨A.native.ready.toCorrect,A.native.raw,old_valid A.native.ready _ _,Book.sorted o⟩
  refine ⟨low g (fun _ i => a.cover (List.mem_flatMap.mpr ⟨_,h,i⟩))
    ((j.ordered d).mpr (by rw [old_len];exact v)),?_⟩
  rw [plain_values g]
  intro x i
  obtain ⟨u,rfl⟩ := d.2 x i
  obtain ⟨k,b⟩ := (R5ZTipTails.bounded A.native.ready u m).mp (R5ZTipCompress.assigned_bound d.1 _ i)
  exact ⟨k,fresh_le.mp b⟩

theorem admitted (o : A.Ordered as) (a : A.Image m as y w z) (b : sizeOf w < A.fuel)
    (live : A.zero ∉ A.side.F.values z) : A.Admits m y w := by
  refine ⟨⟨b,a.cover,fun _ h => (image_data o a h).1,fun _ h _ i => ((image_data o a h).2 _ i).1,?_,?_⟩,
    z,a.valid,a.frame,a.actual.length_eq.symm⟩
  · intro i h
    obtain ⟨p,j,r⟩ := List.mem_flatMap.mp h
    obtain ⟨_,_,_,g,_⟩ := Table.memberLeft a.actual j
    rw [g.data.2] at r
    obtain ⟨x,u,k⟩ := List.mem_flatMap.mp r
    exact ((image_data o a j).2 x (by rw [plain_values g];exact u)).2 i k
  intro h
  obtain ⟨x,j,_,g,k⟩ := Table.memberLeft a.actual h
  have l : (Named.tail A.zero : Named ℕ X) = _ :=
    (shape_same A.native.sound A.good (.tail _) g (by simp [Covered,Packet.walk])
      (by simp [Covered,Packet.walk])).2.mp rfl
  subst_vars
  exact live ((tail_link A.native.ready k).symm ▸ j)
end R5ZTipExtend
