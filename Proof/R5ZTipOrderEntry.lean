import R5ZTipOrderShift

namespace R5ZTipOrder
open R5ZTipStruct
open R5ZTipCompress (Entry unpack)
variable {X Z : Type} [LinearOrder X] [SizeOf X] [LinearOrder Z] [SizeOf Z]
  {A : Book X} {B : Book Z} {m : ℕ} {G : X → Z → Prop}
  {k : Grade} {h x : X} {z y : Z} {w : List (Packet X)} {v : List (Packet Z)}
  {as : List (Tip X)} {bs : List (Tip Z)}

/-- 只含本次单头调用的数据。目标名表的严格序由子调用证明。 -/
structure EntryAt (A : Book X) (B : Book Z) (G : X → Z → Prop) (m : ℕ)
    (x : X) (w : List (Packet X)) (y : Z) (v : List (Packet Z))
    (h : X) (as : List (Tip X)) (z : Z) (bs : List (Tip Z)) : Prop where
  src : A.Admits m x w
  pool : bs ⊆ B.pool
  names : ∀ i, i ∈ A.code.headLeaves h ↔ i ∈ B.code.headLeaves z
  values : Entry B.C B.N B.fuel (B.side.F.values z)
  back : B.side.F.install (B.side.F.body z) (B.side.F.values z) = some z
  dst : B.Ordered bs → B.Admits m y v
  natural : A.Ordered as → B.Ordered bs →
    ∀ l t, A.Ordered l → B.Ordered t → l.length = t.length → ∀ M ≥ m, ∀ π,
      Shift m M as bs l t π → ∀ h' z', A.Image M l x w h' → B.Image M t y v z' → G h' z'

theorem entry (a : EntryAt A B G m x w y v h as z bs)
    (e : A.code.compressTip m k x w = some (h,as))
    (f : B.code.expandTip m k z bs = some (y,v))
    {R : Tip X → Tip Z → Prop} (r : List.Forall₂ R as bs)
    (o : Preserves (tips A.side) (tips B.side) R) : Repaint A B G m x w y v as bs := by
  obtain ⟨_,atoms,p,t,_⟩ := Book.packed a.src k
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (p.read.symm.trans e))
  obtain ⟨l,s⟩ := List.forall₂_iff_get.mp r
  have b : B.Ordered bs := by
    refine ⟨a.pool,List.pairwise_iff_getElem.mpr ?_⟩
    intro i j ci cj ij
    have di : i < atoms.length := by omega
    have dj : j < atoms.length := by omega
    exact (o (s i di ci) (s j dj cj)).1.mp (List.pairwise_iff_getElem.mp t.2 i j di dj ij)
  have high : ∀ i, m ≤ i → (i ∈ B.code.headLeaves z ↔ i < m + bs.length) := by
    intro i j;rw [←a.names,p.high i j,l]
  obtain ⟨v',u⟩ := unpack (F:=B.side.F) (key:=B.cost) B.native.ready k a.values a.back (List.pairwise_map.mp (Book.sorted b)) high
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (u.write.symm.trans f))
  refine ⟨a.src,a.dst b,p.cover,u.cover,?_⟩
  intro xs ys i j n d M hM
  obtain ⟨π,g⟩ := shift t i d l hM
  exact a.natural t b xs ys i j n M hM π g
end R5ZTipOrder
