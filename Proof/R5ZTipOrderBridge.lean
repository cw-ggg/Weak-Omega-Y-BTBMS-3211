import R5ZTipOrderJoint

namespace R5ZTipOrder
open R5ZTipStruct (Tip Grade Packet collect Packed)
open R5ZTipCompress (codec)
open R5Z.Cantor (Codec Names)
variable {X Z : Type} [LinearOrder X] [SizeOf X] [LinearOrder Z] [SizeOf Z]

/-- 单侧一批材料的实际顺序域。 -/
structure Book (X : Type) [LinearOrder X] [SizeOf X] where
  side : Side X
  C : Codec X
  N : Names X
  zero : X
  native : Native side C N zero
  pool : List (Tip X)
  good : All (Valid side).tip pool
  fuel : ℕ

namespace Book
variable (A : Book X)
noncomputable def cost := key A.side A.pool
noncomputable def code := codec A.C A.side.F A.cost A.fuel

def Admits (m : ℕ) (b : X) (w : List (Packet X)) :=
  Source A.side A.C A.N A.pool A.zero A.fuel m w ∧ Fits A.side b w.length

def Image (m : ℕ) (l : List (Tip X)) (b : X) (w : List (Packet X)) (h : X) :=
  Painted A.side A.C A.N A.pool m (l.map A.cost) b w h

def Ordered (l : List (Tip X)) := l ⊆ A.pool ∧ l.Pairwise (tips A.side)

variable {A} {l : List (Tip X)} {m : ℕ} {b c x y : X} {w v : List (Packet X)}
theorem sorted (o : A.Ordered l) : (l.map A.cost).Pairwise (· < ·) :=
  List.pairwise_map.mpr (((localOrder A.native.sound A.good).order o.1).mpr
    (o.2.imp (fun r => (lt_iff A.side).mpr r)))

theorem image (o : A.Ordered l) (a : A.Admits m b w) (s : collect w ⊆ l) :
    ∃ h, A.Image m l b w h := by
  obtain ⟨h,q,_⟩ := paint A.native A.good a.1 a.2 (sorted o) (List.map_subset _ s)
  exact ⟨h,q⟩

theorem image_same (o : A.Ordered l) (a : A.Image m l b w x) (j : A.Image m l c v y) :
    Same (fun i f : X × List (Packet X) => Even A.side (packets A.side) i.1 f.1 i.2 f.2)
      (· < ·) (b,w) (c,v) x y := painted_same A.native A.good (sorted o) a j

theorem packed (d : A.Admits m b w) (j : Grade) :
    ∃ h atoms, Packed A.code m j b w h atoms ∧ A.Ordered atoms ∧ A.Image m atoms b w h ∧
      Codec.Native A.N (A.side.F.values h) ∧
      (∀ x ∈ A.side.F.values h, A.N.score x < R5Z.Cantor.Small.limit) ∧ A.zero ∉ A.side.F.values h := by
  obtain ⟨h,atoms,p,o,t,r⟩ := pack A.native A.good d.1 d.2 j
  exact ⟨h,atoms,p,⟨fun i u => d.1.covers ((p.cover i).mp u),o⟩,t,r⟩

theorem law_pack {p : R5ZTipStruct.Scope X} (A : Book X) (m : ℕ)
    (lt : p.less = tips A.side)
    (src : ∀ {k x w}, p.tip (.even k x w) → A.Admits m x w)
    (entry : ∀ {k x w}, p.tip (.even k x w) → ∀ l h, A.Ordered l →
      (∀ t, t ∈ l ↔ t ∈ collect w) → A.Image m l x w h →
      Codec.Native A.N (A.side.F.values h) →
      (∀ y ∈ A.side.F.values h, A.N.score y < R5Z.Cantor.Small.limit) →
      A.zero ∉ A.side.F.values h → p.entry h) :
    ∀ {k x w}, p.tip (.even k x w) → ∃ h atoms, Packed A.code m k x w h atoms ∧
      atoms.Pairwise p.less ∧ p.entry h := by
  intro k x w g
  obtain ⟨h,l,r,o,u,v,f,z⟩ := packed (src g) k
  exact ⟨h,l,r,lt.symm ▸ o.2,entry g l h o r.cover u v f z⟩
end Book

/-- 每对局部高名在共同扩表中占相同下标。 -/
def Extends (a : List (Tip X)) (b : List (Tip Z)) (l : List (Tip X)) (t : List (Tip Z)) :=
  ∀ (i : ℕ) x y, a[i]? = some x → b[i]? = some y → ∃ j : ℕ, l[j]? = some x ∧ t[j]? = some y

variable {A : Book X} {B : Book Z}

/-- 两侧端点都已在较小头的对应图里。允许比较时增大普通名的保留区。 -/
structure Repaint (A : Book X) (B : Book Z) (G : X → Z → Prop) (m : ℕ)
    (x : X) (w : List (Packet X)) (y : Z) (v : List (Packet Z))
    (as : List (Tip X)) (bs : List (Tip Z)) : Prop where
  src : A.Admits m x w
  dst : B.Admits m y v
  left : ∀ t, t ∈ as ↔ t ∈ collect w
  right : ∀ t, t ∈ bs ↔ t ∈ collect v
  natural : ∀ l t, A.Ordered l → B.Ordered t → l.length = t.length → Extends as bs l t →
    ∀ M ≥ m, ∀ h z, A.Image M l x w h → B.Image M t y v z → G h z

end R5ZTipOrder
