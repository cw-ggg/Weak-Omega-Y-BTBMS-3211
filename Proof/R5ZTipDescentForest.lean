import R5ZTipDescentNative

namespace R5ZTipDescent
open R5ZTipStruct R5ZTipDepth R5Z.Cantor.Queries
set_option maxHeartbeats 1800000
variable {X Z : Type} {a : Codec X} {m : ℕ} {B : X → Prop}

def TipOK (a : Codec X) (m : ℕ) (B : X → Prop) (t : Tip X) :=
  ∀ n, ∀ x ∈ (scan a m n).tip t, B x

def TreeOK (a : Codec X) (m : ℕ) (B : X → Prop) (t : Tree X) :=
  ∀ n, ∀ x ∈ (scan a m n).tree t, B x

def PacketOK (a : Codec X) (m : ℕ) (B : X → Prop) (t : Packet X) :=
  ∀ n, ∀ x ∈ (scan a m n).packet t, B x

theorem tree {t : Tip X} {p : Packet X} (g : TipOK a m B t) (h : PacketOK a m B p) :
    TreeOK a m B (.mk t p) := by
  rintro (_|n) x i
  · contradiction
  exact (List.mem_append.mp i).elim (g n x) (h n x)

theorem packet {ts : List (Tree X)} {v : X} (g : ∀ t ∈ ts, TreeOK a m B t) :
    PacketOK a m B (.mk ts v) := by
  rintro (_|n) x i
  · contradiction
  obtain ⟨_,j,k⟩ := List.mem_flatMap.mp i
  exact g _ j n _ k

theorem bare {v : X} : PacketOK a m B (.mk [] v) := packet (by simp)

theorem dual {v : X} : TreeOK a m B (.mk .dual (.mk [] v)) :=
  tree (by rintro (_|n) x i <;> contradiction) bare

theorem repeated {v z : X} {n : ℕ} : PacketOK a m B
    (.mk (List.replicate n (.mk .dual (.mk [] v))) z) := by
  apply packet
  intro t i
  rw [(List.mem_replicate.mp i).2]
  exact dual

theorem odd {j : ℕ} {c : List (ℕ × Packet X)} {ts : List (Tree X)}
    (fees : ∀ p ∈ c, PacketOK a m B p.2) (high : ∀ t ∈ ts, TreeOK a m B t) :
    TipOK a m B (.odd j c ts) := by
  rintro (_|n) x i
  · contradiction
  change x ∈ c.flatMap (fun p => (scan a m n).packet p.2) ++ ts.flatMap (scan a m n).tree at i
  rcases List.mem_append.mp i with l|r
  · obtain ⟨_,u,v⟩ := List.mem_flatMap.mp l
    exact fees _ u n x v
  obtain ⟨_,u,v⟩ := List.mem_flatMap.mp r
  exact high _ u n x v

theorem even {k : Grade} {body h : X} {w : List (Packet X)} {atoms : List (Tip X)}
    (e : a.compressTip m k body w = some (h,atoms)) (b : B h)
    (kids : ∀ t ∈ atoms, TipOK a m B t) : TipOK a m B (.even k body w) := by
  rintro (_|n) x i
  · contradiction
  change x ∈ (next a m (scan a m n)).tip (.even k body w) at i
  simp only [next,e,List.mem_append,List.mem_flatMap,List.mem_singleton] at i
  rcases i with ⟨_,p,q⟩|rfl
  · exact kids _ p n _ q
  exact b

theorem packed {k : Grade} {body h : X} {w : List (Packet X)} {atoms : List (Tip X)}
    (e : Packed a m k body w h atoms) (b : B h)
    (kids : ∀ t ∈ collect w, TipOK a m B t) : TipOK a m B (.even k body w) :=
  even e.read b (fun t i => kids t ((e.cover t).mp i))

variable [LinearOrder X]

def Prior (F : Face X) (c x : X) := F.Fin x ∧ x < c

theorem entry {F : Face X} {P : Machine X Z} {c : X}
    (s : ∀ ts, P.read c = some ts → ∀ t ∈ ts,
      TreeOK P.src (fresh (P.src.headLeaves c)) (Prior F c) t) : Entry F P c := by
  intro z h
  rw [inner] at h
  split at h
  · contradiction
  next ts e =>
    obtain ⟨t,i,j⟩ := List.mem_flatMap.mp h
    exact s ts e t i _ z j
end R5ZTipDescent
