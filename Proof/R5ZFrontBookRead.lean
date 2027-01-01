import R5ZFrontBookKeys

/-! 单侧材料。有效性只要求可重装骨架，读包另外检查同胞、直接低头和普通尾。 -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace R5ZFrontBook
open R5ZTipOrder (Side Book Valid All Low depth mono)
open R5ZTipStruct (Tip Packet Tree Grade collect tails fresh fresh_le zones_split Scope)
open R5ZTipTails (Tail)
variable {X : Type} {S : Side X} {t : Tip X} {p : Packet X} {l : List (Tree X)}
  {x : X} {w : List (Packet X)}

theorem gather {U : Type} {P : ℕ → U → Prop} {s : List U}
    (up : ∀ i j, i ≤ j → ∀ x, P i x → P j x) (h : ∀ u ∈ s, ∃ i, P i u) :
    ∃ i, All (P i) s := by
  induction s with
  | nil => exact ⟨0,by simp [All]⟩
  | cons a s ih =>
    obtain ⟨i,v⟩ := h _ (.head _)
    obtain ⟨j,r⟩ := ih fun _ u => h _ (.tail _ u)
    exact ⟨max i j,List.forall_mem_cons.mpr ⟨up _ _ (le_max_left i j) _ v,
      fun _ u => up _ _ (le_max_right i j) _ (r _ u)⟩⟩

theorem treeValid (a : (Valid S).tip t) (b : (Valid S).packet p) :
    (Valid S).tree (.mk t p) := by
  obtain ⟨n,h⟩ := a
  obtain ⟨m,k⟩ := b
  exact ⟨max n m+1,(mono S (le_max_left n m)).tip h,(mono S (le_max_right n m)).packet k⟩

theorem treesValid (a : All (Valid S).tree l) : ∃ n, All (depth S n).tree l :=
  gather (P:=fun n => (depth S n).tree) (fun _ _ h _ => (mono S h).tree) a

theorem packetValid (a : All (Valid S).tree l) (x : X) : (Valid S).packet (.mk l x) := by
  obtain ⟨n,h⟩ := treesValid a
  exact ⟨n+1,h⟩

theorem oddValid {c : List (ℕ × Packet X)} (i : ℕ)
    (g : ∀ r ∈ c, (Valid S).packet r.2) (h : All (Valid S).tree l) :
    (Valid S).tip (.odd i c l) := by
  obtain ⟨n,u⟩ := gather (P:=fun n (r : ℕ × Packet X) => (depth S n).packet r.2)
    (s:=c) (fun _ _ a _ => (mono S a).packet) g
  obtain ⟨m,v⟩ := treesValid h
  exact ⟨max n m+1,fun _ b => (mono S (le_max_left n m)).packet (u _ b),
    fun _ b => (mono S (le_max_right n m)).tree (v _ b)⟩

variable [SizeOf X]

theorem walkValid (g : All (Valid S).tip (p.walk (fun h => [h]) (fun _ => []))) :
    (Valid S).packet p := by
  induction n : sizeOf p using Nat.strong_induction_on generalizing p with
  | h n ih =>
    obtain ⟨l,x⟩ := p
    rw [Packet.walk,← List.flatMap_def,List.append_nil] at g
    apply packetValid
    rintro ⟨t,q⟩ h
    have a : ∀ v ∈ t :: q.walk (fun u => [u]) (fun _ => []), (Valid S).tip v := by
      intro v r
      exact g _ (List.mem_flatMap.mpr ⟨_,h,by rw [Tree.walk];exact r⟩)
    have b := List.sizeOf_lt_of_mem h
    rw [Tree.mk.sizeOf_spec] at b
    rw [Packet.mk.sizeOf_spec] at n
    exact treeValid (a _ (.head _)) (ih (sizeOf q) (by omega) (p:=q) (fun _ i => a _ (.tail _ i)) rfl)

theorem evenValid (j : Grade) (h : R5ZTipOrder.Fits S x w.length)
    (g : All (Valid S).tip (collect w)) : (Valid S).tip (.even j x w) := by
  obtain ⟨n,u⟩ := gather (P:=fun n => (depth S n).packet) (s:=w)
    (fun _ _ a _ => (mono S a).packet) (fun p i => walkValid (S:=S) (p:=p)
      (fun _ k => g _ (List.mem_flatMap.mpr ⟨_,i,k⟩)))
  exact ⟨n+1,h,u⟩

variable [LinearOrder X] {A : Book X} {m : ℕ}
abbrev Rule (X : Type) := Grade → X → List (Packet X) → Prop
section
variable (A : Book X) (E : Rule X)
mutual
inductive ReadTip : Tip X → Prop
  | dual : ReadTip .dual
  | odd {i c h} (fees : ∀ r ∈ c, ReadPacket r.2) (high : ∀ t ∈ h, ReadTree t) : ReadTip (.odd i c h)
  | even {j x w} (here : E j x w) (atoms : ∀ u ∈ collect w, ReadTip u) : ReadTip (.even j x w)
inductive ReadTree : Tree X → Prop
  | mk {t p : _} (a : ReadTip t) (b : ReadPacket p) : ReadTree (.mk t p)
inductive ReadPacket : Packet X → Prop
  | mk {l x : _} (kids : ∀ u ∈ l, ReadTree u) (tail : Tail A.N x) : ReadPacket (.mk l x)
end

noncomputable def scope : Scope X where
  tip := ReadTip A E
  tree := ReadTree A E
  packet := ReadPacket A E
  entry _ := False
  less := R5ZTipOrder.tips A.side

structure Physical (_ : Grade) (x : X) (w : List (Packet X)) : Prop where
  frame : R5ZTipOrder.Fits A.side x w.length
  low : All (Low A.side) w
  small : ∀ p ∈ w, ∀ v ∈ p.walk (fun _ => []) (fun y => [y]), Tail A.N v
  live : Packet.mk [] A.zero ∉ w

def Local (m : ℕ) : Rule X := fun j x w => Physical A j x w ∧ ∀ i ∈ tails A.code.leaves w, i < m

def Reads (c : X) (l : List (Tree X)) := All (ReadTree A (Physical A)) l ∧
  l.flatMap (Tree.support A.code.leaves) ⊆ A.code.headLeaves c
end

theorem valid (r : ReadTip A (Local A m) t) : (Valid A.side).tip t :=
  ReadTip.rec (motive_1:=fun t _ => (Valid A.side).tip t)
    (motive_2:=fun t _ => (Valid A.side).tree t) (motive_3:=fun t _ => (Valid A.side).packet t)
    ⟨1,trivial⟩ (fun _ _ a b => oddValid _ a b) (fun e _ a => evenValid _ e.1.frame a)
    (fun _ _ a b => treeValid a b) (fun _ _ a => packetValid a _) r

/-- 旧号界只需在整座森林的支撑上核一次。 -/
theorem localize {c : X} (r : Reads A c l) :
    All (ReadTree A (Local A (fresh (A.code.headLeaves c)))) l := by
  let s := A.code.headLeaves c
  let f := A.code.leaves
  let E := Local A (fresh s)
  intro t i
  refine ReadTree.rec (motive_1:=fun u _ => u.support f ⊆ s → ReadTip A E u)
    (motive_2:=fun u _ => u.support f ⊆ s → ReadTree A E u)
    (motive_3:=fun u _ => u.support f ⊆ s → ReadPacket A E u)
    (fun _ => .dual) ?_ ?_ ?_ ?_ (r.1 _ i) (fun _ g => r.2 (List.mem_flatMap.mpr ⟨_,i,g⟩))
  · intro _ _ _ _ _ fees high b
    rw [Tip.support,← List.flatMap_def,← List.flatMap_def,List.append_subset] at b
    refine .odd ?_ (fun _ j => high _ j (fun _ k => b.2 (List.mem_flatMap.mpr ⟨_,j,k⟩)))
    rintro ⟨_,_⟩ j
    exact fees _ j fun _ k => b.1 (List.mem_flatMap.mpr ⟨_,j,by rw [R5ZTipStruct.chargeSupport];exact k⟩)
  · intro _ _ w e _ atoms b
    rw [Tip.support,← List.flatMap_def] at b
    exact .even ⟨e,fun _ k => fresh_le.mp (le_refl (fresh s)) _
      (b ((zones_split f w _).mpr (.inl k)))⟩
      (fun _ j => atoms _ j (fun _ k => b ((zones_split f w _).mpr (.inr ⟨_,j,k⟩))))
  · intro _ _ _ _ a d b
    rw [Tree.support,List.append_subset] at b
    exact .mk (a b.1) (d b.2)
  intro _ _ _ y kids b
  rw [Packet.support,← List.flatMap_def,List.append_subset] at b
  exact .mk (fun _ j => kids _ j (fun _ k => b.1 (List.mem_flatMap.mpr ⟨_,j,k⟩))) y
end R5ZFrontBook
