import R5ZFrontBTReturnLow
import R5ZSelfPacketBTGraph
import R5ZStableCrownBTDomain

/-! 付表的所有补裸列都可排除。追到价的真实附件，纯双宿主及普通单裸余值没有非空出口。 -/
set_option autoImplicit false
set_option maxHeartbeats 3400000
namespace R5ZFrontBTReturn
open BTBMS BTBMS.Scan BTBMS.Closure R5Z R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History
open R5Z.HistStart.Bare (bar)
open R5ZStableCrownBT (Pad PacketRows PacketDomain)
open R5ZStableInflate (BTree BPacket)
variable {z p u n : ℕ} {R T S : Stack} {a b c : Column} {F G H X : Forest} {path ns : List ℕ}
  {ts : List BTree}

theorem no_empty (a : At z Tree.empty X) : False := by
  rcases At.split (R:=[]) a with ⟨_,_,_,_,e,_⟩|⟨_,_,_,_,_,e,_⟩ <;> simp at e

theorem pad_ne (a : Pad u b p c) (i j : ℕ) : b ≠ duo i j := by
  cases a <;> simp_all [duo]

theorem pad_mem (a : Pad u b p c) {i : ℕ} (e : (i,F) ∈ b) (h : F ≠ Tree.empty) : (i,F) ∈ c := by
  cases a <;> simp_all

/-- 水平递归只需看各实际槽。允许把同胞和余包直接接在右边。 -/
def PaidRows (D : ℕ → Forest → Prop) (z : ℕ) (R : Stack) :=
  ∀ P c S, R = P ++ c::S → (∀ i j, c ≠ duo i j) ∧
    ∀ i F, (i,F) ∈ c → F ≠ Tree.empty → D (z+P.length+1) F

variable {D : ℕ → Forest → Prop}

theorem PaidRows.nil (D) (z) : PaidRows D z [] := by intro _ _ _ e;simp at e

theorem PaidRows.append (h : PaidRows D z R) (g : PaidRows D (z+R.length) S) : PaidRows D z (R ++ S) := by
  intro P c T e
  rcases List.append_eq_append_iff.mp e with ⟨U,rfl,rfl⟩|⟨U,rfl,t⟩
  · rw [List.length_append,← Nat.add_assoc];exact g _ _ _ rfl
  cases U with
  | nil => cases t;rw [List.append_nil] at g;exact g [] _ _ rfl
  | cons a U => cases t;exact h _ _ _ rfl

theorem PaidRows.pad (a : Pad u b p c) (f : ∀ e ∈ c, D (z+1) e.2)
    (t : PaidRows D (z+1) R) : PaidRows D z (b::R) := by
  intro P c T e
  cases P with
  | nil =>
    obtain ⟨rfl,rfl⟩ := List.cons.inj e
    exact ⟨pad_ne a,fun _ _ i g => f _ (pad_mem a i g)⟩
  | cons v P =>
    obtain ⟨rfl,rfl⟩ := List.cons.inj e
    rw [List.length_cons,show z+(P.length+1) = z+1+P.length by omega]
    exact t _ _ _ rfl

theorem PaidRows.slot (h : PaidRows D z R) (m : At z (forest R) X) :
    ∃ P c S i F, R = P ++ c::S ∧ (i,F) ∈ c ∧ D (z+P.length+1) F ∧ At (z+P.length+1) F X := by
  rcases m.split with ⟨_,i,j,_,e,_⟩|⟨_,_,_,_,_,e,u,v⟩
  · exact ((h _ _ _ e).1 i j rfl).elim
  exact ⟨_,_,_,_,_,e,u,(h _ _ _ e).2 _ _ u (by rintro rfl;exact no_empty v),v⟩

def FlatFee (z : ℕ) (F : Forest) := ∃ n S, (S = [] ∨ S = [bar (z-1) 1]) ∧
    F = forest (List.replicate n (bar (z-1) 2) ++ S)

theorem flat_out (f : FlatFee z F) (pos : 0 < z) (m : At z F X) : X = Tree.empty := by
  obtain ⟨n,S,g,rfl⟩ := f
  have a : ∀ c ∈ List.replicate n (bar (z-1) 2) ++ S, c = bar (z-1) 2 ∨ c = bar (z-1) 1 := by
    intro c m
    rcases List.mem_append.mp m with i|i
    · exact .inl (List.mem_replicate.mp i).2
    rcases g with rfl|rfl
    · contradiction
    exact .inr (List.mem_singleton.mp i)
  rcases m.split with ⟨P,i,j,T,e,rfl⟩|⟨P,c,T,i,F,e,u,v⟩
  · rw [←cut_eq];apply remove_exit
    intro c L t
    rw [e,t] at a
    rcases a c (by simp) with rfl|rfl <;> change decide (z+P.length ≤ z-1) = false <;> simp <;> omega
  rw [e] at a
  have y : F = Tree.empty := by
    rcases a c (by simp) with rfl|rfl <;> exact (Prod.mk.inj (List.mem_replicate.mp u).2).2
  subst F;exact (no_empty v).elim

theorem crown_rows (h : PacketRows z u path R ns) : PaidRows FlatFee z R := by
  induction h with
  | nil => exact .nil _ _
  | node pad _ _ _ fees _ eq _ _ _ _ down rest =>
    rw [eq]
    exact .pad pad (fun e i => ⟨_,[],.inl rfl,by rw [List.append_nil];exact (fees e i).2⟩) (down.append rest)

theorem pack_flat {x : ℕ × BPacket} {e : ℕ × Forest}
    (h : R5ZFullTowerPacket.pack z path x = some e) : FlatFee (z+1) e.2 := by
  obtain ⟨j,ts,v⟩ := x
  simp only [R5ZFullTowerPacket.pack,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def] at h
  obtain ⟨_,_,_,_,g⟩ := h
  split_ifs at g <;> cases g
  · exact ⟨_,[],.inl rfl,rfl⟩
  exact ⟨_,_,.inr rfl,rfl⟩

theorem self_rows (h : R5ZSelfPacketBT.Reads z u path R ts) : PaidRows FlatFee z R := by
  induction h with
  | nil => exact .nil _ _
  | node pad _ _ _ fee _ eq _ _ _ down rest =>
    rw [eq]
    refine .pad pad ?_ (down.append rest)
    intro e i
    obtain ⟨l,d⟩ := List.forall₂_iff_get.mp (R5Z.Cantor.Table.map_iff.mp (R5ZSelfPacketBT.fees_back fee))
    obtain ⟨j,g,rfl⟩ := List.mem_iff_getElem.mp i
    exact pack_flat (d j (by omega) g)

theorem flat_table (p : PaidRows FlatFee 1 F.cols.tail) (m : At 1 (tail F) X) : X = Tree.empty := by
  obtain ⟨_,_,_,_,_,_,_,q,w⟩ := p.slot m
  exact flat_out q (by omega) w

theorem domain_rows (h : PacketDomain F) : PaidRows FlatFee 1 F.cols.tail := by
  obtain ⟨_,_,p⟩ := h;exact crown_rows p

theorem read_rows (h : R5ZSelfPacketBT.readBT F = some ts) : PaidRows FlatFee 1 F.cols.tail := by
  obtain ⟨_,rfl,p,_⟩ := R5ZSelfPacketBT.readBT_spec.mp h;exact self_rows p
end R5ZFrontBTReturn
