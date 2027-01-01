import R5ZCantorLiftFullPort
import R5ZTipDescent

namespace R5ZFullTerm
open R5ZTipDescent R5ZTipDepth R5Z.Cantor.Queries
open R5Z.Cantor.Queries.LiftRun.Full (yPort bPort)
open R5Z.Cantor.Weak (Word)
open R5ZStableScanY (Y YTree YPacket empty charged)
set_option maxHeartbeats 2500000
set_option maxRecDepth 16000

abbrev YMachine := forward yPort bPort
abbrev BMachine := backward bPort yPort

namespace WeakRead
open R5ZFullReadY (material Cost packFees Fees Book child packet readBook)
variable {m : ℕ} {v : YPacket} {c : Cost}

/-- 价尾允许偶头，但其压解结果与标号无关。 -/
theorem fee (e : material c = some v) : PacketOK YMachine.src m (· = [4]) v := by
  obtain ⟨d,j⟩ := c
  match j with
  | 0 | 1 => cases e; exact repeated
  | j+2 =>
    simp only [material] at e
    split at e
    · obtain rfl := (Option.some.inj e).symm
      apply R5ZTipDescent.packet
      intro t i
      rcases List.mem_append.mp i with h|h
      · rw [(List.mem_replicate.mp h).2]; exact dual
      rw [List.mem_singleton.mp h]
      exact tree (even (h:=[4]) (atoms:=[]) rfl rfl (by simp)) bare
    contradiction

theorem fees {path : List ℕ} {xs : Fees} {cs : List (ℕ × YPacket)}
    (e : packFees path xs = some cs) : ∀ p ∈ cs, PacketOK YMachine.src m (· = [4]) p.2 := by
  obtain ⟨_,_,a⟩ := Option.bind_eq_some_iff.mp e
  intro p i
  obtain ⟨_,_,r⟩ := R5Z.Cantor.Table.memberRight (R5Z.Cantor.Table.map_iff.mp a) i
  obtain ⟨_,h,k⟩ := Option.bind_eq_some_iff.mp r
  cases k
  exact fee h

def Good (m : ℕ) : YPacket → Prop
  | .mk ts _ => ∀ t ∈ ts, TreeOK YMachine.src m (· = [4]) t

theorem charge {j : ℕ} {cs : List (ℕ × YPacket)}
    (a : ∀ p ∈ cs, PacketOK YMachine.src m (· = [4]) p.2) (g : Good m v) :
    TreeOK YMachine.src m (· = [4]) (charged j cs v) := by
  cases v with
  | mk ts w =>
    obtain ⟨h,l,r,s,_⟩ := R5ZStableScanY.split_spec j cs ts w
    rw [r]
    refine tree (odd a (fun t i => g t ?_)) (R5ZTipDescent.packet (fun t i => g t ?_))
    · rw [←s]; exact List.mem_append_left _ i
    · rw [←s]; exact List.mem_append_right _ i

theorem node {y : Y} {b : Book} {i z : ℕ} {path : List ℕ}
    {below : ℕ → List ℕ → Option YPacket} {t : YTree}
    (g : ∀ i path p, below i path = some p → Good m p)
    (e : child y b i z path below = some t) : TreeOK YMachine.src m (· = [4]) t := by
  simp only [child,Option.bind_eq_bind,Option.pure_def,Option.bind_eq_some_iff,Option.some.injEq] at e
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,a,_,_,_,r,rfl⟩ := e
  exact charge (fees a) (g _ _ _ r)

theorem descend {y : Y} {b : Book} {i z n : ℕ} {path : List ℕ}
    (e : packet y b z n i path = some v) : Good m v := by
  induction n generalizing i path v with
  | zero =>
    change (if i = z then some empty else none) = some v at e
    split at e
    · cases e; simp [Good, empty]
    contradiction
  | succ n ih =>
    change (if i = z then some empty else (child y b i z path (packet y b z n)).bind
      fun t => some (.mk [t] [])) = some v at e
    split at e
    · cases e; simp [Good, empty]
    obtain ⟨t,a,k⟩ := Option.bind_eq_some_iff.mp e
    cases k
    exact List.forall_mem_singleton.mpr (node (fun _ _ _ r => ih r) a)

theorem full {w : Word} {ts : List YTree} (e : R5ZFullReadY.read w = some ts) :
    ∀ t ∈ ts, TreeOK YMachine.src m (· = [4]) t := by
  simp only [R5ZFullReadY.read, readBook,Option.bind_eq_bind,Option.pure_def,
    Option.bind_eq_some_iff] at e
  obtain ⟨_,_,⟨us,v⟩,a,r⟩ := e
  obtain ⟨_,_,k⟩ := Option.bind_eq_some_iff.mp r
  cases k
  exact descend a
end WeakRead
end R5ZFullTerm
