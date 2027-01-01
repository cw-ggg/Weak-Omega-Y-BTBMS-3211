import R5ZStableBTSelf

/-! 无须额外覆盖假设的并册自返判据。 -/
set_option maxHeartbeats 1900000
namespace R5ZStableBT
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.Phys R5ZFan R5ZSupportBT R5ZBTZone
open R5ZZoneBTRun hiding cut
open R5ZRaiseDescBT R5ZRaisedBT
open R5ZTreeBT (book packets)
open R5Z.Cantor hiding pair
open R5Z.Cantor.Codec (forests forest_ready)
variable {d e y z x : Forest} {b : Book} {xs : List Forest}

theorem low_run_sub (g : R5ZZoneBTRun.rename (forests.low xs) d = some e) : atoms d ⊆ xs := by
  obtain ⟨ys,t,_⟩ := Option.bind_eq_some_iff.mp g
  intro a m
  obtain ⟨v,k,h⟩ := mem_atoms.mp m
  rw [← values_eq] at k
  obtain ⟨w,_,l⟩ := Table.memberLeft (Table.map_iff.mp t) k
  obtain ⟨u,g,_⟩ := Option.map_eq_some_iff.mp l
  obtain ⟨_,_,q⟩ := (Across.change g).each h
  obtain ⟨i,t,_⟩ := Option.map_eq_some_iff.mp q
  by_contra n;simp [Table.number,n] at t

theorem common_mem (u : Supplied d) (v : Supplied e) :
    x ∈ (common d e).old ↔ x ∈ (book d).old ∨ x ∈ (book e).old := by
  have g := (Named.covers forest_ready ((batch u).add (batch v)).ok.toInput).old
  have l := (Named.covers forest_ready (R5ZTreeBT.input_packets u)).old
  have r := (Named.covers forest_ready (R5ZTreeBT.input_packets v)).old
  rw [common,directory,g,l,r,List.map_append,List.flatMap_append]
  simp only [packets,Codec.directory,List.map_append,Table.inside,List.mem_append,or_and_right,exists_or]

theorem common_self (r : Raised b d y) (u : RealHead d) (l : (book d).old ⊆ b.old) :
    Stable d ↔ ∃ a, scanLetters y = [a] ∧ R5ZZoneBTRun.rename (forests.low b.old) d = some a := by
  constructor
  · intro h
    rw [(books u.1 h.2.2.2).1] at l
    exact (raised_iff r u l).mp h
  rintro ⟨a,k,g⟩;exact self_of_rename r u (low_run_sub g) k g

theorem joint_iff (u : RealHead d) (v : RealHead e) (g : joint d e = some (y,z)) :
    let f := forests.low (common d e).old
    (Stable d ↔ ∃ a, scanLetters y = [a] ∧ R5ZZoneBTRun.rename f d = some a) ∧
    (Stable e ↔ ∃ a, scanLetters z = [a] ∧ R5ZZoneBTRun.rename f e = some a) := by
  obtain ⟨y',z',t,l,r,_⟩ := joint_run u.1 v.1
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (t.symm.trans g))
  exact ⟨common_self l u (fun _ m => (common_mem u.1 v.1).mpr (.inl m)),
    common_self r v (fun _ m => (common_mem u.1 v.1).mpr (.inr m))⟩

theorem test_iff (u : RealHead d) : stable d = true ↔ encode d = (lower d).map (fun a => [a]) := by
  rw [stable_iff,self_iff u]
  obtain ⟨y,g,_⟩ := R5ZZoneBTRun.compressed u.1
  simp only [g,Option.some.injEq,Option.map_some,exists_eq_left']

theorem literal_iff (u : RealHead d) : encode d = some [d] ↔ Stable d ∧ lower d = some d := by
  constructor
  · intro t;have h := (literalSelf t).1
    obtain ⟨e,g,k⟩ := (self_iff u).mp h
    obtain rfl := (List.cons.inj (Option.some.inj (t.symm.trans k))).1
    exact ⟨h,g⟩
  rintro ⟨h,l⟩;rw [(test_iff u).mp (stable_iff.mpr h),l];rfl

end R5ZStableBT
