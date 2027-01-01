import R5ZRenameBTPermit

/-! 共同名表、实头比较与实际压名。 -/
set_option maxHeartbeats 1700000
namespace R5ZRenameBT
open BTBMS R5ZFan R5ZSupportBT R5ZBTZone R5ZZoneBTRun
open R5Z.Cantor
open R5Z.Cantor.Codec (forests forest_ready forests_ok)
open scoped Ordinal


variable {S : List Forest} {f : Map} {x y a b d : Forest}

def joint (x y : Forest) := forests.directory (values x ++ values y)

theorem joint_mem : a ∈ joint x y ↔ a ∈ atoms x ∨ a ∈ atoms y := by
  simp only [joint,← support_eq,Codec.directory,Table.inside,List.map_append,List.mem_append]
  grind

theorem joint_valid (u : Supplied x) (w : Supplied y) : Table.Valid B.score (joint x y) := by
  apply forest_ready.valid
  rw [Codec.Native,List.forall_mem_append];exact ⟨native u,native w⟩

theorem common (u : Supplied x) (w : Supplied y) (h : On (joint x y) f) :
    ∃ a b, Result (joint x y) f x a ∧ Result (joint x y) f y b ∧ Cmp x y a b := by
  have v := joint_valid u w
  obtain ⟨a,p⟩ := actual h v u (fun _ k => joint_mem.mpr (.inl k))
  obtain ⟨b,q⟩ := actual h v w (fun _ k => joint_mem.mpr (.inr k))
  exact ⟨a,b,p,q,p.cmp q h v⟩

theorem compare (u : Supplied x) (w : Supplied y) (h : On (joint x y) f)
    (l : R5ZZoneBTRun.rename f x = some a) (r : R5ZZoneBTRun.rename f y = some b) :
    x < y ↔ a < b := by
  obtain ⟨_,_,p,q,c⟩ := common u w h
  rw [← Option.some.inj (p.run.symm.trans l),← Option.some.inj (q.run.symm.trans r)];exact c.lt

theorem single_map (u : Supplied d) (h : On (atoms d) f) : ∃ y, Result (atoms d) f d y :=
  actual h (valid (R5ZBTMaterial.standard u)) u (fun _ k => k)

theorem finite_low (p : Result S (forests.low S) x y) : FiniteLeaves y := by
  intro a m
  obtain ⟨_,_,_,k⟩ := p.support.mp m
  obtain ⟨i,_,rfl⟩ := Option.map_eq_some_iff.mp k
  exact ⟨i,rfl⟩

theorem common_low (u : Supplied x) (w : Supplied y) :
    let S := joint x y
    ∃ a b, Result S (forests.low S) x a ∧ Result S (forests.low S) y b ∧ Cmp x y a b ∧
      FiniteLeaves a ∧ FiniteLeaves b ∧ R5ZBTMaterial.TableTest [a] ∧ R5ZBTMaterial.TableTest [b] := by
  obtain ⟨a,b,p,q,c⟩ := common u w (On.low (joint_valid u w))
  exact ⟨a,b,p,q,c,finite_low p,finite_low q,single (shape p u.1).1 (finite_low p),
    single (shape q w.1).1 (finite_low q)⟩

theorem lower_eq (x : Forest) : lower x = R5ZZoneBTRun.rename (forests.low (atoms x)) x := by
  rw [lower,Codec.replace,support_eq];rfl

theorem lowered (u : Supplied x) (l : lower x = some y) :
    Result (atoms x) (forests.low (atoms x)) x y := by
  obtain ⟨a,r⟩ := single_map u (On.low (valid (R5ZBTMaterial.standard u)))
  rw [lower_eq] at l
  rw [← Option.some.inj (r.run.symm.trans l)];exact r
end R5ZRenameBT
