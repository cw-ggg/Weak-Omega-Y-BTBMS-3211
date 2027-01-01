import R5ZRenameBTMount

/-! 压名在紧下标名表上不动，复压无需供应。 -/
set_option maxHeartbeats 1700000
namespace R5ZRenameBT
open BTBMS R5ZFan R5ZSupportBT R5ZBTZone R5ZZoneBTRun
open R5Z.Cantor
open R5Z.Cantor.Codec (forests forest_ready forests_ok)
open scoped Ordinal


variable {S : List Forest} {f : Map} {x y a b d : Forest}

theorem self (r : Forest → Forest → Prop) (xs : List Forest) (v : ∀ x ∈ xs, r x x) :
    List.Forall₂ r xs xs := by
  induction xs with
  | nil => exact .nil
  | cons _ _ ih => exact .cons (v _ (.head _)) (ih (fun _ m => v _ (.tail _ m)))

theorem unchanged (reg : Regular x) (n : Codec.Native B (values x))
    (h : ∀ z ∈ atoms x, f z = some z) : R5ZZoneBTRun.rename f x = some x := by
  have v : (values x).mapM (forests.rename f) = some (values x) := by
    apply Table.map_iff.mpr
    apply self
    intro z m
    obtain ⟨i,rfl⟩ := n z m
    apply forests_ok.apply_rename (z:=i)
    have k : Across (fun a b : Forest => a = b) (forests.read (B.raw i)).term (forests.read (B.raw i)).term := by
      generalize (forests.read _).term = t
      induction t with
      | zero => exact .empty
      | atom => exact .entry rfl
      | more _ _ l r => exact .join l r
    apply k.refineGraph
    rintro a e _ rfl
    apply h
    rw [← support_eq,Codec.directory];exact Table.inside.mpr ⟨_,List.mem_map_of_mem m,e⟩
  rw [R5ZZoneBTRun.rename,v,Option.bind_some,replace,zones_plain,Prod.mk.eta,reg.install];cases x;rfl

theorem compact (reg : Regular x) (n : Codec.Native B (values x)) (i : ℕ)
    (q : atoms x = (List.range i).map R5ZFan.finite) : lower x = some x := by
  rw [lower_eq]
  apply unchanged reg n
  intro a e
  have w := forest_ready.valid n
  rw [support_eq] at w
  obtain ⟨j,v⟩ := List.mem_iff_getElem?.mp e
  rw [Codec.low,(Table.lookup w.order).mpr v,Option.map_some]
  rw [q,List.getElem?_map] at v
  obtain ⟨k,g,rfl⟩ := Option.map_eq_some_iff.mp v
  obtain ⟨l,rfl⟩ := List.getElem?_eq_some_iff.mp g
  rw [List.getElem_range];rfl

theorem compact_permit (u : Supplied x) (i : ℕ)
    (e : atoms x = (List.range i).map R5ZFan.finite) :
    lower x = some x ∧ Image [x] := by
  have l := compact (safe u) (native u) i e
  exact ⟨l,(permitted u.1 (finite_low (lowered u l))).mpr u⟩
end R5ZRenameBT
