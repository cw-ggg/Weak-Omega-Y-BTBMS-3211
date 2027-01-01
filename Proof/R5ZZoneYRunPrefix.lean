import R5ZZoneYRunBody
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace R5ZZoneYRun
open R5Z R5Z.Letter R5Z.Letter.SupportY R5Z.Cantor R5Z.Cantor.Codec
variable {p : Bool} {m n x : ℕ} {pre w u v t r : Word} {ds ys : Blocks}

theorem stop_append (a : Stop m t) (b : Stop m r) : Stop m (t ++ r) := by
  cases t with
  | nil => exact b
  | cons => exact a

theorem high_prefix {n' : ℕ} (b : Above 6 t) (h : Stop 6 r) (l : n ≤ n') :
    zones n pre t <+: zones n' pre (t ++ r) := by
  induction n generalizing n' pre t with
  | zero => exact ⟨_,rfl⟩
  | succ n ih =>
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n' ≠ 0)
    have y := Nat.le_of_succ_le_succ l
    cases t with
    | nil => rw [zones_succ,zoneStep];exact ⟨_,rfl⟩
    | cons x t =>
      have q : Above 6 t := fun _ e => b _ (.tail _ e)
      rw [zones_succ,zones_succ,List.cons_append,zoneStep,zoneStep]
      cases owner pre x with
      | none => exact ⟨_,rfl⟩
      | some m =>
        simp only
        split
        next e =>
          have z := b x List.mem_cons_self
          have s : Stop m r := fun _ f => (h _ f).trans (by omega)
          let u := t.takeWhile (· > m)
          let v := t.dropWhile (· > m)
          have k : u ++ v = t := List.takeWhile_append_dropWhile
          have a : Above 6 v := by rw [← k] at q;exact fun _ i => q _ (List.mem_append_right _ i)
          have d : t ++ r = u ++ (v ++ r) := by rw [← List.append_assoc,k]
          obtain ⟨f,g⟩ := cut (above_take m t) (stop_append (stop_drop m t) s)
          rw [d,f,g]
          obtain ⟨w,j⟩ := ih (pre:=pre ++ x :: u) a y
          exact ⟨w,congrArg (List.cons _) j⟩
        exact ih q y

theorem head_scan (h : Double w) : SupportY.scan (treeHead w) <+: SupportY.scan w := by
  obtain ⟨t,rfl,_⟩ := h
  let u := t.takeWhile (· > 6)
  let v := t.dropWhile (· > 6)
  have k : u ++ v = t := List.takeWhile_append_dropWhile
  change zones (u.length+1) [4] u <+: zones (t.length+1) [4] t
  have b : u.length ≤ t.length := by rw [← k,List.length_append];omega
  exact (show zones (u.length+1) [4] u <+: zones (t.length+1) [4] (u ++ v) from
    high_prefix (above_take 6 t) (stop_drop 6 t) (Nat.succ_le_succ b)).trans (by rw [k])

theorem head_names (i : R5ZYZone.Internal w) : names (treeHead w) <+: names w := by
  rw [names_eq (tree_head i).1,names_eq i];exact (head_scan i.1).map _

theorem head_support (i : R5ZYZone.Internal w) : supportLeaves (treeHead w) ⊆ supportLeaves w := by
  intro x h
  obtain ⟨v,b,k⟩ := member_directory.mp h
  exact member_directory.mpr ⟨v,(head_names i).subset b,k⟩

theorem head_descent {s : OmegaY.Expansion.Dynamics.Expr} (e : Epsilon s) (a : Entry s ds)
    (m : w ∈ ds) (h : u ∈ supportLeaves (treeHead w)) : R5ZYZone.Descends ds w s u :=
  support_descent e a m (head_support (R5ZYZone.member_internal (entry_spec e a).2.2.2 m) h)

theorem support_size (i : R5ZYZone.Internal w) (h : u ∈ supportLeaves w) :
    (StrongRun.strong u).length ≤ w.length ∧ ∀ d ∈ LetterRun.entry u, d.length < w.length := by
  obtain ⟨m,v,k,b⟩ := (support_exact i).mp h
  obtain ⟨s,e,q⟩ := i.zone (scan_zone k)
  have l : s.val.length ≤ w.length := by
    rw [e,List.length_cons,List.length_cons,unbias,List.length_map];exact (scan_zone k).size
  rw [← e] at b
  obtain ⟨_,_,_,r,z⟩ := Direct.thin_support (R5ZYZone.shape k e) q b
  exact ⟨r.trans l,fun _ d => (z _ d).trans_le l⟩

theorem head_strict {s : OmegaY.Expansion.Dynamics.Expr} (e : Epsilon s) (a : Entry s ds)
    (m : w ∈ ds) (h : u ∈ supportLeaves (treeHead w)) : R5ZYZone.Descends ds (treeHead w) s u := by
  obtain ⟨b,q,_⟩ := head_descent e a m h
  exact ⟨b,q,support_size (tree_head (R5ZYZone.member_internal (entry_spec e a).2.2.2 m)).1 h⟩

end R5ZZoneYRun
