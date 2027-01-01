import R5ZZoneBTRunCore

/-! 逐位置对齐已有弱区扫描，随后调用实际原生性。 -/
set_option maxHeartbeats 1600000
namespace R5ZZoneBTRun
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.Phys R5ZFan R5ZSupportBT R5ZBTZone R5ZBTMaterial
open R5Z.Cantor (Codec B)

variable {m : Bool} {s : Forward} {c : Column} {d : Forest} {p : ℕ}

theorem trigger_false (c : Column) : trigger false c = port c := by
  unfold trigger;split
  · next h => exact h.symm
  next h => split <;> exact h.symm

theorem trigger_iff : trigger m c = some p ↔ c = bare p ∨ m = true ∧ c = pair p := by
  constructor
  · unfold trigger;split
    · next h => intro e;rw [← Option.some.inj e];exact .inl (port_iff.mp h)
    split
    · split
      · next h => intro e;rw [← Option.some.inj e];exact .inr ⟨h,rfl⟩
      intro;contradiction
    intro;contradiction
  rintro (rfl|⟨rfl,rfl⟩) <;> rfl

abbrev row (m : Bool) (s : Forward) (n : ℕ) (c : Column) :=
  gather s c (fun e _ => read m (s ++ [some n]) (n+1) e.2.cols)

theorem gather_names (s : Forward) (n : ℕ) (c : Column)
    (h : ∀ e ∈ c, (read false (s ++ [some n]) (n+1) e.2.cols).2 =
      (scan (s.length+1) e.2.cols).map plain) :
    (row false s n c).2 = (c.flatMap fun e => scan (s.length+1) e.2.cols).map plain := by
  induction c with
  | nil => rfl
  | cons e es ih =>
    simp only [row,gather_cons,List.flatMap_cons,List.map_append,h e (.head _)]
    rw [show (gather _ _ _).2 = _ from ih (fun a l => h a (.tail _ l))]

theorem read_names (s : Forward) (n : ℕ) (cs : List Column) :
    (read false s n cs).2 = (scan s.length cs).map plain := by
  induction cs using (measure mass).wf.induction generalizing s n with
  | h cs ih =>
    rw [unfold_scan]
    cases cs with
    | nil => rw [read_nil];rfl
    | cons c cs =>
      rw [read_cons,trigger_false,R5ZBTZone.step]
      cases e : port c with
      | some p =>
        have z := segment_mass p cs;have l := rest_lt c cs
        have k : mass (cs.dropWhile (stays p)) < mass (c::cs) := by omega
        obtain rfl := port_iff.mp e
        dsimp only
        rw [ih _ k,skip,List.length_append,List.length_replicate,List.length_cons,
          show s.length + ((segment p cs).length+1) = s.length+1+(segment p cs).length by omega];rfl
      | none =>
        have h := gather_names s n c (fun a l => by
          rw [ih _ (inner_lt l cs),List.length_append,List.length_singleton])
        unfold row at h
        dsimp only
        rw [ih _ (rest_lt c cs),List.length_append,List.length_singleton,h,List.map_append]

theorem zones_names (d : Forest) : (zones d).2 = (names d).map plain := read_names [] 0 ([]::d.cols)

theorem values_eq (d : Forest) : values d = names d := by
  rw [values,zones_names,List.map_map];exact List.map_id _

theorem native (h : Supplied d) : Codec.Native B (values d) := by
  rw [values_eq];intro v m
  obtain ⟨x,rfl⟩ := standard h _ m
  exact ⟨x,rfl⟩

theorem support_eq (d : Forest) : Codec.forests.directory (values d) = atoms d := by
  rw [values_eq];rfl

end R5ZZoneBTRun
