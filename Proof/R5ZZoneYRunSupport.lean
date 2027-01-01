import R5ZZoneYRunRefill
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace R5ZZoneYRun
open R5Z R5Z.Letter R5Z.Letter.SupportY R5Z.Cantor R5Z.Cantor.Codec
variable {p : Bool} {m n x : ℕ} {pre w u v t r : Word} {ds ys : Blocks}

def zoneValue (a : ℕ × Word) := pack (1 :: 2 :: unbias a.1 a.2)

theorem ordinary_sweep (a : 4 ∈ pre) (b : Above 4 t) :
    values (sweep false n (fullHead pre) t) = (zones n pre t).map zoneValue := by
  induction n generalizing pre t with
  | zero => rfl
  | succ n ih =>
    cases t with
    | nil => rw [zones_succ,zoneStep];rfl
    | cons x t =>
      obtain ⟨m,o,q,h,_⟩ := owner_data a (b x List.mem_cons_self)
      rw [zones_succ,zoneStep,sweep_cons,o,q];simp only [limit, Bool.false_eq_true,if_false]
      have d : Above 4 t := fun _ k => b _ (.tail _ k)
      by_cases z : x = m+1
      · subst x;rw [if_pos le_rfl,if_pos rfl,List.map_cons]
        let v := t.takeWhile (· > m)
        let r := t.dropWhile (· > m)
        have e : v ++ r = t := List.takeWhile_append_dropWhile
        have y : Above 4 r := by rw [← e] at d;exact fun _ k => d _ (List.mem_append_right _ k)
        change lowIn m ((m+1) :: v) :: values (sweep false n (fullHead (pre ++ (m+1) :: v)) r) =
          zoneValue (m,v) :: _
        rw [ih (List.mem_append_left _ a) y]
        have k : unbias m ((m+1) :: v) = 2 :: unbias m v := by simp [unbias]
        rw [lowIn,k];rfl
      rw [if_neg (by omega : ¬x ≤ m+1),if_neg z];exact ih (List.mem_append_left [x] a) d

theorem names_eq (i : R5ZYZone.Internal w) : names w = (SupportY.scan w).map zoneValue := by
  obtain ⟨t,rfl,b⟩ := i.1
  obtain ⟨a,k⟩ := sweep_spec (pre:=[4]) (t:=t) i rfl List.mem_cons_self b (Nat.le_succ _) false
  have j := a.scan (n:=t.length) (by rw [k])
  rw [k] at j
  rw [names,at_four]
  change values (sweep false t.length (fullHead [4]) t) = _
  rw [j];exact ordinary_sweep List.mem_cons_self b

theorem support_exact (i : R5ZYZone.Internal w) :
    u ∈ supportLeaves w ↔ R5ZYZone.Actual w u := by
  rw [supportLeaves,names_eq i,directory,List.map_map,R5Z.Cantor.Table.inside]
  have e (m : ℕ) (t : Word) (a : (m,t) ∈ SupportY.scan w) :
      (words.read (zoneValue (m,t))).term = (logWord (1 :: 2 :: unbias m t)).term := by
    obtain ⟨s,q,r⟩ := i.zone (scan_zone a)
    have h := (pack_spec (R5ZYZone.shape a q) r).2.2
    rw [q] at h;exact h
  constructor
  · rintro ⟨x,b,h⟩
    obtain ⟨⟨m,t⟩,a,rfl⟩ := List.mem_map.mp b
    rw [Function.comp_apply,e _ _ a] at h;exact ⟨_,_,a,h⟩
  rintro ⟨m,t,a,h⟩
  exact ⟨_,List.mem_map_of_mem a,by rw [Function.comp_apply,e _ _ a];exact h⟩

theorem support_descent {s : OmegaY.Expansion.Dynamics.Expr} (a : Epsilon s) (q : Entry s ds)
    (b : w ∈ ds) (l : u ∈ supportLeaves w) : R5ZYZone.Descends ds w s u := by
  obtain ⟨m,t,k,y⟩ := (support_exact (R5ZYZone.member_internal (entry_spec a q).2.2.2 b)).mp l
  obtain ⟨v,e,_⟩ := R5ZYZone.restore ⟨_,(entry_spec a q).2.2.2,b⟩ k
  rw [← e] at y;exact R5ZYZone.log_descent a q b k e y

theorem Legal.positive {g : Zones} (a : Legal false pre g) : ∀ y ∈ values g, y ≠ [] := by
  induction a with
  | nil => simp [values]
  | keep _ _ _ ih => exact ih
  | @hole _ _ m _ _ a _ _ _ ih =>
    rw [values_hole,List.forall_mem_cons]
    exact ⟨mt (empty_iff a.point m).mpr (a.live (a.plain rfl)),ih⟩

theorem positive (i : R5ZYZone.Internal w) : ∀ y ∈ names w, y ≠ [] := by
  obtain ⟨g,e,a,_⟩ := actual i false
  rw [names,e];exact a.positive

theorem install_ordinary (i : R5ZYZone.Internal w) :
    install (extractZones (fullHead w)) = fullHead w := restore i false

theorem install_promoted (i : R5ZYZone.Internal w) :
    install (extractZones w true) true = w := by
  change dropBase (render (atHead true w)) = _
  rw [restore i];rfl

theorem native_names (i : R5ZYZone.Internal w) : Native Y (names w) := native i false

def replace (w : Word) (ys : Blocks) := dropBase (install (refill (extractZones (fullHead w)) ys))

theorem ordinary (i : R5ZYZone.Internal w) (l : (names w).length = ys.length) (b : Native Y ys)
    (z : ∀ y ∈ ys, y ≠ []) :
    extractZones (fullHead (replace w ys)) = refill (extractZones (fullHead w)) ys ∧
    body (atHead false (replace w ys)) = body (atHead false w) ∧
    names (replace w ys) = ys ∧ supportLeaves (replace w ys) = words.directory ys ∧
    replace (replace w ys) (names w) = w := by
  have f := fits_pos (g:=atHead false w) l b z
  obtain ⟨h,_,e⟩ := replace_data i f
  exact ⟨reextract i f,h,e,congrArg words.directory e,undo i f⟩

end R5ZZoneYRun
