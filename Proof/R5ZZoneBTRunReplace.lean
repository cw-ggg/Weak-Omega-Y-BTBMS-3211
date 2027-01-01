import R5ZZoneBTRunAgain

/-! 从实际栈递归获得换值、重提取、还原与精确支撑。 -/
set_option maxHeartbeats 1800000
namespace R5ZZoneBTRun
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.Phys R5ZFan R5ZSupportBT R5ZBTZone R5ZBTMaterial
open R5Z.Cantor (B Codec)

variable {d y : Forest} {vs : List Forest}

def Regular (d : Forest) := Safe false [some 0] 1 d.cols

theorem root_link : Link [some 0] [some 0] id :=
  ⟨fun _ _ => rfl,fun _ _ _ _ g => g⟩

theorem zones_eq (d : Forest) : zones d =
    (.keep .nil (read false [some 0] 1 d.cols).1,(read false [some 0] 1 d.cols).2) := by
  change read false [] 0 ([]::d.cols) = _
  rw [read];rfl

theorem len (d : Forest) : (values d).length = (read false [some 0] 1 d.cols).2.length := by
  rw [values,List.length_map,zones_eq]

theorem Regular.install (u : Regular d) : R5ZZoneBTRun.install false (zones d) = some (fullHead d) := by
  have s : Safe false [] 0 (fullHead d).cols := .keep rfl (by simp) (by simp) u
  have g := s.backward [] rfl empty_inverse []
  rw [List.append_nil] at g
  change finish (write [] 0 (zones d).1 (zones d).2) = _
  change write [] 0 (zones d).1 (zones d).2 = _ at g
  rw [g];rfl

structure Changed (d : Forest) (vs : List Forest) (y : Forest) : Prop where
  run : replace d vs = some y
  regular : Regular y
  body : (zones y).1 = (zones d).1
  values : R5ZZoneBTRun.values y = vs
  support : atoms y = Codec.forests.directory vs
  back : replace y (R5ZZoneBTRun.values d) = some d

theorem Regular.again (u : Regular d) (h : Good vs) (z : vs.length = (values d).length) :
    ∃ y, Changed d vs y := by
  rw [len] at z
  obtain ⟨ds,a,_,e⟩ := Safe.replay u _ _ root_link vs h z
  let y := Tree.node ds
  have r : Regular y := a
  have f : zones y = ((zones d).1,vs.map plain) := by
    rw [zones_eq,zones_eq];unfold y;rw [Tree.cols,e]
  have v : values y = vs := by simp only [values,f,List.map_map];exact List.map_id _
  have j : (zones y).1 = (zones d).1 := by rw [f]
  refine ⟨y,?_,r,j,v,by rw [← support_eq,v],?_⟩
  · rw [replace,← f,r.install];rfl
  rw [replace,j,zones_plain,Prod.mk.eta,u.install];cases d;rfl

theorem again (u : Supplied d) (h : Good vs) (z : vs.length = (values d).length) :
    ∃ y, Changed d vs y := Regular.again (safe u) h z

theorem again_of_run (u : Supplied d) (h : Good vs) (z : vs.length = (values d).length)
    (e : replace d vs = some y) : Changed d vs y := by
  obtain ⟨x,a⟩ := again u h z
  obtain rfl := Option.some.inj (a.run.symm.trans e)
  exact a

theorem positive (d : Forest) : Good (values d) := by
  rw [values_eq]
  suffices ∀ (cs : List Column) (r : ℕ), Good (scan r cs) from this _ 0
  intro cs
  induction cs using (measure mass).wf.induction with
  | h cs ih =>
    intro r x h
    rw [unfold_scan] at h
    cases cs with
    | nil => contradiction
    | cons c cs =>
      rw [R5ZBTZone.step] at h
      cases e : port c with
      | none =>
        rw [e] at h
        rcases List.mem_append.mp h with q|q
        · obtain ⟨a,l,v⟩ := List.mem_flatMap.mp q
          exact ih _ (inner_lt l cs) _ _ v
        exact ih _ (rest_lt c cs) _ _ q
      | some p =>
        rw [e] at h
        rcases List.mem_cons.mp h with rfl|g
        · rw [value_eq];exact ⟨_,rfl⟩
        have := segment_mass p cs;have := rest_lt c cs
        have k : mass (cs.dropWhile (stays p)) < mass (c::cs) := by omega
        exact ih _ k _ _ g

end R5ZZoneBTRun
