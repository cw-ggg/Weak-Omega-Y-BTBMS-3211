import R5ZZoneBTRunPromote

/-! 两种安装共享骨架。低片编码为任意正普通名后，普通扫描恰好恢复同一骨架。 -/
set_option maxHeartbeats 1800000
namespace R5ZZoneBTRun
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5ZFan R5ZSupportBT R5ZBTZone R5ZBTMaterial
variable {d : Forest} {vs : List Forest}

def lifted (d : Forest) := extractZones true d

def pack (d : Forest) (vs : List Forest) := install false ((lifted d).1,vs.map plain)

def restore (y : Forest) (ws : List Layer) := install true ((extractZones false y).1,ws)

theorem start_inverse : Inverse [none,some 0] [1] := by
  intro p q h
  have l : p < 2 := (List.getElem?_eq_some_iff.mp h).1
  rcases (show p = 0 ∨ p = 1 by omega) with rfl|rfl <;> simp_all

theorem lift_back (u : Supplied d) : install true (lifted d) = some d := by
  have a := (promo_safe u).backward _ rfl start_inverse []
  rw [List.append_nil] at a
  let z := read true [none,some 0] 1 d.cols.tail
  change (finish (write [1] 2 z.1 z.2)).map (fun f => Tree.node (doubleRoot::f.cols)) = _
  change write [1] 2 z.1 z.2 = _ at a
  rw [a]
  obtain ⟨cs,h⟩ := (R5ZPaste.supplied_iff.mp u).1.start
  change some (Tree.node (doubleRoot::d.cols.tail)) = _
  rw [h,List.tail_cons,← h];cases d;rfl

theorem start_link : Link [none,some 0] [some 0] (·-1) := by
  have one (i : ℕ) (h : Live [none,some 0] i) : i = 1 := by
    have l : i < 2 := h.lt
    obtain ⟨v,e⟩ := h
    rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl <;> simp_all
  constructor
  · intro p h;rw [one p h];rfl
  intro p q a b l;rw [one p a,one q b] at l;omega

theorem lift_again (u : Supplied d) (h : Good vs) (l : vs.length = (lifted d).2.length) :
    ∃ y, pack d vs = some y ∧ extractZones false y = ((lifted d).1,vs.map plain) ∧
      values (dropBase y) = vs ∧ atoms (dropBase y) = R5Z.Cantor.Codec.forests.directory vs ∧
      restore y (lifted d).2 = some d := by
  obtain ⟨cs,s,_,e⟩ := (promo_safe u).replay _ _ start_link vs h l
  let a := Tree.node cs
  have r : Regular a := s
  have f : zones a = ((lifted d).1,vs.map plain) := by
    rw [zones_eq];unfold a;rw [Tree.cols,e];rfl
  have z : values a = vs := by simp only [values,f,List.map_map];exact List.map_id _
  refine ⟨fullHead a,?_,f,z,?_,?_⟩
  · rw [pack,← f,r.install]
  · change atoms a = _;rw [← support_eq,z]
  change install true ((zones a).1,(lifted d).2) = _
  rw [f];exact lift_back u
end R5ZZoneBTRun
