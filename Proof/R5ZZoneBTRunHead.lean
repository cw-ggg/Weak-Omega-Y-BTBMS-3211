import R5ZZoneBTRunScope

/-! 实头只用到字母的供应，故结论也适用于未剥去低孩子的字母。 -/
set_option maxHeartbeats 1800000
namespace R5ZZoneBTRun
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.Phys R5ZFan R5ZSupportBT R5ZBTZone R5ZBTMaterial
open TBMSY.BTBMS.NER.Raw.Scope (ok_cons generated_ok)

variable {d : Forest}

def RealHead (d : Forest) : Prop := Supplied d ∧ bare 1 ∉ d.cols.tail ∧ pair 1 ∉ d.cols.tail

theorem safe (u : Supplied d) : Safe false [some 0] 1 d.cols := by
  obtain ⟨db,x,y,h⟩ := R5ZPaste.supplied_iff.mp u
  obtain ⟨cs,t⟩ := db.start
  let b := x.val.val.cols.length-1
  have w : x.val.val.cols.length = 1+b := by
    have l := width_pos (R5Global.Ordinary.positive ((strong_raw _).mp h.1).1)
    unfold b;omega
  have e : y.val.val.cols = x.val.val.cols ++ moved b (doubleRoot :: cs) := by
    rw [h.2.2,adjoin,Tree.cols,← t];cases d;rw [ker_shift_node];rfl
  obtain ⟨A,a,r⟩ := scope_split (F:=y.val.val) (generated_ok (R5PointAnchor.gen y))
    (bs:=x.val.val.cols) (c:=doubleRoot) (cs:=moved b cs) e
  rw [Nat.zero_add,w] at a r
  have sc : Scope b A 0 (1+b) (doubleRoot :: cs) := by
    rw [Scope, moved, List.map_cons,R4Validity.enc_node,List.map_cons,ok_cons]
    rw [R4Validity.enc_node] at r;exact ⟨a,r⟩
  rw [t]
  refine run_safe (v:=[]) h sc ?_ ?_ rfl _
  · rintro c ds g p _ l
    obtain ⟨rfl,_⟩ := List.cons.inj g
    change seen b p ≤ 1 at l
    have z : p = 0 := by simp only [seen,raised,shiftVal] at l;split at l <;> omega
    rw [z];exact ⟨0,rfl⟩
  intro i w a
  have eq : d = .node (doubleRoot::cs) := by rw [← t];cases d;rfl
  rw [eq];exact fuel_enough (Nat.lt_succ_self _) a

theorem full_safe (u : Supplied d) : Safe false [] 0 (fullHead d).cols :=
  .keep rfl (by simp) (by simp) (safe u)

theorem empty_inverse : Inverse [] [] := by intro p q e;simp at e

theorem install_extract (h : Supplied d) : install false (zones d) = some (fullHead d) := by
  have g := (full_safe h).backward [] rfl empty_inverse []
  rw [List.append_nil] at g
  change finish (write [] 0 (zones d).1 (zones d).2) = _
  change write [] 0 (zones d).1 (zones d).2 = _ at g
  rw [g];rfl

theorem zones_plain (d : Forest) : (values d).map plain = (zones d).2 := by rw [values_eq,zones_names]

theorem identity (h : Supplied d) : replace d (values d) = some d := by
  rw [replace,zones_plain,Prod.mk.eta,install_extract h];cases d;rfl

end R5ZZoneBTRun
