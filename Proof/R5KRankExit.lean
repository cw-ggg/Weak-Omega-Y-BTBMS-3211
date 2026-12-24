import R5KRankWindow

/-! Same-exit comparison in the real blocks, with undefined exits included. -/
set_option autoImplicit false
namespace R5KRank
open BTBMS BTBMS.Scan BTBMS.Closure R4Forest

def blockKey (E : Forest) (a : ColAddr) (n : Nat) : Key := relKey (a.num 0) (residual E a n)

theorem shift_bound {X Y : Forest} {a t : Nat} (le : a ≤ t)
    (h : X < shift a (t-a) Y) : relKey t X < relKey a Y := by
  have same : relKey t (shift a (t-a) Y) = relKey a Y := by
    have e := kappa_eq_E3 a (t-a) 1 a (Or.inr le_rfl) Y
    rw [kappa_fix _ _ _ _ le_rfl,Nat.one_mul,Nat.add_sub_of_le le] at e
    exact e.symm
  exact ((relKey_lt_iff t _ _).mpr h).trans_eq same

/-- Cap the consumed prefix by an earlier sender. The only comparison input is
that an existing next parent is strictly earlier than the sender. -/
theorem cap_lt (F : Exit) (std : IsStd F.E) {x : Nat} (path : F.reaches F.m x)
    (low : ∀ q, F.target = some q → q < x) {a : ColAddr} (ha : F.c.resolve 0 x = some a) :
    blockKey F.E F.c (F.k+1) < blockKey F.E a (cursor (actualKeys F.E a) F.query) := by
  obtain ⟨up,v,success,_⟩ := Cap.construction F std path low
  obtain ⟨o,ho,_,under,_⟩ := actual_sender F (F.nest path)
  obtain rfl := Option.some.inj (ho.symm.trans ha)
  have ⟨sd,rd,hs,hr,defined,_⟩ := success
  obtain ⟨cur,keep⟩ := Cap.cursor_eq F path up hr defined
  have sdEq := Option.some.inj (hs.symm.trans (stopData_litCap up))
  subst sd
  have eq : rd.col = o := Option.some.inj ((rootData_spec hs hr).1.symm.trans ho)
  subst o
  obtain ⟨Y,lowY,highY,tail⟩ := window F.src up hs hr under keep
  obtain ⟨sd',rd',hs',hr',_,lt⟩ := success_down_G7 v success highY
  have eq' := Option.some.inj (hr'.symm.trans hr)
  subst rd'
  rw [hs] at hs'; cases hs'
  have comp := lt_of_le_of_lt lowY lt
  rw [filling_identity v hs hr,slice_split F.src F.col (F.k+1)] at comp
  have plain := (diamond_lt_diamond_iff_G7 _ (X := residual F.E F.c (F.k+1))
    (X' := shift x (F.c.num 0 - x) (rootTail (context (Cap.close F x) (Cap.data F x) Y)
      rd rd.cursor)) (by simp [residual,rtF_G5,Tree.cols]) (by
        simp [rootTail,ker_shift_node,Tree.cols])).mp comp
  rw [blockKey,blockKey,← cur, ColAddr.resolve_num ho]
  exact shift_bound (ColAddr.resolve_lt ho).le (plain.trans_le (shift_le_shift_D3 _ _ tail))

/-- Reply equality handles both a real parent and exhaustion of both root rows. -/
theorem same_exit (F : Exit) (std : IsStd F.E) {x : Nat} (path : F.reaches F.m x)
    (out : F.reply x = F.target) {a : ColAddr} (ha : F.c.resolve 0 x = some a) :
    blockKey F.E F.c (F.k+1) < blockKey F.E a (cursor (actualKeys F.E a) F.query) := by
  apply cap_lt F std path _ ha
  intro q hq
  exact edge_lt F.src.1 ((edge_iff ..).mpr (out.trans hq))

end R5KRank
