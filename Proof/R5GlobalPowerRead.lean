import R5GlobalPowerOrd

/-! 直接反解弱词与森林。先移除两列，调用给定程序，再核对原输入。 -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
namespace R5Global.Power
open R5Translator (Translation EqualRank)
open R5Series.Figure (Data)
open OmegaY.Expansion.Dynamics (GeneratedExpr)
open BTBMS (Tree Forest)
open BTBMS.Scan (shift treeMap_map treeMap_id treeMapCols_eq_map treeMapCol_eq_map)
variable {p : Data} {s : List ℕ} {x : Forest} {K : ℕ}

def tag (w : List ℕ) := w[1]?.getD 0 - 4

def Can (s : List ℕ) := Window (tag s) s

instance (s : List ℕ) : Decidable (Can s) := by unfold Can Window Atom;infer_instance

def pullY (w : List ℕ) : List ℕ := w.take 2 ++ (w.drop 4).map Nat.pred

def pullB (x : Forest) : Forest := Tree.map (fun a => a-2) (.node ([] :: x.cols.drop 3))


theorem lengthY (e : EqualRank s x) (w : Window K s) : 2 ≤ s.length := by
  obtain ⟨u,_,rfl,_⟩ := e
  obtain ⟨_,a⟩ := span w
  have m := congrArg List.length (header a).2
  simp only [List.length_take,List.length_cons,List.length_nil] at m;omega

theorem unY (l : 2 ≤ s.length) : pullY (liftY s) = s := by
  have w : (s.take 2 ++ [2,s[1]?.getD 0+2]).length = 4 := by
    rw [List.length_append,List.length_take,min_eq_left l];rfl
  rw [pullY,liftY,List.take_append_of_le_length (by omega : 2 ≤ (s.take 2 ++ [2,s[1]?.getD 0+2]).length),
    List.take_append_of_le_length (by rw [List.length_take];omega),List.take_take,min_self,
    List.drop_append_of_le_length w.ge,List.drop_eq_nil_of_le w.le,List.nil_append,List.map_map,
    show Nat.pred ∘ Nat.succ = id from rfl,List.map_id,List.take_append_drop]

theorem headB (e : EqualRank s x) (w : Window K s) : ∃ cs, x = .node ([] :: cs) := by
  obtain ⟨u,b,rfl,rfl,r⟩ := e
  have q := (atom_iff _).mp w.1
  rw [r] at q
  obtain ⟨⟨cs,h⟩,_⟩ := (Ordinary.clean_iff b).mpr q
  rw [R5PointAnchor.code,R4Validity.columns] at h
  generalize b.val.val = f at h ⊢
  obtain ⟨l⟩ := f
  cases l with
  | nil => contradiction
  | cons c l =>
    rw [Tree.cols,List.map_cons] at h
    rw [(R4Validity.col_nil _).mp (List.cons.inj h).1];exact ⟨_,rfl⟩

theorem unB (e : EqualRank s x) (w : Window K s) : pullB (liftB K x) = x := by
  have h : Tree.map (fun a => a-2) (shift 0 2 x) = x := by
    rw [shift,treeMap_map]
    have f : (fun a => a-2) ∘ BTBMS.shiftVal 0 2 = id := by funext a;simp [BTBMS.shiftVal]
    rw [f,treeMap_id]
  have a : shift 0 2 x = .node ([] :: (shift 0 2 x).cols.tail) := by
    obtain ⟨_,r⟩ := headB e w
    rw [r,shift,Tree.map,treeMapCols_eq_map,List.map_cons,treeMapCol_eq_map];rfl
  change Tree.map (fun a => a-2) (.node ([] :: (shift 0 2 x).cols.tail)) = x
  rw [← a];exact h

theorem lengths (e : EqualRank p.1 p.2) (w : Can p.1) :
    (lift p).1.length = p.1.length+2 ∧ (lift p).2.cols.length = p.2.cols.length+2 := by
  have m := lengthY e w
  obtain ⟨cs,h⟩ := headB e w
  have z : (stamp (p.1[1]?.getD 0-4)).2.cols.length = 2 := rfl
  simp only [lift,liftY,liftB,List.length_append,List.length_take,List.length_map,List.length_drop,
    Tree.cols,h,shift,Tree.map,treeMapCols_eq_map,List.length_tail,List.length_cons,List.length_nil] at *
  constructor <;> omega

variable (g : Translation)

def Step (p : Data) := ∃ a, p = lift a ∧ Can a.1 ∧ g.toOrdinary a.1 = some a.2

def forward (w : List ℕ) : Option Forest := do
  let a := pullY w
  if Can a ∧ liftY a = w then
    let z ← g.toOrdinary a
    some (liftB (tag a) z)
  else none

def backward (z : Forest) : Option (List ℕ) := do
  let y := pullB z
  let a ← g.toWeak y
  if Can a ∧ liftB (tag a) y = z then some (liftY a) else none

theorem forward_iff : forward g s = some x ↔ Step g (s,x) := by
  constructor
  · unfold forward;dsimp only;split
    · next a =>
      intro h
      obtain ⟨b,e,k⟩ := Option.bind_eq_some_iff.mp h
      exact ⟨(pullY s,b),Prod.ext a.2.symm (Option.some.inj k).symm,a.1,e⟩
    simp
  rintro ⟨⟨u,b⟩,e,a,h⟩
  change g.toOrdinary u = some b at h
  change Can u at a
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
  simp [forward,unY (lengthY (g.sound h) a),a,h,tag]

theorem backward_iff : backward g x = some s ↔ Step g (s,x) := by
  constructor
  · intro h
    obtain ⟨u,e,k⟩ := Option.bind_eq_some_iff.mp h
    split at k
    · next a =>
      exact ⟨(u,pullB x),Prod.ext (Option.some.inj k).symm a.2.symm,a.1,(g.inverse _ _).mpr e⟩
    contradiction
  rintro ⟨⟨u,b⟩,e,a,h⟩
  change g.toOrdinary u = some b at h
  change Can u at a
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
  have q := unB (g.sound h) a
  change pullB (liftB (tag u) b) = b at q
  change backward g (liftB (tag u) b) = some (liftY u)
  simp [backward,q,(g.inverse _ _).mp h,a]

def raise : Translation where
  toOrdinary := forward g
  toWeak := backward g
  inverse _ _ := (forward_iff g).trans (backward_iff g).symm
  sound := by
    intro w z e
    obtain ⟨p,k,q,r⟩ := (forward_iff g).mp e
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj k
    exact (sound (p:=p) (g.sound r) q).1

end R5Global.Power
