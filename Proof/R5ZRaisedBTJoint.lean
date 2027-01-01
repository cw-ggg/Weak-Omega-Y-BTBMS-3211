import R5ZRaisedBTStrong
set_option maxHeartbeats 2100000
namespace R5ZRaisedBT
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.Phys R5ZFan R5ZSupportBT R5ZBTZone R5ZZoneBTRun R5Z.Cantor
open R5Z.Cantor.Codec (forests forest_ready)
open R5ZTreeBT (packet depth book lowerHead raiseHead promote_run)
variable {n : ℕ} {ws us : List Layer} {xs : List Forest} {b : Book} {d e y z : Forest}

structure Raised (b : Book) (d y : Forest) : Prop where
  order : Named.BookOrder forests B b
  block : Supplied d
  start : y = fullHead (dropBase y)
  align : AtRoot (Charged b) d y
  lower : lowerHead (depth d) b y = some d

theorem Paired.good (r : Paired (Charged b) ws xs) : Good xs := by
  intro x m;obtain ⟨_,_,g⟩ := Table.memberRight r m;exact g.2

theorem Paired.back (r : Paired (Charged b) ws xs) : Named.demote forests b xs = some (ws.map packet) := by
  apply Table.map_iff.mpr
  induction r with
  | nil => exact .nil
  | cons k _ ih => exact .cons k.1.back ih

theorem mount (q : Named.BookOrder forests B b) (u : Supplied d)
    (r : Paired (Charged b) (lifted d).2 xs) : ∃ y, pack d xs = some y ∧ Raised b d y := by
  obtain ⟨y,h,t,_,_,k⟩ := lift_again u r.good r.length_eq.symm
  obtain ⟨a,g⟩ := installed u r h
  refine ⟨y,h,q,u,a,g,?_⟩
  have f : (extractZones false y).2.map Layer.val = xs := by rw [t];simp only [List.map_map];exact List.map_id _
  rw [lowerHead,f,R5ZTreeBT.demote,r.back,Option.map_some,← R5ZTreeBT.packets,R5ZTreeBT.back_packets u,Option.bind_some,k]

theorem raise (u : Supplied d) : ∃ y, raiseHead d = some y ∧ Raised (book d) d y := by
  obtain ⟨q,xs,h,r⟩ := (batch u).run
  obtain ⟨y,g,a⟩ := mount q u r
  exact ⟨y,by change (prices _ _).bind _ = _;rw [h,Option.bind_some,g],a⟩

theorem Raised.strong (v : Raised b d y) (h : RealHead d) : Strong y ∧ (y = rootBT ↔ d.cols.tail = []) :=
  R5ZRaisedBT.strong h v.start v.align

theorem Raised.compare (v : Raised b d y) (w : Raised b e z) : d < e ↔ y < z := by
  have k := (compare_all (price_order v.order) v.align start_link w.align).lt
  rw [R5ZTreeBT.tails_lt v.block.1 w.block.1,k]
  conv_rhs => rw [v.start,w.start,fullHead,fullHead,board_lt,dropBase,dropBase,Tree.cols,Tree.cols]
  simp [board]

def common (d e : Forest) := directory (max (depth d) (depth e)) ((lifted d).2 ++ (lifted e).2)

def joint (d e : Forest) : Option (Forest × Forest) := do
  let xs ← prices (max (depth d) (depth e)) ((lifted d).2 ++ (lifted e).2)
  let y ← pack d (xs.take (lifted d).2.length)
  let z ← pack e (xs.drop (lifted d).2.length)
  return (y,z)

theorem joint_run (u : Supplied d) (v : Supplied e) : ∃ y z, joint d e = some (y,z) ∧
    Raised (common d e) d y ∧ Raised (common d e) e z ∧ (d < e ↔ y < z) := by
  obtain ⟨q,xs,h,r⟩ := ((batch u).add (batch v)).run
  obtain ⟨ys,zs,rfl,a,g⟩ := split r
  obtain ⟨y,t,w⟩ := mount q u a
  obtain ⟨z,k,l⟩ := mount q v g
  refine ⟨y,z,?_,w,l,w.compare l⟩
  simp only [joint,h,Option.bind_eq_bind,Option.bind_some,a.length_eq,List.take_left,List.drop_left,t,k];rfl
end R5ZRaisedBT
