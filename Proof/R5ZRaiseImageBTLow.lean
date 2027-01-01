import R5ZRaiseImageBTUnique
set_option maxHeartbeats 2100000
namespace R5ZRaiseImageBT
open BTBMS R5ZFan R5ZSupportBT R5ZBTZone R5ZZoneBTRun
open R5ZRaisedBT R5ZRaiseDescBT
open R5ZTreeBT (book depth raiseHead)
open R5Z.Cantor hiding pair
open R5Z.Cantor.Codec (forests forests_ok forest_ready)
open R5ZRenameBT (On Graph Result)
variable {d e y z : Forest} {S : List Forest} {w : List Forest} {b : Book}

/-- 无高名时，解码深度等于实际普通片数，不是标签数。 -/
theorem plain_depth (u : Supplied d) (c : ClearPairs d.cols.tail) : depth d = (values d).length := by
  rw [R5ZTreeBT.depth,layers u c,List.map_map]
  generalize values d = xs
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.map_cons,List.sum_cons,ih,List.length_cons,Nat.add_comm];rfl

theorem from_table {x : R5WReselectReview.Cut} (s : Strong x.val.val) :
    RealHead (rebuildHead x.val.val) ∧
    atoms (rebuildHead x.val.val) = atoms (dropBase x.val.val) ∧
    (values (rebuildHead x.val.val)).length = (vals x.val.val).length := by
  have u := real s
  have r : x.val.val = fullHead (dropBase x.val.val) := by
    conv_lhs => rw [← R5ZPaste.node_cols x.val.val,(regular_tail s).1]
    rfl
  have c := clear_body x.val.val
  obtain ⟨g,_,_,j⟩ := original_run u.1 c
  obtain ⟨y,h,_,_,a,_⟩ := lift_again u.1 (positive _) (by rw [layers u.1 c,List.length_map])
  rw [decode_encode r] at g j
  obtain rfl := Option.some.inj (g.symm.trans h)
  rw [vals,j,List.length_map,List.length_map,a,support_eq];exact ⟨u,rfl,rfl⟩

theorem uncompress_head (v : Table.Valid B.score S) (t : Valid w)
    (a : atoms (dropBase (joinLetters w)) = labels S.length) :
    ∃ d, R5ZZoneBTRun.rename (forests.high S) (rebuildHead (joinLetters w)) = some d ∧
      RealHead d ∧ (book d).old = S ∧ (book d).high = [] ∧
      depth d = (vals (joinLetters w)).length ∧ raiseHead d = some (joinLetters w) ∧
      encode d = some w ∧ decode (vals (joinLetters w)).length (book d) w = some d := by
  obtain ⟨q,s,f⟩ := t.decode
  obtain ⟨x,m⟩ := R5ZPaste.check_iff.mp q
  have hx := from_table (x:=x) (by rwa [← m])
  rw [← m] at hx
  obtain ⟨d,r,u,c,b,l,k⟩ := expand v hx.1 (hx.2.1.trans a) (clear_body _)
  have z := books u.1 c
  have dep := (plain_depth u.1 c).trans (k.trans hx.2.2)
  obtain ⟨y,h,j⟩ := raise u.1
  have ay := decode_encode j.start
  have start : joinLetters w = fullHead (dropBase (joinLetters w)) := by
    rw [m];conv_lhs => rw [← R5ZPaste.node_cols x.val.val,(regular_tail (x:=x) (by rwa [← m])).1]
    rfl
  have eq := Option.some.inj ((raised_lower j c).symm.trans l)
  rw [eq,decode_encode start] at ay
  subst y
  have g := encode_iff.mpr ⟨u,_,h,R5ZRaiseNativeBT.interior j u,f⟩
  exact ⟨d,r,u,z.1.trans b,z.2,dep,h,g,by rw [← dep];exact (decoded g).2.2⟩

/-- 低册任给，支撑恰按使用的全部标签连续编号时的精确值域。 -/
theorem low_iff (w S : List Forest) :
    (∃! d, (book d).old = S ∧ (book d).high = [] ∧ encode d = some w) ↔
      Table.Valid B.score S ∧ Valid w ∧ atoms (dropBase (joinLetters w)) = labels S.length := by
  constructor
  · rintro ⟨d,⟨rfl,h,g⟩,_⟩
    obtain ⟨_,t,_,_,a,v⟩ := data_of_encode g
    rw [h,List.length_nil,Nat.add_zero] at a;exact ⟨v,t,a⟩
  rintro ⟨v,t,a⟩
  obtain ⟨d,_,_,b,c,_,_,g,_⟩ := uncompress_head v t a
  refine ⟨d,⟨b,c,g⟩,?_⟩
  rintro e ⟨k,l,h⟩
  exact unique h g (congrArg₂ Named.Books.mk (l.trans c.symm) (k.trans b.symm))
end R5ZRaiseImageBT
