import R5ZStableLineYCheck
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace R5ZStableLineY
open R5Z R5ZStableScanY R5ZHeadWF R5ZStableY R5ZTipStruct
open BTBMS (Forest)

/-- 任意非空非增级数，允许相等，含零级和所有双宿主。 -/
theorem family (ds : List ℕ) (ne : ds ≠ []) (h : ds.Pairwise (· ≥ ·))
    (r : Y → Option Forest) (q : Forest → Option Y) (m : ℕ) :
    let w := 4 :: ds.map (· + 8)
    yFace.Fin w ∧ stable w = true ∧
    read w = some (ds.map tip) ∧ writeY (ds.map tip) = some w ∧
    checkedWrite (ds.map tip) = some w ∧
    resolveTrees yCodec bCodec (go r) w 5 (ds.map tip) = some ([],ds.map other) ∧
    forest bCodec yCodec (back q) m 5 (ds.map other) = some ([],ds.map tip) ∧
    (forest bCodec yCodec (back q) m 5 (ds.map other)).bind (fun z => writeY z.2) = some w := by
  intro w
  obtain ⟨f,k⟩ := (lifted ds h).domain (by simpa)
  have u := tip_inverse ds h
  rw [write_tip,Option.bind_some] at u
  obtain ⟨e,v⟩ := exchange r q w m ds
  exact ⟨f,k,u,write_tip ds,checked_iff.mpr ⟨write_tip ds,u⟩,e,v,by rw [v];exact write_tip ds⟩

theorem line (d : ℕ) :
    read [4,d+9] = some [unitTree [] [1] d] ∧ writeY [unitTree [] [1] d] = some [4,d+9] ∧
    checkedWrite [unitTree [] [1] d] = some [4,d+9] :=
  ⟨line_read d,write_tip [d+1],checked_iff.mpr ⟨write_tip [d+1],line_read d⟩⟩

theorem eight : yFace.Fin [4,8] ∧ stable [4,8] = true ∧
    read [4,8] = some [tree 0 0] ∧ writeY [tree 0 0] = some [4,8] ∧
    checkedWrite [tree 0 0] = some [4,8] := by
  obtain ⟨f,h,a,b,c,_⟩ := family [0] (by decide) (by simp) (fun _ => none) (fun _ => none) 0
  exact ⟨f,h,a,b,c⟩

/-- 写出并不能推出可读。严格递增的两根不再占两个物理段。 -/
theorem unchecked : writeY [tip 0,tip 1] = some [4,8,9] ∧
    read [4,8,9] = none ∧ checkedWrite [tip 0,tip 1] = none := by
  have e : writeY [tip 0,tip 1] = some [4,8,9] := write_tip [0,1]
  have k : read [4,8,9] = none := by
    have z : R5ZStableEntryY.visibleRoots [4,8,9] = [3] := rfl
    have a : lower [1,2,4,8,9] 3 = none := rfl
    rw [R5ZStableScanY.read,z,List.mapM_cons,child,show R5ZZoneYRun.fullHead [4,8,9] = [1,2,4,8,9] from rfl]
    rw [show amount [1,2,4,8,9] 3 = some (0,0) from rfl,a];rfl
  exact ⟨e,k,by simp [checkedWrite,e,k]⟩

theorem payment_guards : put (plain []) = none ∧ allocate [(1,empty)] = none ∧
    allocate [(0,empty),(0,empty)] = none ∧
    add [cap 1,leaf 1 2,leaf 1 1] [leaf 1 2] = [cap 1,leaf 1 2,leaf 1 2] := by
  exact ⟨rfl,rfl,rfl,rfl⟩
end R5ZStableLineY
