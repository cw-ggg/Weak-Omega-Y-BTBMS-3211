import R5ZRaiseImageBTShape
set_option maxHeartbeats 2100000
namespace R5ZRaiseImageBT
open BTBMS R5ZFan R5ZSupportBT R5ZBTZone R5ZZoneBTRun
open R5ZRaisedBT R5ZRaiseDescBT
open R5ZTreeBT (book depth raiseHead)
open R5Z.Cantor hiding pair
open R5Z.Cantor.Codec (forests forests_ok forest_ready)
open R5ZRenameBT (On Graph Result)
variable {d e y z : Forest} {S : List Forest} {w : List Forest} {b : Book}
variable {ls : List Layer} {xs ys : List Forest}

theorem paired_unique (q : Legal b) (h : Paired (Charged b) ls xs) (g : Paired (Charged b) ls ys) :
    xs = ys := by
  induction h generalizing ys with
  | nil => cases g;rfl
  | @cons l x ls xs p _ ih =>
    cases g with
    | @cons y _ _ _ b k =>
      have j := (price_order q.order).order p.1 b.1
      have e := (price_order q.order).order b.1 p.1
      congr 1
      · exact le_antisymm (le_of_not_gt (fun h => h.not_gt (j.mp (e.mpr h))))
          (le_of_not_gt (fun h => h.not_gt (e.mp (j.mpr h))))
      exact ih k

abbrev SafeHead (d : Forest) := Safe true [none,some 0] 1 d.cols.tail

theorem safe_pack (u : SafeHead d) (r : Paired (Charged b) (lifted d).2 xs) :
    ∃ y, pack d xs = some y ∧ y = fullHead (dropBase y) ∧ AtRoot (Charged b) d y := by
  have i : Inverse [some 0] [0] := empty_inverse.push
  obtain ⟨ds,m,t⟩ := written u start_link rfl i r
  specialize t []
  rw [List.append_nil,List.length_singleton] at t
  refine ⟨.node ([]::ds),?_,rfl,m⟩
  change finish ((write [0] 1 (read true [none,some 0] 1 d.cols.tail).1 (xs.map plain)).bind
    (fun q => some ([]::q.1,q.2))) = _
  rw [t];rfl

theorem fill_table {x : R5WReselectReview.Cut} (s : Strong x.val.val)
    (ok : ∀ l ∈ ls, Solid l) (z : ls.length = (vals x.val.val).length) :
    ∃ cs, SafeHead (.node (doubleRoot::cs)) ∧ lifted (.node (doubleRoot::cs)) =
      ((extractZones false x.val.val).1,ls) ∧ pack (.node (doubleRoot::cs)) (vals x.val.val) = some x.val.val := by
  have u := (real s).1
  have start : x.val.val = fullHead (dropBase x.val.val) := by
    conv_lhs => rw [← R5ZPaste.node_cols x.val.val,(regular_tail s).1]
    rfl
  obtain ⟨p,_,_,j⟩ := original_run u (clear_body _)
  rw [decode_encode start] at p j
  have a : vals x.val.val = values (rebuildHead x.val.val) := by
    rw [vals,j,List.map_map];exact List.map_id _
  rw [a] at z ⊢
  have len : ls.length = (lifted (rebuildHead x.val.val)).2.length := by
    rw [layers u (clear_body _),List.length_map,z]
  have link : Link [none,some 0] [none,some 0] id := ⟨fun _ _ => rfl,fun _ _ _ _ h => h⟩
  obtain ⟨cs,r,_,k⟩ := fill (promo_safe u) _ _ link (by simp [NoZero,Live]) (by decide) _ ok len
  have eq : lifted (.node (doubleRoot::cs)) = ((lifted (rebuildHead x.val.val)).1,ls) := by
    unfold lifted extractZones;dsimp only [if_true,Tree.cols,List.tail_cons];rw [k];rfl
  obtain ⟨y,t,h,_⟩ := lift_again u (positive _) (by rw [layers u (clear_body _),List.length_map])
  obtain rfl := Option.some.inj (p.symm.trans t)
  refine ⟨cs,r,by rw [eq,h],?_⟩
  rw [pack,eq];exact p

theorem head_back {cs : List Column} (r : SafeHead (.node (doubleRoot::cs))) :
    install true (lifted (.node (doubleRoot::cs))) = some (.node (doubleRoot::cs)) := by
  have a := r.backward _ rfl start_inverse []
  rw [List.append_nil] at a
  let z := read true [none,some 0] 1 cs
  change (finish (write [1] 2 z.1 z.2)).map (fun f => Tree.node (doubleRoot::f.cols)) = _
  change write [1] 2 z.1 z.2 = _ at a
  rw [a];rfl
end R5ZRaiseImageBT
