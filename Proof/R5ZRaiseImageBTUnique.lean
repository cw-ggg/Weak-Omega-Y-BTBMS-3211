import R5ZRaiseImageBTLabels
set_option maxHeartbeats 2100000
namespace R5ZRaiseImageBT
open BTBMS R5ZFan R5ZSupportBT R5ZBTZone R5ZZoneBTRun
open R5ZRaisedBT R5ZRaiseDescBT
open R5ZTreeBT (book depth raiseHead)
open R5Z.Cantor hiding pair
open R5Z.Cantor.Codec (forests forests_ok forest_ready)
open R5ZRenameBT (On Graph Result)
variable {d e y z : Forest} {S : List Forest} {w : List Forest} {b : Book}

/-- 书册和原词确定实头，比较两种深度时取共同的较大值。 -/
theorem data_of_encode (g : encode d = some w) : RealHead d ∧ Valid w ∧
    raiseHead d = some (joinLetters w) ∧ (extractZones false (joinLetters w)).1 = (lifted d).1 ∧
    atoms (dropBase (joinLetters w)) = labels ((book d).old.length + (book d).high.length) ∧
    Table.Valid B.score (book d).old := by
  obtain ⟨u,y,h,_,rfl⟩ := encode_iff.mp g
  obtain ⟨z,t,r⟩ := raise u.1
  obtain rfl := Option.some.inj (t.symm.trans h)
  obtain ⟨a,q,_,k,p⟩ := R5ZTreeBT.raise_lower u.1
  obtain rfl := Option.some.inj (q.symm.trans t)
  obtain ⟨m,f⟩ := R5ZRaiseNativeBT.read r u
  rw [f];exact ⟨u,m.1,t,k,p,r.order.old⟩

theorem recover_above {n : ℕ} (g : encode d = some w) (l : depth d ≤ n) :
    demoteWord n (book d) w = some d := by
  obtain ⟨u,_,q,k,_⟩ := data_of_encode g
  obtain ⟨_,xs,p,r⟩ := (batch u.1).run
  have e : R5ZTreeBT.promote d = some xs := p
  have t := ((recut_iff u.1).mpr q).2.1
  obtain rfl := Option.some.inj (t.symm.trans e)
  have back : ((lifted d).2.map R5ZTreeBT.packet).map (R5ZTreeBT.back n) = (lifted d).2 := by
    rw [List.map_map];apply Eq.trans _ (List.map_id _);apply List.map_congr_left
    intro a m
    rw [Function.comp_apply,R5ZTreeBT.back_eq ((R5ZTreeBT.depth_spec u.1 m).trans l),
      (R5ZTreeBT.prepared u.1 m).back,id_eq]
  rw [demoteWord,R5ZTreeBT.lowerHead,R5ZTreeBT.demote]
  have rev : Named.demote forests (book d) (vals (joinLetters w)) = some ((lifted d).2.map R5ZTreeBT.packet) := r.back
  unfold vals at rev
  rw [rev,Option.map_some,back,Option.bind_some,restore,k];exact lift_back u.1

theorem unique (g : encode d = some w) (h : encode e = some w) (a : book d = book e) : d = e := by
  have l := recover_above g (le_max_left (depth d) (depth e))
  rw [a] at l;exact Option.some.inj (l.symm.trans (recover_above h (le_max_right _ _)))

/-- 一般高册下逐个实际高名都满足同册严格界。 -/
theorem high_lt_word (g : encode d = some w) (a : e ∈ (book d).high) :
    RealHead e ∧ ∃ y z, joint e d = some (y,z) ∧ scanLetters y < scanLetters z := by
  have u := (data_of_encode g).1
  have f := R5ZTreeBT.book_real u.1 a
  obtain ⟨y,z,q,_⟩ := R5ZRaiseNativeBT.joint_total f u
  exact ⟨f,y,z,q,R5ZRaiseNativeBT.high_read u a q⟩
end R5ZRaiseImageBT
