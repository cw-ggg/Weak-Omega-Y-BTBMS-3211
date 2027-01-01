import R5ZRaiseJointBTRead
set_option maxHeartbeats 2200000
namespace R5ZRaiseJointBT
open BTBMS (Forest)
open R5ZFan R5ZSupportBT R5ZZoneBTRun R5ZRaisedBT R5ZRaiseImageBT
open R5ZTreeBT (book depth)
variable {b c : Book} {d e y z : Forest} {xs ys : List Forest}

/-- 实头和待检验候选共同拥有的那部分资料。 -/
structure Data (d : Forest) (b : Book) (xs : List Forest) : Prop where
  input : Input b xs
  actual : book d = b
  run : Batch (depth d) (lifted d).2
  skeleton : (lifted d).1 = (extractZones false (joinLetters xs)).1
  paired : Paired (Charged b) (lifted d).2 (vals (joinLetters xs))

theorem encoded (g : encode d = some xs) : Data d (book d) xs := by
  obtain ⟨u,_,t,k,_⟩ := data_of_encode g
  obtain ⟨_,a,r⟩ := raise u.1
  obtain rfl := Option.some.inj (a.symm.trans t)
  exact ⟨(of_encode g).1,rfl,batch u.1,k.symm,(R5ZRaiseTagsBT.scans r).2⟩

theorem candidate (u : Input b xs) (a : Candidate b xs d) : Data d b xs :=
  ⟨u,a.actual,batch_of_solid a.solid,a.skeleton,a.paired⟩

theorem Data.compare (u : Data d b xs) (v : Data e c ys) (j : joint d e = some (y,z)) :
    Readback b (unite b c) xs y ∧ Readback c (unite b c) ys z := by
  obtain ⟨a,t⟩ := extensions u.run v.run
  obtain ⟨_,_,p,r⟩ := (u.run.add v.run).run
  obtain ⟨us,vs,rfl,i,k⟩ := R5ZRaisedBT.split r
  simp only [joint,p,Option.bind_eq_bind,Option.bind_some,i.length_eq,List.take_left,List.drop_left,
    Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at j
  obtain ⟨_,l,_,m,rfl,rfl⟩ := j
  have eq := union u.run v.run
  rw [u.actual,v.actual] at eq
  rw [u.actual,eq] at a;rw [v.actual,eq] at t
  change Paired (Charged (common d e)) _ _ at i k
  rw [eq] at i k
  rw [pack,u.skeleton] at l;rw [pack,v.skeleton] at m
  exact ⟨reread u.input a u.paired i l,reread v.input t v.paired k m⟩

theorem words_lt (u : Valid xs) (v : Valid ys) :
    joinLetters xs < joinLetters ys ↔ xs < ys := by
  obtain ⟨a,p,q⟩ := u.decode;obtain ⟨b,t,g⟩ := v.decode
  obtain ⟨x,e⟩ := R5ZPaste.check_iff.mp a;obtain ⟨y,f⟩ := R5ZPaste.check_iff.mp b
  rw [e] at p q ⊢;rw [f] at t g ⊢
  rw [← R5TriProbe.compare x y,← scan_rank p t,q,g]

theorem Readback.lt (u : Readback b (unite b c) xs y) (v : Readback c (unite b c) ys z) :
    y < z ↔ scanLetters y < scanLetters z := by
  have h := words_lt u.valid v.valid;rw [u.joined,v.joined] at h;exact h

/-- 两侧只取各自的上层词和实际册。 -/
def together (b c : Book) (xs ys : List Forest) : Option (List Forest × List Forest) := do
  let u ← remap b (unite b c) xs
  let v ← remap c (unite b c) ys
  return (u,v)

theorem pair_run (g : encode d = some xs) (h : encode e = some ys) :
    ∃ y z, joint d e = some (y,z) ∧
      Readback (book d) (unite (book d) (book e)) xs y ∧
      Readback (book e) (unite (book d) (book e)) ys z ∧
      (d < e ↔ scanLetters y < scanLetters z) ∧ (d = e ↔ scanLetters y = scanLetters z) := by
  have u := (encode_iff.mp g).1;have v := (encode_iff.mp h).1
  obtain ⟨y,z,j,a,b,t⟩ := joint_run u.1 v.1
  obtain ⟨k,l⟩ := (encoded g).compare (encoded h) j
  refine ⟨_,_,j,k,l,t.trans (k.lt l),?_⟩
  have tt := b.compare a
  have r : z < y ↔ scanLetters z < scanLetters y := by
    have p := words_lt l.valid k.valid;rw [l.joined,k.joined] at p;exact p
  rw [le_antisymm_iff,le_antisymm_iff,← not_lt,← not_lt,← not_lt,← not_lt,t,tt,k.lt l,r]

theorem order (g : encode d = some xs) (h : encode e = some ys) :
    ∃ us vs, xs.mapM (R5ZZoneBTRun.rename (relabel (book d) (common d e))) = some us ∧
      ys.mapM (R5ZZoneBTRun.rename (relabel (book e) (common d e))) = some vs ∧
      joint d e = some (joinLetters us,joinLetters vs) ∧ Valid us ∧ Valid vs ∧
      (d < e ↔ us < vs) ∧ (d = e ↔ us = vs) := by
  obtain ⟨y,z,j,a,b,t⟩ := pair_run g h
  rw [union (encoded g).run (encoded h).run]
  exact ⟨_,_,a.mapped,b.mapped,by rw [a.joined,b.joined,j],a.valid,b.valid,t⟩

theorem joint_eq (u : RealHead d) (v : RealHead e) :
    (joint d e).map (fun t => (scanLetters t.1,scanLetters t.2)) = (do
      let xs ← encode d
      let ys ← encode e
      together (book d) (book e) xs ys) := by
  obtain ⟨xs,g⟩ := R5ZRaiseNativeBT.domain.mpr u
  obtain ⟨ys,h⟩ := R5ZRaiseNativeBT.domain.mpr v
  obtain ⟨y,z,j,a,b,_⟩ := pair_run g h
  rw [j,g,h];simp only [together,Option.bind_eq_bind,Option.bind_some,a.mapped,b.mapped];rfl
end R5ZRaiseJointBT
