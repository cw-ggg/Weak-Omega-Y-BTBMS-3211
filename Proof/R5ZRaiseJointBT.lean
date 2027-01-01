import R5ZRaiseJointBTPair
/-! template_self §2 式 (3)。判据只读高名的独立编码、候选词及两册。 -/
set_option maxHeartbeats 2200000
namespace R5ZRaiseJointBT
open BTBMS (Forest)
open R5ZFan R5ZSupportBT R5ZZoneBTRun R5ZRaisedBT R5ZRaiseImageBT
open R5ZTreeBT (book depth)
open R5Z.Cantor.Codec (forests)
open R5ZBTZone (atoms)
variable {b : Book} {d e y z : Forest} {xs ys : List Forest}

/-- 输入册的高段恰好对应逐字深入所见的高叶。 -/
theorem high_used (u : Input b xs) (e : Forest) : e ∈ b.high ↔
    ∃ i, b.high[i]? = some e ∧ ∃ a ∈ xs, forests.tag (b.old.length+i) ∈ atoms a := by
  refine ⟨fun m => ?_,fun ⟨_,j,_⟩ => List.mem_of_getElem? j⟩
  obtain ⟨i,j⟩ := List.mem_iff_getElem?.mp m
  have a := label_mem.mpr ⟨_,Nat.add_lt_add_left (List.getElem?_eq_some_iff.mp j).1 b.old.length,rfl⟩
  rw [← u.full,← (upper_values u.valid).2.2] at a
  obtain ⟨check,s,p⟩ := u.valid.decode
  obtain ⟨x,h⟩ := R5ZPaste.check_iff.mp check
  rw [h] at a s p
  have st : x.val.val = fullHead (dropBase x.val.val) := by
    conv_lhs => rw [← R5ZPaste.node_cols x.val.val,(regular_tail s).1]
    rfl
  rw [R5ZRaiseTagsBT.vals_eq _ st] at a
  obtain ⟨t,k,l⟩ := R5ZTreeSB.mem_directory.mp a
  obtain ⟨w,v,r⟩ := (R5ZRaiseTagsBT.names_iff s).mp k
  rw [p] at v
  exact ⟨i,j,w,v,R5ZBTZone.mem_atoms.mpr ⟨_,r,l⟩⟩

/-- 单个实头在合并名次后严格低于候选词。 -/
def Below (e : Forest) (b : Book) (xs : List Forest) :=
  ∃ ys us vs, encode e = some ys ∧ remap (book e) (unite (book e) b) ys = some us ∧
    remap b (unite (book e) b) xs = some vs ∧ us < vs

def Direct (b : Book) (xs : List Forest) := ∀ e ∈ b.high, Below e b xs

/-- 尚未检验严格界。两个换名程序都成功，且词序反映与待检头的严格序。 -/
theorem before (u : Input b xs) (v : Candidate b xs d) (g : encode e = some ys) :
    ∃ y z, JointPrice e b xs y z ∧ joint e d = some (y,z) ∧
      Readback (book e) (unite (book e) b) ys y ∧ Readback b (unite (book e) b) xs z ∧
      (e < d ↔ scanLetters y < scanLetters z) := by
  obtain ⟨y,z,p,t⟩ := v.joint (encode_iff.mp g).1
  have j := v.joint_iff.mp p
  obtain ⟨a,k⟩ := (encoded g).compare (candidate u v) j
  exact ⟨_,_,p,j,a,k,t.trans (a.lt k)⟩

theorem below_iff (u : Input b xs) (v : Candidate b xs d) (h : RealHead e) :
    Below e b xs ↔ e < d := by
  obtain ⟨ys,g⟩ := R5ZRaiseNativeBT.domain.mpr h
  obtain ⟨y,z,_,_,a,k,t⟩ := before u v g
  constructor
  · rintro ⟨_,_,_,q,r,s,l⟩
    obtain rfl := Option.some.inj (q.symm.trans g)
    obtain rfl := Option.some.inj (r.symm.trans a.mapped)
    obtain rfl := Option.some.inj (s.symm.trans k.mapped)
    exact t.mpr l
  exact fun f => ⟨_,_,_,g,a.mapped,k.mapped,t.mp f⟩

theorem direct_iff (u : Input b xs) (v : Candidate b xs d) :
    Direct b xs ↔ ∀ e ∈ b.high, e < d :=
  forall_congr' fun _ => forall_congr' fun m => below_iff u v (u.legal.real _ m)

theorem strict_iff (u : Input b xs) : Strict b xs ↔ Direct b xs := by
  obtain ⟨d,v⟩ := R5ZRaiseImageBT.inverse u
  rw [v.strict_iff u.legal,← v.high_iff,direct_iff u v]

theorem image_direct_iff (b : Book) (xs : List Forest) :
    (∃! d, book d = b ∧ encode d = some xs) ↔ Input b xs ∧ Direct b xs := by
  rw [R5ZRaiseImageBT.image_iff];exact and_congr_right fun u => strict_iff u

theorem decode_direct_iff (b : Book) (xs : List Forest) :
    (∃ n d, decode n b xs = some d) ↔ Input b xs ∧ Direct b xs := by
  rw [decode_image_iff];exact and_congr_right fun u => strict_iff u

theorem realize_direct (u : Input b xs) (k : Direct b xs) :
    ∃ d, RealHead d ∧ book d = b ∧ encode d = some xs ∧ decode (depth d) b xs = some d := by
  obtain ⟨d,h,a,_,_,g,j⟩ := realize u ((strict_iff u).mpr k)
  exact ⟨_,h,a,g,j⟩
end R5ZRaiseJointBT
