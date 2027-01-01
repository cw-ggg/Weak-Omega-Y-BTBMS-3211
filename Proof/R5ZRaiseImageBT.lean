import R5ZRaiseImageBTRoot
set_option maxHeartbeats 2100000
namespace R5ZRaiseImageBT
open BTBMS R5ZFan R5ZSupportBT R5ZBTZone R5ZZoneBTRun
open R5ZRaisedBT R5ZRaiseDescBT
open R5ZTreeBT (book depth raiseHead)
open R5Z.Cantor hiding pair
open R5Z.Cantor.Codec (forests forests_ok forest_ready)
open R5ZRenameBT (On Graph Result)
variable {d e y z : Forest} {S : List Forest} {w : List Forest} {b : Book}

/-- 由许可条件严格反装，同时恢复实际册、原词、反读与解码。 -/
theorem realize (u : Input b w) (k : Strict b w) :
    ∃ d, RealHead d ∧ book d = b ∧ raiseHead d = some (joinLetters w) ∧
      demoteWord (depth d) b w = some d ∧ encode d = some w ∧ decode (depth d) b w = some d := by
  obtain ⟨d,v⟩ := inverse u
  have h := v.real u k
  obtain ⟨_,_,f⟩ := u.valid.decode
  obtain ⟨y,g,a⟩ := raise h.1
  obtain rfl := Option.some.inj (g.symm.trans v.upper)
  have code := encode_iff.mpr ⟨h,_,v.upper,R5ZRaiseNativeBT.interior a h,f⟩
  exact ⟨d,h,v.actual,v.upper,v.lower,code,decode_iff.mpr ⟨rfl,v.actual.symm,code⟩⟩

theorem of_encode (g : encode d = some w) : Input (book d) w ∧ Strict (book d) w := by
  obtain ⟨a,t,h,_,full,_⟩ := data_of_encode g
  obtain ⟨y,q,r⟩ := raise a.1
  obtain rfl := Option.some.inj (q.symm.trans h)
  have u : Input (book d) w := ⟨⟨r.order,fun _ m => R5ZTreeBT.book_real a.1 m⟩,t,full⟩
  obtain ⟨e,v⟩ := inverse u
  have p := (compare_all (price_order r.order) r.align start_link v.aligned).eq.mpr rfl
  have eq := List.map_injective_iff.mpr R5Z.Phys.tokens_inj p
  have de : d = e := by
    obtain ⟨cs,c⟩ := a.1.1.start;obtain ⟨ds,k⟩ := v.block.start
    rw [c,k,List.tail_cons,List.tail_cons] at eq;subst ds
    exact (R5ZPaste.node_cols _).symm.trans ((congrArg Tree.node (c.trans k.symm)).trans (R5ZPaste.node_cols _))
  subst e
  refine ⟨u,(v.strict_iff u.legal).mpr (v.high_iff.mp ?_)⟩
  intro h m
  obtain ⟨y,z,t,_,_,_,_,lt⟩ := R5ZRaiseNativeBT.joint_total (u.legal.real _ m) a
  exact lt.mpr (R5ZRaiseNativeBT.high_read a m t)

/-- 普通 BT 实头带实际书册升层的准确值域。 -/
theorem image_iff (b : Book) (w : List Forest) :
    (∃! d, book d = b ∧ encode d = some w) ↔ Input b w ∧ Strict b w := by
  constructor
  · rintro ⟨d,⟨rfl,g⟩,_⟩;exact of_encode g
  rintro ⟨u,k⟩
  obtain ⟨d,_,a,_,_,g,_⟩ := realize u k
  exact ⟨d,⟨a,g⟩,fun _ ⟨b,h⟩ => unique h g (b.trans a.symm)⟩

theorem decode_image_iff (b : Book) (w : List Forest) :
    (∃ n d, decode n b w = some d) ↔ Input b w ∧ Strict b w := by
  constructor
  · rintro ⟨n,d,h⟩;obtain ⟨_,rfl,g⟩ := decode_iff.mp h;exact of_encode g
  rintro ⟨u,k⟩;obtain ⟨d,_,_,_,_,_,g⟩ := realize u k;exact ⟨_,_,g⟩

/-- 共同计价的表对在检查严格界之前就存在且唯一。 -/
theorem Input.joint (u : Input b w) (m : e ∈ b.high) :
    ∃! t : Forest × Forest, JointPrice e b w t.1 t.2 := by
  obtain ⟨d,v⟩ := inverse u
  obtain ⟨y,z,g,_⟩ := v.joint (u.legal.real _ m)
  exact ⟨(y,z),g,fun _ t => Option.some.inj ((v.joint_iff.mp t).symm.trans (v.joint_iff.mp g))⟩

/-- 联合计价所得的两张表确实表示许可词，且其词序严格。 -/
def StrictWords (b : Book) (w : List Forest) :=
  ∀ h ∈ b.high, ∀ y z, JointPrice h b w y z →
    ∃ r s, Valid r ∧ Valid s ∧ joinLetters r = y ∧ joinLetters s = z ∧ r < s

theorem Input.strict_words (u : Input b w) : Strict b w ↔ StrictWords b w := by
  constructor
  · intro k h m y z j
    obtain ⟨d,v⟩ := inverse u
    have hd := v.real u k
    have hh := u.legal.real _ m
    obtain ⟨a,c,g,r,s,_⟩ := joint_run hh.1 hd.1
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj ((v.joint_iff.mp j).symm.trans g))
    obtain ⟨i,x⟩ := R5ZRaiseNativeBT.read r hh
    obtain ⟨l,t⟩ := R5ZRaiseNativeBT.read s hd
    exact ⟨_,_,i.1,l.1,x,t,R5ZRaiseNativeBT.high_read hd (by rw [v.actual];exact m) g⟩
  intro k h m y z j
  obtain ⟨r,s,i,l,rfl,rfl,lt⟩ := k h m y z j
  obtain ⟨a,p,q⟩ := i.decode
  obtain ⟨c,t,g⟩ := l.decode
  obtain ⟨x,e⟩ := R5ZPaste.check_iff.mp a
  obtain ⟨v,f⟩ := R5ZPaste.check_iff.mp c
  rw [e] at p q ⊢;rw [f] at t g ⊢
  exact (R5TriProbe.compare x v).mp ((scan_rank p t).mp (by rwa [q,g]))

theorem image_words_iff (b : Book) (w : List Forest) :
    (∃! d, book d = b ∧ encode d = some w) ↔ Input b w ∧ StrictWords b w := by
  rw [image_iff];exact and_congr_right fun u => u.strict_words
end R5ZRaiseImageBT
