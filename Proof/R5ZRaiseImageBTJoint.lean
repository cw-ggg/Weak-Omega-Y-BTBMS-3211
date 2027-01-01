import R5ZRaiseImageBTChildren
set_option maxHeartbeats 2100000
namespace R5ZRaiseImageBT
open BTBMS R5ZFan R5ZSupportBT R5ZBTZone R5ZZoneBTRun
open R5ZRaisedBT R5ZRaiseDescBT
open R5ZTreeBT (book depth raiseHead)
open R5Z.Cantor hiding pair
open R5Z.Cantor.Codec (forests forests_ok forest_ready)
open R5ZRenameBT (On Graph Result)
variable {d e y z : Forest} {S : List Forest} {w : List Forest} {b : Book}
open R5ZTreeBT (packet)

/-- 由输入词单独取得上层骨架。联合充价前不分别编号。 -/
def JointPrice (h : Forest) (b : Book) (w : List Forest) (y z : Forest) :=
  ∃ ls : List Layer, Paired (Charged b) ls (vals (joinLetters w)) ∧
    ∃ xs, prices (max (depth h) (cost ls)) ((lifted h).2 ++ ls) = some xs ∧
      pack h (xs.take (lifted h).2.length) = some y ∧
      install false ((extractZones false (joinLetters w)).1,(xs.drop (lifted h).2.length).map plain) = some z

def Strict (b : Book) (w : List Forest) :=
  ∀ h ∈ b.high, ∀ y z, JointPrice h b w y z → y < z

theorem same_layers {ls ks : List Layer} {xs : List Forest}
    (r : Paired (Charged b) ls xs) (s : Paired (Charged b) ks xs) : ls = ks := by
  induction r generalizing ks with
  | nil => cases s;rfl
  | cons a _ ih =>
    cases s with
    | cons u k =>
      have eq := Option.some.inj (a.1.back.symm.trans u.1.back)
      exact congrArg₂ List.cons (a.1.ready.back.symm.trans
        ((congrArg R5ZTreeBT.unpack eq).trans u.1.ready.back)) (ih k)

theorem Candidate.joint_iff (v : Candidate b w d) : JointPrice e b w y z ↔ joint e d = some (y,z) := by
  constructor
  · rintro ⟨ls,p,xs,k,m,r⟩
    obtain rfl := same_layers p v.paired
    rw [joint,show depth d = cost (lifted d).2 from rfl,k];simp only [Option.bind_eq_bind,Option.bind_some,m]
    rw [pack,v.skeleton,r];rfl
  intro g
  simp only [joint,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,
    Prod.mk.injEq] at g
  obtain ⟨xs,t,_,m,_,a,rfl,rfl⟩ := g
  refine ⟨_,v.paired,xs,t,m,?_⟩
  rw [← v.skeleton];exact a

/-- 无需候选头有供应，共同计价即已反映严格序。 -/
theorem Candidate.joint (v : Candidate b w d) (u : RealHead e) :
    ∃ y z, JointPrice e b w y z ∧ (e < d ↔ y < z) := by
  obtain ⟨q,xs,h,r⟩ := ((batch u.1).add (batch_of_solid v.solid)).run
  obtain ⟨ys,zs,rfl,a,g⟩ := R5ZRaisedBT.split r
  obtain ⟨y,t,l⟩ := mount q u.1 a
  obtain ⟨z,k,start,j⟩ := safe_pack v.safe g
  refine ⟨y,z,⟨_,v.paired,ys ++ zs,h,?_,?_⟩,?_⟩
  · rw [a.length_eq,List.take_left,t]
  · rw [a.length_eq,List.drop_left,← v.skeleton];exact k
  have ord := (compare_all (price_order q) l.align start_link j).lt
  rw [R5ZTreeBT.tails_lt u.1.1 v.block,ord]
  conv_rhs => rw [l.start,start,fullHead,fullHead,R5Z.Phys.board_lt,dropBase,dropBase,Tree.cols,Tree.cols]
  simp [R5Z.Phys.board]

theorem Candidate.strict_iff (v : Candidate b w d) (q : Legal b) : Strict b w ↔
    ∀ l ∈ (lifted d).2, ∀ e ∈ l.kids, e < d := by
  rw [← v.high_iff]
  constructor
  · intro f e m
    obtain ⟨y,z,g,j⟩ := v.joint (q.real _ m)
    exact j.mpr (f _ m _ _ g)
  intro f e m y z g
  obtain ⟨a,c,t,j⟩ := v.joint (q.real _ m)
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj ((v.joint_iff.mp t).symm.trans (v.joint_iff.mp g)))
  exact j.mp (f _ m)
end R5ZRaiseImageBT
