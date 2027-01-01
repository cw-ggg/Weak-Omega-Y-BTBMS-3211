import R5ZCantorLiftCover
import R5ZRaiseImageBT

/-! 普通升层的目录与真实值域。目录论证只用上层词，不预设原头。 -/
set_option autoImplicit false
set_option maxHeartbeats 2100000
namespace R5ZCoverBT
open BTBMS (Forest)
open R5Z.Cantor (Named)
open R5Z.Cantor.Codec (forests forests_ok forest_ready)
open R5Z.Cantor.Queries (Tagged)
open R5Z.Cantor.Queries.LiftRun
open R5ZSupportBT (Desc Supplied joinLetters)
open R5ZBTZone (atoms names scan unfold_scan)
open R5ZZoneBTRun (RealHead supportLeaves support_exact dropBase)
open R5ZRaisedBT (Valid valid_iff encode decode demoteWord)
open R5ZTreeBT (book depth raiseHead)
open R5ZRaiseImageBT (Input Strict labels label_mem)
variable {b : BBook} {w : List Forest} {x : Forest}

/-- 有限下标即可保证 (3.1)，此步不要求下标连续。 -/
theorem valid_of_tagged (s : ∀ d ∈ w, Supplied d) (o : Desc w)
    (t : Tagged forests (w.flatMap supportLeaves)) : Valid w := by
  refine valid_iff.mpr ⟨o,s,?_⟩
  cases w with
  | nil => simp [R5ZBTMaterial.TableTest]
  | cons d ds =>
    apply R5ZRenameBT.automatic o (fun _ m => (s _ m).1)
    intro e m z k
    rw [← support_exact] at k
    exact t z (List.mem_flatMap.mpr ⟨e,m,k⟩)

/-- 整表去基后的目录和各字母支撑的并有相同成员，允许字母间重名。 -/
theorem directory_iff (v : Valid w) (z : Forest) :
    z ∈ atoms (dropBase (joinLetters w)) ↔ z ∈ w.flatMap supportLeaves := by
  obtain ⟨q,s,r⟩ := v.decode
  obtain ⟨a,k⟩ := R5ZPaste.check_iff.mp q
  rw [k] at s r ⊢
  have e : names (dropBase a.val.val) = scan 1 a.val.val.cols.tail := by
    rw [names,unfold_scan];rfl
  change z ∈ forests.directory (names (dropBase a.val.val)) ↔ _
  rw [e,R5ZTreeSB.mem_directory,List.mem_flatMap]
  constructor
  · rintro ⟨y,m,l⟩
    obtain ⟨d,h,n⟩ := (R5ZRaiseTagsBT.names_iff s).mp m
    rw [r] at h
    refine ⟨d,h,?_⟩
    rw [← R5ZTreeSB.dir_names]
    exact R5ZTreeSB.mem_directory.mpr ⟨y,n,l⟩
  rintro ⟨d,h,m⟩
  rw [← R5ZTreeSB.dir_names] at m
  obtain ⟨y,n,l⟩ := R5ZTreeSB.mem_directory.mp m
  rw [← r] at h
  exact ⟨y,(R5ZRaiseTagsBT.names_iff s).mpr ⟨d,h,n⟩,l⟩

/-- 严格递增目录由其成员确定，逐字母并集无需排序或去重。 -/
theorem full_iff (v : Valid w) (n : ℕ) :
    atoms (dropBase (joinLetters w)) = labels n ↔
      ∀ z, z ∈ w.flatMap supportLeaves ↔ ∃ i < n, z = forests.tag i := by
  have h (z : Forest) : z ∈ labels n ↔ ∃ i < n, z = forests.tag i := by
    rw [label_mem];simp only [eq_comm (a:=z)]
  constructor
  · intro a z;rw [← directory_iff v,a,h]
  intro p
  obtain ⟨native,_,eq⟩ := R5ZRaiseImageBT.upper_values v
  have ord := (forest_ready.valid native).order
  rw [eq] at ord
  apply List.Pairwise.eq_of_mem_iff ord
  · change ((List.range n).map forests.tag).Pairwise (· < ·)
    rw [List.pairwise_map]
    exact List.pairwise_lt_range.imp (fun l => forest_ready.tag_order l)
  intro z;rw [directory_iff v,p,h]

theorem cover_iff (b : BBook) (w : List Forest) : CoverB b w ↔ Input b w := by
  constructor
  · intro c
    have v := valid_of_tagged c.supply c.desc (by
      intro z m
      obtain ⟨i,_,e⟩ := (c.full z).mp m
      exact ⟨i,e⟩)
    exact ⟨⟨⟨forests_ok,Named.forests_order,c.old,c.high⟩,c.real⟩,v,(full_iff v _).mpr c.full⟩
  intro u
  obtain ⟨o,s,_⟩ := valid_iff.mp u.valid
  exact ⟨u.legal.order.old,u.legal.order.high,u.legal.real,s,o,(full_iff u.valid _).mp u.full⟩

/-- 原生未检查的升层在实头上与带检查的编码给出同一对书册和词。 -/
theorem raise_iff : (RealHead x ∧ bRun.raise x = some (b,w)) ↔
    book x = b ∧ encode x = some w := by
  constructor
  · rintro ⟨u,e⟩
    obtain ⟨_,_,_,_,t,g,_⟩ := R5ZRaiseNativeBT.run u
    change upB x = some (b,w) at e
    rw [upB,t,Option.map_some] at e
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj e)
    exact ⟨rfl,g⟩
  rintro ⟨rfl,g⟩
  obtain ⟨u,_,e,_,rfl⟩ := R5ZRaisedBT.encode_iff.mp g
  refine ⟨u,?_⟩
  change upB x = _
  rw [upB,R5ZRaisedBT.word,e];rfl

theorem lands_iff (b : BBook) (w : List Forest) :
    LandsB b w ↔ CoverB b w ∧ Strict b w := by
  rw [cover_iff,← R5ZRaiseImageBT.image_iff]
  constructor
  · rintro ⟨x,h⟩
    refine ⟨x,raise_iff.mp h,?_⟩
    intro y k
    obtain ⟨u,t⟩ := raise_iff.mpr k
    exact Option.some.inj ((lowerBT u t).symm.trans (lowerBT h.1 h.2))
  rintro ⟨x,h,_⟩
  exact ⟨x,raise_iff.mpr h⟩

/-- 任意实头的成功升层，包括稳定分支也可直接调用。 -/
theorem cover_of_raise (u : RealHead x) (e : bRun.raise x = some (b,w)) : CoverB b w :=
  ((lands_iff b w).mp ⟨x,u,e⟩).1

/-- 反装的燃料由目标词计算。所得实头用原生升层逐字恢复原册与原词。 -/
theorem realize (c : CoverB b w) (k : Strict b w) :
    ∃ d, RealHead d ∧ bRun.lower b w = some d ∧ bRun.raise d = some (b,w) ∧
      book d = b ∧ raiseHead d = some (joinLetters w) ∧
      demoteWord (depth d) b w = some d ∧ encode d = some w ∧ decode (depth d) b w = some d := by
  obtain ⟨d,u,a,h,l,g,t⟩ := R5ZRaiseImageBT.realize ((cover_iff b w).mp c) k
  have r := (raise_iff.mpr ⟨a,g⟩).2
  exact ⟨d,u,lowerBT u r,r,a,h,l,g,t⟩

end R5ZCoverBT
