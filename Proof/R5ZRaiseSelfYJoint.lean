import R5ZRaiseSelfYStable
import R5ZRaiseHighY

/-! 任意扩表上的自返用扩表本身的低名，容许两册都有未用项。 -/
set_option maxHeartbeats 2000000
namespace R5ZRaiseSelfY
open R5Z R5Z.Cantor R5ZZoneYRun R5ZTreeY R5ZRaisedY R5ZStableY R5ZRaiseJointY
open R5Z.Cantor.Codec (words words_ok)
open R5Z.Letter (Word Blocks)
variable {w z d : Word} {bs ds es : Blocks} {b c : Books}

theorem raised_reindex (r : Raised c w bs) (p : promote w = some (book w,ds)) :
    LettersOK ds ∧ Reindex (relabel (book w) c) ds bs := by
  obtain ⟨i,_,_,h,_⟩ := R5ZRaiseHighY.image_iff.mp ⟨_,r.head,p⟩
  have sub {x y : Word} (k : ∃ d ∈ ds, Used d (relabel (book w) c) x y) :
      TaggedMap (book w) c x y := by
    obtain ⟨d,n,u,e⟩ := k
    have m := R5ZRenameY.directory_mem.mpr (show ∃ d ∈ ds, x ∈ supportLeaves d from ⟨d,n,u⟩)
    rw [show R5ZRenameY.directory ds = _ from h] at m
    obtain ⟨j,t,rfl⟩ := List.mem_map.mp m
    obtain ⟨l,u⟩ := r.ext.total (List.mem_range.mp t)
    have v : TaggedMap (book w) c (words.tag j) (words.tag l) := ⟨_,_,rfl,rfl,u⟩
    rwa [←Option.some.inj (v.exec.symm.trans e)]
  exact ⟨i,r.map p,fun g => r.ext.increasing.fixed (sub g),fun g j => r.ext.increasing.lt (sub g) (sub j)⟩

theorem raised_iff (r : Raised c w bs) : stable w = true ↔
    ∃ d, bs = [d] ∧ rename (words.low c.old) w = some d := by
  constructor
  · intro s
    obtain ⟨_,o,d,h,p,i,_⟩ := stable_run r.head s
    obtain ⟨_,m,k⟩ := raised_reindex r p
    obtain ⟨z,_,e⟩ := Table.memberLeft (Table.map_iff.mp m) (show d ∈ [d] from List.mem_cons_self)
    have q := R5ZRenameY.restrict (w:=d) (f:=relabel (book w) c) k (fun _ _ g => ⟨_,List.mem_cons_self,g⟩)
    refine ⟨z,Option.some.inj (by rw [←m,List.mapM_cons,e];rfl),?_⟩
    apply R5ZReletterY.compose r.head (on_support r.head (lower_increasing r.head.1) h) h (on_support i q e) e
    intro x l
    rw [←o] at l
    have t := r.ext.old l
    have g := r.ext.low ((Table.lookup r.ext.src.old.order).mpr (List.getElem?_idxOf l))
      ((Table.lookup r.ext.dst.old.order).mpr (List.getElem?_idxOf t))
    rw [←o,Codec.low,Codec.low,(Table.lookup r.ext.src.old.order).mpr (List.getElem?_idxOf l),
      (Table.lookup r.ext.dst.old.order).mpr (List.getElem?_idxOf t),Option.map_some,Option.bind_some]
    exact TaggedMap.exec ⟨_,_,rfl,rfl,g⟩
  rintro ⟨d,rfl,e⟩
  obtain ⟨_,p,_⟩ := R5ZRaiseGridY.read r.head
  obtain ⟨i,m⟩ := raised_reindex r p
  have k := R5ZRenameY.restrict (w:=w) (f:=words.low c.old) (R5ZRaiseGridY.low_order r.ext.dst) (fun _ _ g => g.2)
  obtain ⟨a,_,_,v,_⟩ := renamed_rank r.head k e
  by_contra n
  have j := reindex_drop r.head (Bool.eq_false_iff.mpr n) p i m (h:=d)
    (.inr ⟨_,List.mem_cons_self,by rw [head_only a];simp⟩)
  exact j.2.ne v

theorem joint_iff (a : RealHead w) (h : RealHead z) (p : joint w z = some (bs,es)) :
    let f := words.low (common w z).old
    (stable w = true ↔ ∃ d, bs = [d] ∧ rename f w = some d) ∧
    (stable z = true ↔ ∃ d, es = [d] ∧ rename f z = some d) := by
  obtain ⟨_,_,g,l,r,_⟩ := joint_run a h
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (g.symm.trans p))
  exact ⟨raised_iff l,raised_iff r⟩

end R5ZRaiseSelfY
