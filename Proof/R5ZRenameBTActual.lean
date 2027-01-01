import R5ZRenameBTCompare

/-! 从实际叶上升到字母，构造逆映射，精确读回去重表。 -/
set_option maxHeartbeats 1700000
namespace R5ZRenameBT
open BTBMS R5ZFan R5ZSupportBT R5ZBTZone R5ZZoneBTRun
open R5Z.Cantor
open R5Z.Cantor.Codec (forests forest_ready forests_ok)
open scoped Ordinal


variable {S : List Forest} {f : Map} {x y a b d : Forest}

structure Result (S : List Forest) (f : Map) (x y : Forest) : Prop where
  run : R5ZZoneBTRun.rename f x = some y
  change : Changed x (values y) y
  pairs : List.Forall₂ (Related S f) (values x) (values y)
  native : Codec.Native B (values y)
  back : R5ZZoneBTRun.rename (undo S f) y = some x
  aligned : Align (Related S f) [some 0] [some 0] id 1 x.cols y.cols

theorem actual (h : On S f) (v : Table.Valid B.score S) (u : Supplied d)
    (sub : atoms d ⊆ S) : ∃ y, Result S f d y := by
  obtain ⟨vs,z⟩ := (Table.map_all (xs:=values d) (f:=forests.rename f)).mpr
    (fun _ m => (apply_leaf h v u sub m).imp fun _ g => g.1)
  have k (x) (m : x ∈ values d) (y) (e : forests.rename f x = some y) : Related S f x y := by
    obtain ⟨a,l,p⟩ := apply_leaf h v u sub m
    rw [← Option.some.inj (l.symm.trans e)];exact p
  have r := Table.reverse_map (g:=forests.rename (undo S f)) z
    (fun x m y e => (k x m y e).inverse fun _ _ g => h.back g)
  have p := Table.map_iff.mp z
  have t : List.Forall₂ (Related S f) (values d) vs := by
    clear r z
    unfold Table.Parallel at p
    generalize values d = xs at *
    induction p with
    | nil => exact .nil
    | cons g _ ih => exact .cons (k _ (.head _) _ g) (ih fun _ m => k _ (.tail _ m))
  have n : Codec.Native B vs := by
    intro y m
    obtain ⟨_,_,l⟩ := Table.memberRight t m
    exact l.2.1
  obtain ⟨y,c⟩ := again u (good_of_reverse n r) p.length_eq.symm
  refine ⟨y,by rw [R5ZZoneBTRun.rename,z,Option.bind_some,c.run],?_,?_,?_,?_,align_changed (safe u) c t⟩
  · rw [c.values];exact c
  · rw [c.values];exact t
  · rw [c.values];exact n
  rw [R5ZZoneBTRun.rename,c.values,r,Option.bind_some,c.back]

theorem Result.cmp (p : Result S f x a) (q : Result S f y b) (h : On S f) (v : Table.Valid B.score S) :
    Cmp x y a b := by
  have o : Preserves (Related S f) := fun _ _ _ _ l r => Related.lt h v l r
  simpa only [R5ZPaste.node_cols] using board_cmp.mpr (compare_all o p.aligned root_link q.aligned)

theorem Result.support (p : Result S f x y) : a ∈ atoms y ↔ ∃ b ∈ atoms x, Graph S f b a := by
  rw [mem_atoms]
  constructor
  · rintro ⟨z,m,e⟩
    rw [← values_eq] at m
    obtain ⟨w,l,r⟩ := Table.memberRight p.pairs m
    obtain ⟨b,j,k⟩ := r.2.2.reverse.each e
    rw [values_eq] at l
    exact ⟨b,mem_atoms.mpr ⟨w,l,j⟩,k⟩
  rintro ⟨b,m,g⟩
  obtain ⟨w,l,j⟩ := mem_atoms.mp m
  rw [← values_eq] at l
  obtain ⟨z,k,r⟩ := Table.memberLeft p.pairs l
  obtain ⟨c,q,e⟩ := r.2.2.each j
  rw [values_eq] at k
  exact ⟨z,k,Option.some.inj (e.2.symm.trans g.2) ▸ q⟩

end R5ZRenameBT
