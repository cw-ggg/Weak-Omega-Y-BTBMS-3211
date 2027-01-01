import R5ZStableBTRename

/-! §3 的自返等式。单头用实际支撑的压名，并册时用公共低册。 -/
set_option maxHeartbeats 2200000
namespace R5ZStableBT
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.Phys R5ZFan R5ZSupportBT R5ZBTZone
open R5ZZoneBTRun hiding cut
open R5ZRaiseDescBT R5ZRaisedBT
open R5ZTreeBT (book tree raiseHead)
open R5Z.Cantor.Codec (forests)
variable {d e y : Forest} {b : Book}

theorem cap_same (d : Forest) (u : ¬ Fix (Tree.map Nat.succ d).cols) :
    capBT d = Tree.map Nat.succ d := by
  induction d using (measure mu).wf.induction with
  | h d ih =>
    obtain ⟨cs⟩ := d
    rcases List.eq_nil_or_concat cs with rfl|⟨cs,c,rfl⟩
    · rfl
    rw [List.concat_eq_append] at ih u ⊢
    rw [ker_map_cols,Tree.cols,List.map_append,List.map_singleton] at u
    rw [cap_snoc,Tree.map,treeMapCols_eq_map,List.map_append,List.map_singleton]
    suffices capCol capBT c = Tree.mapCol Nat.succ c by rw [this]
    rcases List.eq_nil_or_concat c with rfl|⟨c,⟨p,x⟩,rfl⟩
    · rfl
    rw [List.concat_eq_append,ker_mapCol_append] at u
    rw [List.concat_eq_append] at ih ⊢
    have j := ih x (mu_sub (bs:=cs) (cs:=[]) (a:=c ++ [(p,x)]) rfl
      (show (p,x) ∈ c ++ [(p,x)] by simp))
    have a : ¬ (Keep c ∧ (p,x) = (0,Tree.empty)) := by
      rintro ⟨⟨k,m⟩,z⟩
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj z
      obtain ⟨⟨q,v⟩,rfl⟩ := List.length_eq_one_iff.mp k
      change v = Tree.empty at m;subst v
      exact u (.atTip (p:=q+1) List.getLast?_concat)
    have no (h : Fix (Tree.map Nat.succ x).cols) : False :=
      u (.inner List.getLast?_concat (p:=p+1) List.getLast?_concat h)
    rw [cap_col,ker_mapCol_append,R5ZFan.tip,if_neg a,j no];rfl

theorem lift_same (h : Stable (encodeHead y)) : lift y = encodeHead y := by
  have no : ¬ Fix (Tree.map Nat.succ (.node y.cols.tail)).cols := by
    rw [ker_map_cols];exact h.2.2.1
  rw [lift,cap_same _ no,ker_map_cols];rfl

theorem single (r : Raised b d y) (u : RealHead d) (h : Stable d) :
    scanLetters y = [encodeHead y] ∧ Stable (encodeHead y) := by
  have z : Stable (encodeHead y) := (aligned_stable (raised_align r h.2.2.2)).mp h
  refine ⟨?_,z⟩
  have k : y.cols = [] :: y.cols.tail := congrArg Tree.cols r.start
  have ne : y.cols.tail ≠ [] := (r.align.same.empty.not.mpr h.1)
  have len : 1 < y.cols.length := by
    rw [k,List.length_cons];exact Nat.succ_lt_succ (List.length_pos_of_ne_nil ne)
  have no : doubleRoot ∉ y.cols := by
    intro m;rw [k] at m
    have j := (List.mem_cons.mp m).resolve_left (by decide)
    exact z.2.1 (List.mem_map_of_mem (f:=Tree.mapCol Nat.succ) j)
  obtain ⟨x,rfl⟩ := (R5ZRaiseNativeBT.native r u).1
  have s := (r.strong u).1
  rw [scan_letters ((strong_raw _).mp s).1,high_letters s no,if_pos len,lift_same z]

theorem stable_run (u : RealHead d) (h : Stable d) :
    ∃ e, lower d = some e ∧ encode d = some [e] ∧ RealHead e ∧ Stable e ∧
      rank e = rank d ∧ R5ZZoneBTRun.rename (forests.high (atoms d)) e = some d := by
  obtain ⟨y,g,r⟩ := raise u.1
  have a := raised_lower r h.2.2.2
  have z := single r u h
  have t := R5ZRenameBT.lowered u.1 a
  have v := R5ZBTZone.valid (R5ZBTMaterial.standard u.1)
  obtain ⟨x,l,_,_,_,q⟩ := R5ZZoneBTRun.compressed u.1
  obtain rfl := Option.some.inj (l.symm.trans a)
  exact ⟨_,a,encode_iff.mpr ⟨u,_,g,R5ZRaiseNativeBT.interior r u,z.1⟩,
    R5ZRenameBTFull.real u v (R5ZRenameBT.On.low v) t,z.2,(rename_rank u.1.1 t).symm,q⟩

theorem self_of_rename (r : Raised b d y) (u : RealHead d) (sub : atoms d ⊆ b.old)
    (a : scanLetters y = [e]) (k : R5ZZoneBTRun.rename (forests.low b.old) d = some e) : Stable d := by
  have v := r.order.old
  obtain ⟨x,j⟩ := R5ZRenameBT.actual (R5ZRenameBT.On.low v) v u.1 sub
  obtain rfl := Option.some.inj (j.run.symm.trans k)
  have t := R5ZRenameBTFull.real u v (R5ZRenameBT.On.low v) j
  have m : x ∈ scanLetters y := by rw [a];simp
  have p : x ∈ R5Z.Cantor.Named.heads (tree x) := by
    rw [R5ZTreeBT.tree_eq t.1.1,realRoot t];exact .head _
  exact (tieStable r u (R5ZRaiseNativeBT.interior r u) m p (rename_rank u.1.1 j).le).1

theorem raised_iff (r : Raised b d y) (u : RealHead d) (sub : atoms d ⊆ b.old) :
    Stable d ↔ ∃ e, scanLetters y = [e] ∧ R5ZZoneBTRun.rename (forests.low b.old) d = some e := by
  refine ⟨fun h => ⟨_,(single r u h).1,(raised_rename r h.2.2.2 sub).run⟩,?_⟩
  rintro ⟨_,a,k⟩;exact self_of_rename r u sub a k

theorem self_iff (u : RealHead d) : Stable d ↔ ∃ e, lower d = some e ∧ encode d = some [e] := by
  constructor
  · intro h;obtain ⟨e,k,g,_⟩ := stable_run u h;exact ⟨e,k,g⟩
  rintro ⟨e,k,g⟩
  have j := R5ZRenameBT.lowered u.1 k
  obtain ⟨_,y,t,l,a⟩ := encode_iff.mp g
  obtain ⟨z,w,r⟩ := raise u.1
  obtain rfl := Option.some.inj (t.symm.trans w)
  have v := R5ZBTZone.valid (R5ZBTMaterial.standard u.1)
  have q := R5ZRenameBTFull.real u v (R5ZRenameBT.On.low v) j
  have m : e ∈ scanLetters y := by rw [a];simp
  have p : e ∈ R5Z.Cantor.Named.heads (tree e) := by
    rw [R5ZTreeBT.tree_eq q.1.1,realRoot q];exact .head _
  exact (tieStable r u l m p (rename_rank u.1.1 j).le).1

end R5ZStableBT
