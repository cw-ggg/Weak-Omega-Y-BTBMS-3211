import R5PowersDoor
/-! 两种右端列，分别为任意多裸头和一层附高。 -/
set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 5000
namespace R5Global.Layers.Powers
open R5Series R5PointAnchor TBMS.Native
open TBMSY.BTBMS.NER hiding seam
open TBMSY.BTBMS.NER.Raw
open R5WReselectReview (Cut)
open LetterHeight (ready pile)
noncomputable section

theorem first_column (a : Cut) (f : code a = one) : ∃ x, code x = (code a).snoc duo := by
  have b : Raw.fs (code (R5TriProbe.node 0)) 1 = some (one.snoc duo) := by
    rw [Ord.node_eq];rfl
  exact ⟨_,(next_code b).trans (by rw [f])⟩

theorem band_column (k n : ℕ) : ∃ x, code x = (code (Ord.V k (n+1))).snoc duo := by
  let y := child (Ord.V k (n+2)) 2
  have e : ((code (Ord.V k (n+1))).snoc (seam (n+2) 1)).columns <+: (code y).columns := by
    unfold y;rw [Ord.Vcols,Ord.codeV,Expr.columns,Expr.columns,List.append_assoc]
    have a : seam (n+2) 0 = band 3 (n+2) := by
      rw [seam,show 2-(n+2)=0 by omega,List.replicate_zero,List.append_nil];rfl
    change _ <+: _ ++ [seam (n+2) 0,seam (n+2) 1];rw [a];exact List.prefix_refl _
  have t : Link (code (Ord.V k (n+1))).columns 4 := by
    rw [Ord.codeV,Expr.columns,Ord.Jcols]
    apply Link.follow (by decide) (c:=band 3 (n+2)) rfl _ _ (Link.stop (p:=3) (by decide) rfl)
    · simp only [band_entries];intro _ m;rw [List.eq_of_mem_replicate m]
    rw [band_entries,List.replicate_succ];exact ⟨_,rfl⟩
  obtain ⟨x,h,_⟩ := of_path (t.back (seam_first (n+1) 1) e)
  exact ⟨_,h⟩

abbrev flagged (x : Expr) := Column.snoc .nil 3 x
abbrev atFour := Expr.nil.snoc (bare 4)
abbrev triple (k : ℕ) := (one.snoc (Ord.slot k)).snoc duo

theorem first_height (k : ℕ) : R4Prefix.Path ((triple (k+1)).snoc (flagged (.snoc .nil ((bare 4).snoc 4 .nil))))
    (code (R5TriProbe.child (k+1+1) 0)) := by
  let m := k+1
  have q := Ord.band_path m 2
  have t : (ready m).columns = [.nil,Ord.slot m] := rfl
  have y := cut_root t duo 1
  have e : Raw.fs ((ready m).snoc (band 1 3)) 1 =
      some (((ready m).snoc duo).snoc (raiseColumn 1 2 (Ord.slot m))) := by
    rw [t,R5PointAnchor.blocks,R5PointAnchor.blocks,Nat.zero_mul,fixedCol] at y
    exact y
  have u := q.head (show Raw.Step (((ready m).snoc duo).snoc (raiseColumn 1 2 (Ord.slot m))) _
    from ⟨by simp,1,e⟩)
  refine Relation.ReflTransGen.trans ?_ u
  change R4Prefix.Path _ ((triple m).snoc (flagged (raise 1 2 (Ord.H m))))
  apply R4Prefix.height (R4Prefix.generated (gen _) u)
  rw [Ord.H,raise,LetterHeight.pile_raise _ _ _ _ (by decide),Expr.columns,Expr.columns,Expr.columns,pile,TBMSY.Band.list_columns,
    LetterHeight.stack,show m = k+1 by rfl,List.replicate_succ,List.cons_append]
  exact ⟨_,rfl⟩

theorem twice_height (k : ℕ) :
    R4Prefix.Path ((triple (k+1)).snoc (flagged (atFour.snoc (bare 4))))
      (code (R5TriProbe.child (k+1+1) 0)) := by
  let b := triple (k+1)
  let h := b.snoc (flagged (.snoc .nil ((bare 4).snoc 1 .nil)))
  have u := first_height k
  have v := u.head (show Raw.Step (b.snoc (flagged (.snoc .nil ((bare 4).snoc 3 .nil)))) _ from
    ⟨by simp,1,by simp [Raw.fs,Raw.run,locate,splice,triple,b,flagged,bare,duo,one,Expr.columns,Column.entries,Raw.above,Expr.ofColumns,Ord.slot,retain];refine ⟨by decide,?_⟩;rw [replace,fixed0];rfl⟩)
  have w := v.head (show Raw.Step (b.snoc (flagged ((Expr.nil.snoc ((bare 4).snoc 1 .nil)).snoc (bare 5)))) _
    from ⟨by simp,1,by simp [Raw.fs,Raw.run,locate,splice,triple,b,flagged,bare,duo,one,Expr.columns,Column.entries,Raw.above,Expr.ofColumns,Ord.slot,retain];rw [replace,fixed0];rfl⟩)
  have j : R4Prefix.Path h _ := (R4Prefix.height (y:=.snoc .nil ((bare 4).snoc 1 .nil))
    (R4Prefix.generated (gen _) w) (List.prefix_append _ _)).trans w
  let y := (atFour.snoc (.snoc .nil 5 (raise 1 4 (Ord.H (k+1)) ))).snoc ((bare 5).snoc 5 .nil)
  have m := j.head (show Raw.Step (b.snoc (flagged (y.snoc (bare 7)))) h from ⟨by simp [h],1,by simp [Raw.fs,Raw.run,locate,splice,triple,b,flagged,bare,duo,one,h,Expr.columns,Column.entries,Raw.above,Expr.ofColumns,Ord.slot,retain];rw [replace,fixed0];rfl⟩)
  have n : R4Prefix.Path (b.snoc (flagged (atFour.snoc (bare 5)))) (code (R5TriProbe.child (k+1+1) 0)) := by
    apply Relation.ReflTransGen.trans _ m
    apply R4Prefix.Archive.atom (R4Prefix.generated (gen _) m)
    exact .inside (.trans (.inside (.columns List.nil_prefix)) (.columns ⟨[_,_],rfl⟩))
  exact n.head ⟨by simp,1,by simp [Raw.fs,Raw.run,locate,splice,triple,b,flagged,bare,duo,one,Expr.columns,Column.entries,Expr.ofColumns,Ord.slot,retain,atFour];rw [replace,fixed0];rfl⟩

theorem peak_column (k : ℕ) : ∃ x, code x = (code (Ord.peak (k+1))).snoc duo := by
  let b := triple (k+1)
  let c := flagged atFour
  let d := Column.snoc .nil 4 (.snoc .nil (bare 5))
  have u := twice_height k
  have v := u.head (show Raw.Step (b.snoc (c.snoc 3 atFour)) _ from
    ⟨by simp,1,LetterHeight.special b .nil 2 atFour 2 (by decide)⟩)
  have w := v.head (show Raw.Step (b.snoc (c.snoc 3 .nil)) _ from
    ⟨by simp,1,by rw [Raw.fs,Raw.run];rfl⟩)
  have t := w.head (show Raw.Step ((b.snoc c).snoc d) _ from
    ⟨by simp,2,by
      simp [Raw.fs,Raw.run,locate,splice,b,c,triple,flagged,bare,duo,one,Expr.columns,Column.entries,
        Expr.ofColumns,Ord.slot,retain];rw [replace,fixed0];rfl⟩)
  have a := (R4Prefix.head_bare (x:=.snoc .nil (bare 5)) (c:=.nil) (p:=4)
    (R4Prefix.generated (gen _) t) (List.prefix_refl _)).trans t
  have o := a.head (show Raw.Step ((b.snoc c).snoc (.snoc .nil 3 (.snoc .nil (bare 5)))) _ from
    ⟨by simp,1,by
      simp [Raw.fs,Raw.run,locate,splice,b,c,triple,flagged,bare,duo,one,Expr.columns,Column.entries,
        Expr.ofColumns,Ord.slot,retain];rw [replace,fixed0];rfl⟩)
  obtain ⟨y,f,_⟩ := of_path ((R4Prefix.head_bare (x:=.snoc .nil (bare 5)) (c:=.nil) (p:=3)
    (R4Prefix.generated (gen _) o) (List.prefix_refl _)).trans o)
  have l : Link (code (Ord.peak (k+1))).columns 3 := by
    rw [Ord.code_peak,Expr.columns,Ord.Jcols];exact .stop (by decide) rfl
  obtain ⟨x,e,_⟩ := of_path (l.back (c:=bare 3) (List.prefix_refl _) (y:=y) (by
    rw [f,Ord.code_peak,Ord.codeJ,Ord.node_eq];exact List.prefix_refl _))
  exact ⟨_,e⟩
end
end R5Global.Layers.Powers
