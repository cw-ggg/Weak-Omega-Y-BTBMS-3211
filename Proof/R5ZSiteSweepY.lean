import R5ZSiteSweepBook

/-! 弱侧任意实头与空册实头的升层词比较。 -/
set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace R5ZSiteSweep
open R5Z R5Z.Cantor R5Z.Cantor.Queries R5Z.Letter R5ZZoneYRun R5ZRaisedY R5ZRaiseGridY
open LiftRun (yRun)
variable {h k : Word} {b : Books} {w : Blocks}

theorem trace_up {x y z : Word} (p : Trace ⟨[],[]⟩ x y z) (b : Books) : Trace b x y z := by
  induction p with
  | done => exact .done _
  | keep o l _ ih => exact .keep o l ih
  | hole p l a o s r _ ih =>
    obtain ⟨g,n,u,t,m,v,f,e⟩ := p
    obtain ⟨j,i,d⟩ := enlarge m v b
    exact .hole ⟨g,n,_,_,j,i,f,e.trans d.symm⟩ l a o s r ih

theorem infoY (v : RealHead h) (e : yRun.raise h = some (b,w)) :
    b = book h ∧ R5ZTreeY.LettersOK w ∧ Sorted w ∧
    ∃ x y, h = 4::x ∧ raisedRestore w = base y ∧ Named.BookOrder Codec.words Y b ∧ Trace b anchor x y := by
  obtain ⟨_,_,_,_,a⟩ := stage v
  obtain ⟨ds,f,p,_,_,_,g⟩ := R5ZRaisedInsideY.result a
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (e.symm.trans p))
  obtain ⟨x,l,_⟩ := v.2
  exact ⟨rfl,fun _ m => R5ZYFirst.native_iff.mp (g _ m).1,f.sorted (siblings a),_,_,l,f.exec.2,trace_stage a l⟩

theorem compareY (u : RealHead h) (v : RealHead k) {ds : Blocks}
    (e : yRun.raise h = some (b,w)) (g : yRun.raise k = some (⟨[],[]⟩,ds)) : h < k ↔ w < ds := by
  obtain ⟨_,a,s,_,_,r,p,o,t⟩ := infoY u e
  obtain ⟨_,c,l,_,_,i,q,_,z⟩ := infoY v g
  rw [R5ZRaiseImageY.raw_order a s c l,p,q,base,base,Thin.lex_left,r,i]
  simpa using t.order o (trace_up z b)

theorem imageY : Image yRun RealHead R5ZYFirst.Native where
  read h v := by
    obtain ⟨_,_,_,_,a⟩ := stage v
    obtain ⟨_,f,p,_,_,_,g⟩ := R5ZRaisedInsideY.result a
    exact ⟨_,_,p,fun _ m => (g _ m).1,(Queries.sorted _).mpr (f.sorted (siblings a))⟩
  invert w a := by
    have l : R5ZTreeY.LettersOK w := fun _ m => R5ZYFirst.native_iff.mp (a.1.1 _ m)
    have s := (Queries.sorted _).mp a.1.2
    have d : R5ZRenameY.directory w = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro z i
      obtain ⟨x,m,k⟩ := R5ZRenameY.directory_mem.mp i
      exact List.not_mem_nil (a.2 _ m ▸ (show z ∈ yRun.site.q.support x from k))
    obtain ⟨_,_,v,p,q,_,_,_,e,_⟩ := R5ZRaiseImageY.dense_inverse l s ⟨0,d⟩
    have k : book _ = ⟨[],[]⟩ := congrArg₂ Named.Books.mk p (q.trans d)
    rw [k] at e;exact ⟨_,v,e⟩
  blank h v b w e n := by
    obtain rfl := (infoY v e).1
    obtain ⟨_,_,_,_,s⟩ := stage v
    have g := (R5ZRaiseTagsY.promoted s (R5ZRaisedInsideY.internal s) e).2.1 (Codec.words.tag 0)
    have j : (book h).old.length + (book h).high.length = 0 := by
      by_contra! i
      obtain ⟨x,m,k⟩ := List.mem_flatMap.mp (g.mpr ⟨0,Nat.pos_of_ne_zero i,rfl⟩)
      exact List.not_mem_nil (n _ m ▸ (show Codec.words.tag 0 ∈ yRun.site.q.support x from k))
    have o := List.length_eq_zero_iff.mp (Nat.eq_zero_of_add_eq_zero_right j)
    have p := List.length_eq_zero_iff.mp (Nat.eq_zero_of_add_eq_zero_left j)
    refine ⟨congrArg₂ Named.Books.mk p o,List.eq_nil_iff_forall_not_mem.mpr ?_⟩
    intro x m;have t := (R5ZRaiseTagsY.support_book v).mp m;simp [p,o] at t
  compare _ _ u v _ _ _ := compareY u v
  self h v n s w e := by
    obtain ⟨d,p,k⟩ := (R5ZStableY.stable_promote v).mp s
    have l : R5ZZoneYRun.rename (Codec.words.low (book h).old) h = some h :=
      Heads.weak_model.law.identity _ v _ (by change weak.support h = [] at n;change ∀ x ∈ weak.support h, _;rw [n];simp)
    obtain rfl := Option.some.inj (k.symm.trans l)
    exact (Prod.mk.inj (Option.some.inj (e.symm.trans p))).2
  down _ v _ _ := LiftRun.lowerY v
  declines := LiftRun.weak_declines
end R5ZSiteSweep
