import R5ZYLiftPositionLetters
import R5ZTipTailsAlphabet
set_option autoImplicit false
set_option maxHeartbeats 3800000
set_option maxRecDepth 16000
namespace R5ZYLiftPosition
open R5Z R5Z.Fee R5Z.Fee.Pieces R5Z.Outer R5ZStableEntryY R5ZStableScanY R5ZHeadWF
open R5ZStableY R5ZZoneYRun R5Z.Cantor.Queries
open OmegaY.Normalization.Scale Table OmegaY.Expansion.Dynamics
open R5Series.Figure.Affine (num)
noncomputable section

theorem trigger (p : Bool) : symbol (fullHead (block p.toNat)) 4 =
    [Outer.entry 3 (Addr.sky.tip 3 p.toNat)] := by
  obtain ⟨s,h,e,_⟩ := checked 2 (p.toNat+1) (by decide) (by cases p <;> decide)
  have v : fullHead (block p.toNat) = s.val := by rw [h];cases p <;> rfl
  rw [v,symbol_eq,Forest.Relative.Cert.record e 4 (by cases p <;> decide +kernel)]
  cases p <;> decide +kernel

theorem next_high {s : Expr} {w : Letter.Word} (v : s.val = fullHead w)
    {p : Bool} (l : block p.toNat <+: w) :
    symbol s.val 4 = [Outer.entry 3 (Addr.sky.tip 3 p.toNat)] ∧
    cell s.val 4 3 = some (Addr.sky.tip 3 p.toNat) := by
  have e : (take s 5).val = fullHead (block p.toNat) := by
    obtain ⟨t,h⟩ := l
    change s.val.take 5 = _
    rw [v,←h];rfl
  have eq : Same (code (take s 5)) (code s) 5 := by rw [code_take];exact take_same _ _
  have r := trigger p
  rw [←e,symbol_eq,records_before eq (by decide)] at r
  refine ⟨(symbol_eq _ _).trans r,?_⟩
  have m := (Outer.has (A:=code s) (x:=4) (Outer.entry 3 (Addr.sky.tip 3 p.toNat))).mp
    (by rw [r];exact List.mem_cons_self)
  exact cell_iff.mpr ⟨m.bit,fun _ t => m.top t⟩

/-- 任意合规延长仍在根 3 满价并留下从列 4 开始的下包。 -/
theorem full_case {p : Bool} {w : Letter.Word} (l : block p.toNat <+: w)
    (f : yFace.Fin w) (h : stable w = true) :
    (∃ s : Expr, s.val = fullHead w ∧ Seen s 3 ∧ pricePlus (code s) 3 ∧
      priceStop (code s) 3 = 4 ∧ 4 < ystop s.val 3) ∧
    amount (fullHead w) 3 = none ∧ read w = none := by
  obtain ⟨s,e,_,_,_,r,_,_,k⟩ := first f h
  have seen3 := k 3 (List.mem_of_mem_head? r)
  obtain ⟨g,m⟩ := next_high e l
  have t : copyRow 3 < symbol s.val 4 := by rw [g];cases p <;> decide +kernel
  have y : full s.val 3 = true := by rw [R5ZStableEntryY.full,decide_eq_true_eq];exact .inl t
  have d : dual s.val 3 = false := by
    rw [dual,decide_eq_false_iff_not];exact fun z => t.ne z.1.symm
  have a0 : large s.val 3 = false := by
    rw [large,decide_eq_false_iff_not];intro u
    have z := m.symm.trans u.1;cases p <;> contradiction
  have n : num s.val 3 = 9 := by obtain ⟨_,q⟩ := l;rw [e,←q];rfl
  have plus : outerPlus s.val 3 = true := by rw [outerPlus,n,y,d];rfl
  have stop : outerStop s.val 3 = 4 := by rw [outerStop,n,y,d,a0];rfl
  have z : 4 < ystop s.val 3 := by
    obtain ⟨xs,q⟩ := l
    rw [e,←q]
    simp [ystop,block,fullHead,num,show 9 < 23 + p.toNat by omega]
  have am : amount (fullHead w) 3 = none := by rw [←e,amount,n,y];simp
  refine ⟨⟨s,e,seen3,seen3.root.kind.mp plus,seen3.root.cut.symm.trans stop,z⟩,am,?_⟩
  obtain ⟨_,u⟩ := List.head?_eq_some_iff.mp r
  rw [R5ZStableScanY.read,u,List.mapM_cons,R5ZStableScanY.child,am];rfl

/-- 空支撑压名不变，因此总头切实进入 resolve。 -/
theorem call (p : Bool) (r : Heads.Forward) (f : Heads.Forward) :
    R5ZRaisedY.promote (block p.toNat) = some (R5ZRaisedY.book (block p.toNat),[block p.toNat]) ∧
    yFace.q.applyBlock (yFace.alphabet bFace (LiftRun.toB r)) f (block p.toNat) =
      ((r (block p.toNat)).filter R5ZStableBT.stable).bind (bFace.rename (bFace.c.high [])) ∧
    ∀ n, (R5ZStableScanY.read (block p.toNat)).bind
        (R5ZTipStruct.resolveTrees yCodec bCodec (go r) (block p.toNat) n) = none := by
  obtain ⟨_,fin,h⟩ := actual_head p
  have t : yFace.q.support (block p.toNat) = [] := by cases p <;> rfl
  have c : yFace.dense (block p.toNat) = some (block p.toNat) :=
    Heads.weak_model.law.identity _ fin.1 _ (by rw [t];simp)
  refine ⟨(literalSelf fin.1).mpr ⟨h,c⟩,?_,?_⟩
  · rw [applyBlock,t,List.mapM_nil,Option.pure_def,Option.bind_some,Face.alphabet,c,
      Option.bind_some,LiftRun.terminalY r h]
  intro n
  rw [(full_case (p:=p) (List.prefix_refl _) fin h).2.2];rfl
end
end R5ZYLiftPosition
