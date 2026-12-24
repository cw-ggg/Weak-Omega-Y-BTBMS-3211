import R5WRebaseTrace
import R5WKeysRoot

/-! 在实际列上按任意表重新着色。表在物理端点处没有取值限制。 -/
set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace R5WTapes
open R5WCode R5WInternal R5WBranches R5WPool R5WHistory R5WRebase OneY.PairPTO.ACA
open R5WKeys (expr spool_cells)
open Encodable Denumerable Classical
open scoped R5WCode R5WBlocks.Standard
noncomputable section
variable {N : Type} [LinearOrder N] [Zero N] {W : Nat → N → N → Prop} (R : RawModel W)
  {m : Nat} {a b c f : Raw.Func}

def Rewrite (t f B x : N) :=
  let y := norm R (R.pair (R.pair f (R.pair B t)) x)
  len R x = len R y ∧ ∀ i < len R x,
    (∀ j < t, R.left (get R x i) = R.S j → R.left (get R y i) = R.S (get R f j)) ∧
    Prints R f B t (expr R (R.right (get R x i))) (expr R (R.right (get R y i)))

theorem rewrite_pr (p : Raw.PR a) (u : Raw.PR f) (q : Raw.PR b) (w : Raw.PR c) :
    Raw.PRPred (fun A z => Rewrite A (a A z) (f A z) (b A z) (c A z)) := by
  have y := (show Raw.PR norm from compute_pr _ _).comp ((u.pair (q.pair p)).pair w)
  have l := Raw.PR.id.left
  have r := Raw.PR.id.right
  have v := get_pr (w.comp l) r
  have d := get_pr (y.comp l) r
  have parent := (((v.comp l).left.eq r.succ).imp ((d.comp l).left.eq
    (get_pr (u.comp l.left) r).succ)).allBound (p.comp l)
  have e : Raw.PR expr := compute_pr _ _
  have print := prints_pr (u.comp l) (q.comp l) (p.comp l) (e.comp v.right) (e.comp d.right)
  refine (((len_pr w).eq (len_pr y)).and ((parent.and print).allBound (len_pr w))).of_iff ?_
  intro M _ _ Y A z
  simp only [Rewrite,A.left_pair,A.right_pair]

theorem height_std (f B t : Nat) (E : BTBMS.Forest) :
    Prints StdM f B t (expr StdM (encode (R4Validity.enc E)))
      (expr StdM (encode (normE (spec f B t) (R4Validity.enc E)))) := by
  simp only [expr,compute_std,ofNat_encode,norm_traverse,Prints,len_std,spool_cells,
    List.length_map,true_and,get_std,List.getD_eq_getElem?_getD,List.getElem?_map]
  intro k l
  rw [List.getElem?_eq_getElem l,Option.map_some,Option.map_some,Option.map_some,Option.getD_some,Option.getD_some]
  exact mark_std _ _ _ _ (clean_expr _ _ (List.getElem_mem _))

theorem rewrite_std (t f B : Nat) (c : BTBMS.Column) : Rewrite StdM t f B (encode (R4Validity.col c)) := by
  simp only [Rewrite,norm_std,len_col,entries_norm,List.length_map]
  refine ⟨trivial,?_⟩
  intro k l
  rw [get_col _ _ l,get_col _ _ (by rw [entries_norm,List.length_map];exact l)]
  simp only [entries_norm,List.getElem_map,R4Validity.entries,R4Validity.cell,Nat.add_sub_cancel]
  have hc : k < c.length := by simpa only [R4Validity.entries,List.length_map] using l
  generalize c[k] = w
  let x := StdM.pair (w.1+1) (encode (R4Validity.enc w.2))
  let y := StdM.pair (freeze (spec f B t) w.1 + 1) (encode (normE (spec f B t) (R4Validity.enc w.2)))
  change (∀ j < t, StdM.left x = j+1 → StdM.left y = get StdM f j + 1) ∧
    Prints StdM f B t (expr StdM (StdM.right x)) (expr StdM (StdM.right y))
  simp only [x,y,StdM.left_pair,StdM.right_pair,freeze_spec,Nat.succ.injEq]
  refine ⟨?_,height_std _ _ _ _⟩
  rintro _ lt rfl
  rw [if_pos lt]

def Lines (z f B : N) :=
  let c := R5WFreeze.row R z
  Rewrite R (phys R z) f B c ∧ Rewrite R (phys R z) f B (R5WMixed.tail R c) ∧ BodyPrint R z f B

theorem lines_pr (w : Raw.PR a) (u : Raw.PR f) (q : Raw.PR b) :
    Raw.PRPred (fun A z => Lines A (a A z) (f A z) (b A z)) := by
  have l := loc_pr.comp w
  have v := get_pr l.left.left l.right
  have t := phys_pr w
  exact (rewrite_pr t u q v).and ((rewrite_pr t u q ((show Raw.PR R5WMixed.tail from compute_pr _ _).comp v)).and
    (bodyPrint_pr w u q))

theorem lines_std (X : Frame) (f B : Nat) : Lines StdM X.z f B := by
  refine ⟨?_,?_,bodyPrint_std X _ _⟩ <;> rw [R5WFreeze.row,X.y,cellAt X.validCol]
  · exact rewrite_std ..
  rw [R5WMixed.tail_std];exact rewrite_std ..

def Test (m : Nat) (u : N) := ∀ v ≤ u, Realized R m u (R.left v) →
  Lines R (R.left v) (R.left (R.right v)) (R.right (R.right v))

theorem test_pr (m : Nat) : Raw.PRPred (fun A z => Test A m z) := by
  have v := Raw.PR.id.right
  refine (((real_pr m Raw.PR.id.left v.left).imp (lines_pr v.left v.right.left v.right.right)).allBound
    Raw.PR.id.succ).of_iff ?_
  intro M _ _ Y A z
  simp only [Test,A.left_pair,A.right_pair,A.s,A.M.lt_next_iff]

def coloursCheck (m : Nat) : Extra m where
  check A := Test A m
  pr := test_pr m
  std _ _ _ _ h := by
    obtain ⟨X,e⟩ := realized_std h
    rw [← e];exact lines_std ..
end
end R5WTapes
