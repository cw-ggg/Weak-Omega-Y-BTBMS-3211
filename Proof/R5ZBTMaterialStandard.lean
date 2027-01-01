import R5ZBTMaterialOrder

/-! 每个实际扫描的名字均为原生森林，容许附高内多分量。 -/
set_option maxHeartbeats 1800000
namespace R5ZBTMaterial
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5ZFan R5ZSupportBT R5ZBTZone
open R5WReselectReview (Cut)
open TBMSY.BTBMS.NER.Raw.Scope (OK CheckCol headP nextA ok_cons ok_app generated_ok)
open R4Validity (enc col cell)
open R5Series.Figure.Gate (stripPort fill)

variable {p r b : ℕ} {z : ColAddr} {B E F d v : Forest} {cs : List Column}
  {s : Stack} {x y : Cut}

theorem paint_back (p : ℕ) (cs : List Column) :
    ((segment p cs).map (stripPort p)).map (R5Series.Figure.Gate.fill p) = segment p cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    rw [segment,List.takeWhile_cons];split
    · next l =>
      have ne : c ≠ [] := by rintro rfl;contradiction
      rw [List.map_cons,List.map_cons]
      congr 1
      · rw [stripPort];split <;> simp_all only [R5Series.Figure.Gate.fill,if_true,if_false]
    rfl

theorem detached (std : IsStd E) (t : E.colAt z = some (bare p)) :
    Frame E z p (value (z.num 0) p (after E z).cols) := by
  have first : (parents E z)[0]? = some p := by rw [parents,t];rfl
  refine ⟨parent_lt (std_inL std).1 first,?_⟩
  have eq : localSuffix E z = .node (bare p :: (after E z).cols) := by
    obtain ⟨G,a,h,v,k,_⟩ := localSuffix_spec_G6 (mem_colAddrs_of_parents first)
    obtain rfl := Option.some.inj (v.symm.trans t)
    rw [k,after,follow,h];rfl
  let X := unport p (after E z).cols
  have z' : Tree.map (push (z.num 0)) (Tree.map (·-z.num 0) X) = X := by
    rw [treeMap_map];exact fix_after std (by intro i l;simp [push,shiftVal,Nat.sub_add_cancel l]) t
  have w := congrArg Tree.cols z'
  rw [ker_map_cols] at w
  rw [eq,Tree.cols,segment,List.takeWhile_cons,if_pos (show stays p (bare p) = true from decide_eq_true le_rfl),
    value_eq,rooted,Tree.cols,paintAll,List.map_cons,paint_nil]
  congr 1
  change segment p (after E z).cols = (Tree.map (·-z.num 0) X).cols.map (
    (R5Series.Figure.Gate.fill p) ∘ Tree.mapCol (push (z.num 0)))
  rw [← List.map_map,w];exact (paint_back p _).symm

theorem value_shift (b r p : ℕ) (cs : List Column) :
    value (r+b) (raised b p) (moved b cs) = value r p cs := by
  rw [value_eq,value_eq,unport_shift,shift,treeMap_map]
  have e : (· - (r+b)) ∘ shiftVal 1 b = (· - r) := by
    funext i;simp only [Function.comp_apply,shiftVal];split <;> omega
  rw [e]

theorem at_site (h : Admission x y d)
    (a : (Mark.mk s (bare p) (.node cs)) ∈ visits (mu d+1) d) :
    ∃ z q, Frame y.val.val z q (value (s.length+1) p cs) := by
  let b := x.val.val.cols.length-1
  have w : x.val.val.cols.length = 1+b := by
    have l := width_pos (R5Global.Ordinary.positive ((strong_raw _).mp h.1).1)
    unfold b;omega
  have v := move_visit (raised b) a
  have e : y.val.val.cols = x.val.val.cols ++ (d.map (raised b)).cols := by rw [h.2.2];rfl
  obtain ⟨z,_,n,_,t,u⟩ := locate (π:=[]) (E:=y.val.val) rfl (visit_prepend e v)
  simp only [Mark.extend,Mark.map,List.length_append,List.length_map,level,List.map_nil,List.sum_nil,
    Nat.zero_add,w] at n t u
  have r := detached y.val.property (p:=raised b p) t
  rw [n,show 1+b+s.length = s.length+1+b by omega,u,ker_map_cols,Tree.cols] at r
  rw [← value_shift b];exact ⟨_,_,r⟩

theorem standard (u : Supplied d) : Standard d := by
  intro v m
  obtain ⟨p,x,y,h⟩ := R5ZPaste.supplied_iff.mp u
  have l : v ≤ y.val.val := (bound u m).trans (best_admitted h)
  rcases paid u m with rfl|⟨s,q,cs,rfl,a,_⟩
  · obtain ⟨ds,t,_⟩ := clean_cols ((strong_raw _).mp h.1).1
    obtain ⟨b,k,_⟩ := prefix_cut (x:=x) (cs:=[[]]) (ds:=ds) t
    exact ⟨b,k.symm⟩
  obtain ⟨_,_,e⟩ := at_site h a
  exact e.native y.val.property l

theorem names_strict (h : Admission x y d) (p : DoubleBlock d) (m : v ∈ names d) : v < y.val.val :=
  (bound ⟨p,.inl ⟨x,y,h⟩⟩ m).trans_lt (best_strict p h)
end R5ZBTMaterial
