import R5ZBTMaterialInside

/-! 去挂点、平移及材料的上界，独立于名字的原生性。 -/
set_option maxHeartbeats 1800000
namespace R5ZBTMaterial
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5ZFan R5ZSupportBT R5ZBTZone
open R5WReselectReview (Cut)
open TBMSY.BTBMS.NER.Raw.Scope (OK CheckCol headP nextA ok_cons ok_app generated_ok)
open R4Validity (enc col cell)
open R5Series.Figure.Gate (stripPort fill)

variable {r b p : ℕ} {cs : List Column} {s : Stack} {d v : Forest} {x y : Cut}

abbrev unport (p : ℕ) (cs : List Column) := Tree.node ((segment p cs).map (stripPort p))

theorem shift_bare (b p : ℕ) : movedCol b (bare p) = bare (raised b p) := rfl

theorem raised_mono (b : ℕ) : StrictMono (raised b) := by
  intro i j h; simp only [raised,shiftVal];split_ifs <;> omega

theorem shift_inj (b : ℕ) : Function.Injective (shift 1 b) :=
  StrictMono.injective (fun _ _ h => (shift_lt_shift _ _).mpr h)

theorem unport_shift (b p : ℕ) (cs : List Column) :
    unport (raised b p) (moved b cs) = shift 1 b (unport p cs) := by
  have t : segment (raised b p) (moved b cs) = moved b (segment p cs) := by
    induction cs with
    | nil => rfl
    | cons a cs ih =>
      have k : stays (raised b p) (movedCol b a) = stays p a := by
        cases a with
        | nil => rfl
        | cons e t =>
          change decide (raised b p ≤ raised b e.1) = decide (p ≤ e.1)
          simp only [(raised_mono b).le_iff_le]
      rw [moved,List.map_cons,segment,List.takeWhile_cons,k,segment,List.takeWhile_cons]
      split
      · rw [moved,List.map_cons];exact congrArg _ ih
      rfl
  rw [unport,t,unport,ker_shift_node,moved,List.map_map,List.map_map]
  apply congrArg Tree.node;apply List.map_congr_left
  intro a _
  have e : movedCol b a = bare (raised b p) ↔ a = bare p := by
    rw [← shift_bare]
    have inj : Function.Injective (movedCol b) := by
      intro c t h
      have g : shift 1 b (.node [c]) = shift 1 b (.node [t]) := by
        rw [ker_shift_node,ker_shift_node,List.map_cons,List.map_cons];rw [show Tree.mapCol (shiftVal 1 b) c = _ from h]
      exact (List.cons.inj (Tree.node.inj (shift_inj b g))).1
    exact inj.eq_iff
  change stripPort _ (movedCol b a) = movedCol b (stripPort p a)
  unfold bare at e
  rw [stripPort,stripPort];split_ifs <;> first | rfl | tauto

theorem local_fix (h : Admission x y d)
    (a : (Mark.mk s (bare p) (.node cs)) ∈ visits (mu d+1) d)
    {g : ℕ → ℕ} (fix : ∀ i, s.length+1 ≤ i → g i = i) :
    Tree.map g (unport p cs) = unport p cs := by
  let b := x.val.val.cols.length-1
  have w : x.val.val.cols.length = 1+b := by
    have l := width_pos (R5Global.Ordinary.positive ((strong_raw _).mp h.1).1)
    unfold b;omega
  have v := move_visit (raised b) a
  have z : y.val.val.cols = x.val.val.cols ++ (d.map (raised b)).cols := by rw [h.2.2];rfl
  obtain ⟨c,_,n,_,t,u⟩ := locate (π:=[]) (E:=y.val.val) rfl (visit_prepend z v)
  simp only [Mark.extend,Mark.map,List.length_append,List.length_map,level,List.map_nil,List.sum_nil,
    Nat.zero_add,w] at n t u
  let f := raised b ∘ g ∘ (· - b)
  have id : ∀ i, c.num 0 ≤ i → f i = i := by
    intro i l
    rw [n] at l
    simp only [f,Function.comp_apply,fix _ (by omega : s.length+1 ≤ i-b),raised,shiftVal]
    split <;> omega
  have m := fix_after y.val.property id (p:=raised b p) t
  change Tree.map f (unport (raised b p) (after y.val.val c).cols) = unport _ _ at m
  rw [u,show Tree.map (raised b) (.node cs) = .node (moved b cs) by
    rw [Tree.map,treeMapCols_eq_map],Tree.cols,unport_shift,shift,treeMap_map] at m
  have k : f ∘ shiftVal 1 b = raised b ∘ g := by
    funext i;simp only [f,Function.comp_apply];congr 2;unfold shiftVal;split <;> omega
  apply shift_inj b
  rw [shift,treeMap_map,shift];rw [k] at m;exact m

theorem unport_le (p : ℕ) (cs : List Column) : unport p cs ≤ .node cs := by
  rw [unport,board_le]
  have u : board (segment p cs) ≤ board cs := le_of_not_gt ((List.takeWhile_prefix _).map tokens).le
  apply le_trans _ u
  generalize segment p cs = ds
  induction ds with
  | nil => exact le_rfl
  | cons c ds ih =>
    rw [List.map_cons,stripPort];split
    · next e => rw [e];exact le_of_lt (List.Lex.rel List.Lex.nil)
    exact List.cons_le_cons _ ih

theorem value_eq (r p : ℕ) (cs : List Column) : value r p cs = rooted ((unport p cs).map (· - r)) := by
  rw [value,rename,List.map_cons,show stripPort p (bare p) = [] by simp [bare,stripPort]];rfl

theorem site_bound (h : Admission x y d)
    (a : (Mark.mk s (bare p) (.node cs)) ∈ visits (mu d+1) d) :
    value (s.length+1) p cs ≤ material (s.length+1) (.node cs) := by
  rw [value_eq,material,rooted_le,← not_lt,← shift_lt_shift 0 (s.length+1),not_lt]
  apply le_trans _ (remove_le.mp le_rfl)
  rw [shift,treeMap_map,local_fix h a (by intro i l;simp [shiftVal,Nat.sub_add_cancel l])]
  exact unport_le p cs

theorem bound (u : Supplied d) (m : v ∈ names d) : v ≤ best d := by
  obtain ⟨_,_,_,h⟩ := R5ZPaste.supplied_iff.mp u
  rcases paid u m with rfl|⟨s,p,cs,rfl,t,q⟩
  · exact (best_le.mp (le_refl _)).1
  exact (site_bound h t).trans (best_ge t q)

theorem upper (u : Supplied d) : Upper d := upper_of_bound u (fun _ m => bound u m)
end R5ZBTMaterial
