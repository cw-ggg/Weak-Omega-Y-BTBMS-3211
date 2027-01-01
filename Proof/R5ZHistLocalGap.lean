import R5ZHistLocalMargin
/-! 在本根以前留空。只访问从本根起的对应行。 -/
set_option autoImplicit false
namespace R5Z.HistLocal
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History R5Z.HistRun
variable {w d x y z i j p q : ℕ} {A B P R T U X Y : Stack} {a b c l r : Column}
  {D E F G H J K V : Forest} {s Q : List Key} {t u : Patch} {L : List Patch} {o : ColAddr}

theorem stack_read (l : w ≤ A.length) (len : R.length=A.length+d)
    (lo : A.length ≤ x) (hi : x < (A ++ B).length) :
    PhysBT.read (R ++ B.map (move w d)) (shiftVal w d x) = moved w d (PhysBT.read (A ++ B) x) := by
  have e := l.trans lo
  have k : x-A.length < B.length := by rw [List.length_append] at hi;omega
  rw [PhysBT.read,PhysBT.read,shiftVal,if_pos e,List.getElem?_append_right lo,
    List.getElem?_append_right (by omega : R.length ≤ x+d),len,Nat.add_sub_add_right,
    List.getElem?_map,List.getElem?_eq_getElem k];exact moved_inner _ e _

theorem stack_walk (l : w ≤ A.length) (len : R.length=A.length+d)
    (hi : x < (A ++ B).length) (e : Walk (A ++ B) Q A.length x) :
    Walk (R ++ B.map (move w d)) (fees w d Q) (shiftVal w d A.length) (shiftVal w d x) := by
  induction e with
  | stop => exact .stop
  | @next p q u t y ih =>
    refine .next ((ker_shiftVal_strictMono _ _) u) ?_ (ih (u.trans hi))
    rw [stack_read l len ((walk_le y).trans u.le) hi,moved_send,t];rfl

theorem stack_exit (l : w ≤ A.length) (len : R.length=A.length+d) (e : Exit (A ++ B) c i A.length) :
    Exit (R ++ B.map (move w d)) (move w d c) i R.length := by
  obtain ⟨p,f,v,path,u,eq⟩ := e
  have k := (walk_le path).trans_lt v
  have z : (R ++ B.map (move w d)).length = (A ++ B).length+d := by simp [len];omega
  have y : R.length=shiftVal w d A.length := by rw [shiftVal,if_pos l,len]
  rw [Exit,z,moved_inner d (l.trans k.le),y]
  simp only [moved_due,moved_parent,f,Option.map_some]
  refine ⟨_,rfl,by rw [shiftVal];split <;> omega,stack_walk l len v path,?_,?_⟩
  · intro g m
    rw [moved,← List.map_drop] at m
    obtain ⟨a,b,rfl⟩ := List.mem_map.mp m
    exact (ker_shiftVal_strictMono _ _) (u a b)
  rw [stack_read l len le_rfl k,moved_rest,← eq,moved,List.map_drop]

theorem stack_return (l : w ≤ A.length) (len : R.length=A.length+d)
    (e : ReturnAt A.length a (A ++ [a] ++ B) c i) :
    ReturnAt R.length (move w d a) (R ++ [move w d a] ++ B.map (move w d)) (move w d c) i := by
  obtain ⟨ex,h,u⟩ := e
  rw [List.append_assoc] at ex
  have f := stack_exit l len ex
  rw [List.map_append,List.map_singleton,← List.append_assoc] at f
  refine ⟨f,?_⟩
  rw [show (R ++ [move w d a] ++ B.map (move w d)).length = (A ++ [a] ++ B).length+d by simp [len];omega,
    show priceRow ((A ++ [a] ++ B).length+d) (move w d c) = moved w d (priceRow (A ++ [a] ++ B).length c) from
      moved_inner d (by simp;omega) c,moved_due,len,
    show priceRow (A.length+d) (move w d a) = moved w d (priceRow A.length a) from moved_inner d l a]
  constructor
  · rw [← fees_two w d,fees_lt];exact h
  intro j m
  rw [moved_mark] at m
  rw [moved_due,fees_lt];exact u _ m

theorem shift_square (l : w ≤ x) (d n : ℕ) (F : Forest) :
    shift (x+d) n (shift w d F) = shift w d (shift x n F) := by
  unfold shift;rw [treeMap_map,treeMap_map];congr 1;funext t
  simp only [Function.comp_apply,shiftVal];split_ifs <;> omega

theorem margin_drop_gap (g : Gap w d A R) (h : Margin R (move w d a) (shift w d F)) : Margin A a F := by
  intro B c H i v t
  have l := g.start
  have f := v.moveMany (show w ≤ (A ++ [a]).length by simp;omega) d
  rw [show (A ++ [a]).length+d=(R ++ [move w d a]).length by simp [g.len];omega] at f
  have y := h _ _ _ i f (stack_return l g.len t)
  rw [show (R ++ [move w d a] ++ B.map (move w d)).length - R.length =
    (A ++ [a] ++ B).length-A.length by simp,g.len,shift_square l] at y
  exact le_of_not_gt (fun m => y.not_gt ((shift_lt_shift _ _).mpr m))

theorem margins_drop_gap (g : Gap w d A B) (h : Margins B (R.map (move w d))) : Margins A R := by
  intro P c T e p
  have u := g.append P
  have pub : Public (B ++ P.map (move w d) ++ [move w d c]) (B ++ P.map (move w d)).length := by
    simpa [Active] using (u.active [] c).mp (by simpa [Active] using p)
  have y := h _ _ _ (by rw [e,List.map_append,List.map_cons]) pub
  rw [← Phys.shift_cols] at y
  exact margin_drop_gap u y

theorem read_margins (h : Host A b) (sel : Selection A b s P V D) (er : Early A.length s)
    (old : Margins (A ++ [b]) D.cols) :
    Margins (A ++ [b]) (headColumn A.length (A.length+1) b s :: V.cols) := by
  have y := gap_insert h.sound (by simp) P
  rw [List.length_append,List.length_singleton] at y
  apply margins_drop_gap y
  rw [List.map_cons,crown_shift h.ear er,← PhysBT.shift_cols]
  apply margins_drop
  have m := sel.tree
  rw [List.append_assoc,List.singleton_append] at m
  exact margins_prefix old m

end R5Z.HistLocal
