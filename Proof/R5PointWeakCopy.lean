import R5PointWeak

/-! 固定切根的逐列计算。 -/
set_option autoImplicit false
namespace R5PointWeak.Copy
open OmegaY OmegaY.Expansion OmegaY.Canonical
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000

def entry (d v : ℕ) : Column :=
  #[phantom,⟨1,v,some ⟨1+d,0⟩⟩,⟨2,1,some ⟨d,1⟩⟩]

def peak (d v : ℕ) : Column :=
  #[phantom,⟨1,v,some ⟨2+d,0⟩⟩,⟨2,4,some ⟨2+d,1⟩⟩,⟨3,3,some ⟨2+d,2⟩⟩,
    ⟨Row.ofList [0,1],2,some ⟨2+d,2⟩⟩,⟨Row.ofList [0,0,1],1,some ⟨2+d,2⟩⟩]

def marks : Array (List Ref) := #[[],[],[],[⟨3,2⟩,⟨3,1⟩,⟨3,0⟩],[⟨4,1⟩,⟨4,0⟩]]
def refs (d : ℕ) : List Ref := [⟨2+d,2⟩,⟨2+d,1⟩,⟨2+d,0⟩]

/-- 在固定源列及移动根处读列。 -/
def view (m : Mountain) (i j : ℕ) (c d : Column)
    (_hi : m[i]? = some c) (_hj : m[j]? = some d) : Mountain := m

theorem recover_row (r : Row) : Row.ofList r.toList = r := by
  apply Row.ext
  intro i
  rw [Row.coeff_ofList,Row.toList,List.getElem?_map]
  by_cases h : i < r.coeffs.support.sup (fun x => x+1)
  · rw [List.getElem?_range h];rfl
  rw [List.getElem?_eq_none (by rw [List.length_range];exact le_of_not_gt h)]
  symm
  change r.coeffs i = 0
  by_contra bad
  exact h (Finset.le_sup (f:=fun x => x+1) (Finsupp.mem_support_iff.mpr bad))

theorem summary_injective : Function.Injective fullSummary := by
  have f : Function.Injective (fun c : Cell =>
      (c.row.toList,c.value,c.left.map fun r => (r.column,r.index))) := by
    rintro ⟨x,a,b⟩ ⟨y,d,e⟩ eq
    simp only [Prod.mk.injEq] at eq
    have r := congrArg Row.ofList eq.1
    rw [recover_row,recover_row] at r
    have q : b = e := Option.map_injective (f:=fun u : Ref => (u.column,u.index))
      (by rintro ⟨_,_⟩ ⟨_,_⟩ h;simpa using h) eq.2.2
    rw [r,q,eq.2.1]
  exact fun _ _ h => Array.ext' (List.map_injective_iff.mpr
    (fun _ _ e => Array.ext' (List.map_injective_iff.mpr f e)) h)

theorem col_eq {r : Result Column} {c : Column}
    (h : r.map (fun d => fullSummary #[d]) = .ok (fullSummary #[c])) : r = .ok c := by
  cases r with
  | error => contradiction
  | ok d =>
    have q : #[d] = #[c] := summary_injective (Except.ok.inj h)
    exact congrArg Except.ok (Option.some.inj (congrArg (fun m : Mountain => m[0]?) q))

section
attribute [local cbv_opaque] Nat.add Nat.mul Nat.le Nat.lt GetElem?.getElem? view
@[local cbv_eval] theorem view_read {r : ℕ} (m : Mountain) (i j : ℕ) (c d : Column)
    (hi : m[i]? = some c) (hj : m[j]? = some d) :
    (view m i j c d hi hj)[r]? = (if r = i then some c else if r = j then some d else m[r]?) := by
  split_ifs with h h' <;> simp_all [view]

@[local cbv_eval] theorem lt_add (a b n : ℕ) :
    Nat.lt (Nat.add a n) (Nat.add b n) = (a < b) := by
  change (a+n<b+n) = _; simp

@[local cbv_opaque] private def shift (n : ℕ) := n+4
@[local cbv_eval] theorem same_shift (a b n : ℕ) :
    (Nat.add a (shift n) = Nat.add b (shift n)) = (a = b) := by
  change (a+shift n = b+shift n) = _;simp

def test (i j : ℕ) : Bool := decide (i=j)
@[local cbv_eval] theorem test_shift (a b n : ℕ) :
    test (Nat.add a (shift n)) b = (if b < a+4 then false else decide (n = b-(a+4))) := by
  unfold test shift; change decide (a+(n+4) = b) = _
  split
  · exact decide_eq_false (by omega)
  · simp only [show (a+(n+4) = b) = (n = b-(a+4)) by apply propext;omega]

@[local cbv_opaque] def fixed (m : Mountain) (i : ℕ) (c : Column) (_h : m[i]? = some c) := m
@[local cbv_eval] theorem fixed_read {r : ℕ} (m : Mountain) (i : ℕ) (c : Column)
    (h : m[i]? = some c) :
    (fixed m i c h)[r]? = (if test r i then some c else m[r]?) := by
  by_cases e : r = i <;> simp [fixed,test,e,h]

private theorem copy_peak (n v : ℕ) (m : Mountain) (hi : m[3]? = some (peak 0 6))
    (hj : m[2+shift n]? = some (entry (shift n) (v+3))) :
    copyColumn m marks (refs (shift n)) 3 (shift n) 2 = .ok (peak (shift n) (4+(v+3))) := by
  change copyColumn (fixed (view _ _ _ _ _ hj hj) _ _ hi) _ _ _ _ _ = _
  apply col_eq
  cbv

private theorem copy_entry (n v : ℕ) (m : Mountain) (hi : m[4]? = some (entry 2 3))
    (hj : m[2+shift n]? = some (entry (shift n) (v+3)))
    (hk : m[3+shift n]? = some (peak (shift n) (4+(v+3)))) :
    copyColumn m marks (refs (shift n)) 4 (shift n) 2 = .ok (entry (2+shift n) (1+(v+3))) := by
  change copyColumn (fixed (view _ _ _ _ _ hj hk) _ _ hi) _ _ _ _ _ = _
  apply col_eq
  cbv
  simp only [show Nat.add v 3 ≠ 0 from Nat.succ_ne_zero _, ↓reduceIte]
  cbv
  rw [show Nat.add 1 (Nat.add 2 (shift n)) = Nat.add 3 (shift n) from (Nat.add_assoc 1 2 _).symm]

private theorem references (n v : ℕ) (m : Mountain)
    (hj : m[2+shift n]? = some (entry (shift n) (v+3))) :
    ([3,2,1] : List Row).mapM (below m (2+shift n)) = .ok (refs (shift n)) := by
  change List.mapM (below (view _ _ _ _ _ hj hj) _) _ = _
  cbv
end

private theorem copy_pair (n v : ℕ) (m : Mountain) (hm : m.size = 3+shift n)
    (ha : m[3]? = some (peak 0 6)) (hb : m[4]? = some (entry 2 3))
    (hc : m[2+shift n]? = some (entry (shift n) (v+3)))
    (b : ℕ) (he : b*2 = shift n) : copyBlock m marks [3,2,1] 2 2 b =
      .ok ((m.push (peak (shift n) (4+(v+3)))).push (entry (2+shift n) (1+(v+3)))) := by
  have h4 : 4 ≠ m.size := by rw [hm];unfold shift;omega
  have f := copy_peak n v m ha hc
  have g := copy_entry n v (m.push (peak (shift n) (4+(v+3))))
    (by rw [Array.getElem?_push,if_neg h4,hb])
    (by rw [Array.getElem?_push,if_neg (by omega),hc])
    (by rw [← hm,Array.getElem?_push_size])
  unfold copyBlock
  have hs : m.size-1 = 2+shift n := by omega
  rw [hs,references n v m hc]
  simp only [show List.range 2 = [0,1] from rfl,List.forIn_cons,List.forIn_nil,he,
    show 2+0+1 = 3 from rfl,show 2+1+1 = 4 from rfl,Array.size_push,hm,
    show 3+shift n+1 = 4+shift n by omega,ne_eq,not_true_eq_false,↓reduceIte,
    f,g,Bind.bind,Except.bind,pure,Except.pure]


def data (s : List ℕ) := (build s).toOption.getD #[]
private def base := data [1,4,2,6,3]
private abbrev Prep := Preparation [1,4,2,6] 4

private theorem top_ref : (((data (A 4))[4]?).bind Array.back?).bind Cell.left = some ⟨2,2⟩ := by cbv
private theorem top_row : (((data (A 4))[4]?).bind Array.back?).map (fun t => t.row.toList) = some [3] := by cbv
private theorem root_rows :
    ((((data (A 4))[2]?.getD #[]).toList.take 3).reverse.filterMap (fun c =>
      if c.row = 0 then none else some c.row)).map Row.toList = [[2],[1]] := by cbv
private theorem marks_eq : markers base ⟨2,2⟩ = .ok marks := by cbv
private theorem prep (p : Prep) :
    p.reduced = base ∧ p.root.column = 2 ∧ p.marked = marks ∧ p.boundaries = [3,2,1] := by
  have a : p.initial = data (A 4) := by
    unfold data; rw [show build (A 4) = .ok p.initial from p.initial_build];rfl
  have b : p.reduced = base := by
    unfold base data;rw [show build [1,4,2,6,3] = .ok p.reduced from p.reduced_build];rfl
  have u := p.initial_top
  rw [a] at u
  have w : p.root = ⟨2,2⟩ := by
    apply Option.some.inj
    rw [← p.top_left]
    have h := congrArg (fun c : Option Cell => c.bind Cell.left) u
    exact h.symm.trans top_ref
  refine ⟨b,by rw [w],?_,?_⟩
  · have d := p.markers_built
    rw [b,w] at d
    exact Except.ok.inj (d.symm.trans marks_eq)
  · apply List.map_injective_iff.mpr (Function.LeftInverse.injective (f:=Row.toList) (g:=Row.ofList) recover_row)
    rw [Preparation.boundaries,a,w,List.map_cons]
    have h := congrArg (fun c : Option Cell => c.map (fun t => t.row.toList)) u
    have r : p.lastTop.row.toList = [3] := Option.some.inj (h.symm.trans top_row)
    rw [r]
    exact congrArg (List.cons [3]) root_rows

private theorem first_pair : copyBlock base marks [3,2,1] 2 2 1 =
    .ok ((base.push (peak 2 7)).push (entry 4 4)) := by
  suffices q : (copyBlock base marks [3,2,1] 2 2 1).map fullSummary =
      .ok (fullSummary ((base.push (peak 2 7)).push (entry 4 4))) by
    cases h : copyBlock base marks [3,2,1] 2 2 1 with
    | error => rw [h] at q;contradiction
    | ok => rw [h] at q;exact congrArg Except.ok (summary_injective (Except.ok.inj q))
  cbv

private noncomputable def tower : ℕ → Mountain
  | 0 => base
  | n+1 => ((tower n).push (peak (2+n*2) (7+n))).push (entry (4+n*2) (4+n))

theorem read_eq {c : Column} {r : Option Column}
    (h : r.map (fun d => fullSummary #[d]) = some (fullSummary #[c])) : r = some c := by
  cases r with
  | none => contradiction
  | some d =>
    have q : #[d] = #[c] := summary_injective (Option.some.inj h)
    exact congrArg (fun m : Mountain => m[0]?) q

private theorem size0 : base.size = 5 := by cbv
private theorem read3 : base[3]? = some (peak 0 6) := by apply read_eq;cbv
private theorem read4 : base[4]? = some (entry 2 3) := by apply read_eq;cbv

private theorem shape (n : ℕ) :
    (tower n).size = 5+n*2 ∧ (tower n)[3]? = some (peak 0 6) ∧
    (tower n)[4]? = some (entry 2 3) ∧
    (tower n)[4+n*2]? = some (entry (2+n*2) (3+n)) := by
  induction n with
  | zero => exact ⟨size0,read3,read4,read4⟩
  | succ n ih =>
    obtain ⟨w,h3,h4,_⟩ := ih
    rw [tower]
    simp only [Array.size_push,Array.getElem?_push,w]
    rw [if_neg (show 3 ≠ 5+n*2+1 by omega),if_neg (show 3 ≠ 5+n*2 by omega),h3,
        if_neg (show 4 ≠ 5+n*2+1 by omega),if_neg (show 4 ≠ 5+n*2 by omega),h4,
        if_pos (show 4+(n+1)*2 = 5+n*2+1 by omega),show 2+(n+1)*2 = 4+n*2 by omega,
        show 3+(n+1) = 4+n by omega]
    exact ⟨by omega,rfl,rfl,rfl⟩

private theorem run (n : ℕ) : copyBlock (tower n) marks [3,2,1] 2 2 (n+1) = .ok (tower (n+1)) := by
  cases n with
  | zero => exact first_pair
  | succ n =>
    obtain ⟨w,h3,h4,h⟩ := shape (n+1)
    have l : 2+(n+1)*2 = shift (n*2) := by unfold shift;omega
    have b : 4+(n+1)*2 = 2+shift (n*2) := by omega
    rw [b,l,show 3+(n+1) = (n+1)+3 by omega] at h
    rw [tower.eq_2 (n+1),b,l,show 7+(n+1) = 4+((n+1)+3) by omega,
        show 4+(n+1) = 1+((n+1)+3) by omega]
    exact copy_pair _ _ _ (by omega) h3 h4 h _ (by omega)

private theorem block (p : Prep) (n : ℕ) : p.physicalBlock (by decide) n = tower n := by
  obtain ⟨b,r,h,t⟩ := prep p
  induction n with
  | zero => rw [p.physicalBlock_zero];exact b
  | succ n ih =>
    obtain ⟨_,g,_⟩ := p.physicalBlock_step_history (by decide) n
    rw [ih,h,t,r,b,size0] at g
    exact Except.ok.inj (g.symm.trans (run n))

private theorem initial : Expansion.bottomValues base.pop = blocks 4 0 := by cbv

private theorem digits (n : ℕ) : Expansion.bottomValues (tower n).pop = blocks 4 n := by
  induction n with
  | zero => exact initial
  | succ n ih =>
    obtain ⟨w,_,_,h⟩ := shape n
    have f : tower n = (tower n).pop.push (entry (2+n*2) (3+n)) := by
      rw [show 4+n*2 = (tower n).size-1 by omega] at h
      have a := Array.getElem?_eq_getElem (xs:=tower n) (i:=(tower n).size-1) (by omega)
      rw [a] at h
      rw [← Option.some.inj h]
      apply Array.ext
      · simp only [Array.size_push,Array.size_pop];omega
      intro i hi hi2
      by_cases l : i < (tower n).pop.size
      · rw [Array.getElem_push_lt l,Array.getElem_pop]
      · have t : i = (tower n).size-1 := by rw [Array.size_pop] at l;omega
        subst i
        simp only [Array.getElem_push,Array.size_pop,lt_self_iff_false,↓reduceDIte]
    rw [tower,Array.pop_push]
    conv => lhs; arg 1; arg 1; rw [f]
    unfold Expansion.bottomValues at *
    rw [Array.toList_push,Array.toList_push,List.map_append,List.map_append,ih]
    unfold blocks
    rw [List.range_succ (n:=n+1),List.flatMap_append]
    simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,List.append_assoc,
      show 2+(n+1) = 3+n by omega,show 4+2+(n+1) = 7+n by omega]
    rfl

open OmegaY.Expansion.Dynamics OmegaY.PTO

theorem a4_expand (n : ℕ) : expand (A 4) n = .ok (blocks 4 n) := by
  obtain ⟨p⟩ := preparation_total [4,2,6] 4 (by simp) (by decide)
  have h : expandDiagram (A 4) n = .ok (tower n).pop := by
    have h := p.expandDiagram_eq_spliceMountain_all (by decide) n
    rw [Preparation.spliceMountain,block] at h
    exact h
  have g : Legal (A 4) := build_success_legal p.initial_build
  obtain ⟨m,hm,v⟩ := expandDiagram_total g n
  obtain rfl := Except.ok.inj (hm.symm.trans h)
  have val := valuesOf_eq_bottomValues v
  unfold expand
  rw [h]
  change valuesOf _ = _
  rw [val,digits]

theorem a4_children (n : ℕ) : (child a4 n).val.val = blocks 4 n := by
  apply next_eq_of_run
  rw [a4_values]
  exact a4_expand n

end R5PointWeak.Copy
