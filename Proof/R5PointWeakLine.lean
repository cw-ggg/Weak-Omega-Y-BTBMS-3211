import R5PointWeakCopy

/-! 接在 A 之后的一列宽复制。 -/
set_option autoImplicit false
namespace R5PointWeak
open OmegaY OmegaY.Expansion OmegaY.Canonical R5PointWeak.Copy
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000

structure Line where
  t : ℕ
  root : Ref
  marks : Array (List Ref)
  bounds : List Row
  col : ℕ → Column
  num : ℕ → ℕ

namespace Line
variable (l : Line)

def init := data (X 4 l.t)
def start := data (X 4 (l.t-1))
def top := (l.init[5]?).bind Array.back?
def rows := (l.top.map Cell.row).toList ++
  (((l.init[l.root.column]?.getD #[]).toList.take (l.root.index+1)).reverse.filterMap fun c =>
    if c.row = 0 then none else some c.row)

def Setup : Prop :=
  l.top.bind Cell.left = some l.root ∧
  l.rows.map Row.toList = l.bounds.map Row.toList ∧
  markers l.start l.root = .ok l.marks

def Start : Prop :=
  1 < l.t ∧ l.root.column = 4 ∧ l.Setup ∧ l.start.size = 6 ∧
  (l.start[2]?).map (fun c => fullSummary #[c]) = some (fullSummary #[entry 0 2]) ∧
  (l.start[5]?).map (fun c => fullSummary #[c]) = some (fullSummary #[l.col 0]) ∧
  Expansion.bottomValues l.start.pop = A 4 ∧
  (copyBlock l.start l.marks l.bounds 4 1 1).map fullSummary =
    .ok (fullSummary (l.start.push (l.col 1)))


def lane (n x y a b : ℕ) : Column :=
  #[phantom,⟨1,x,some ⟨4+n,0⟩⟩,⟨2,y,some ⟨a,1⟩⟩,⟨3,1,some ⟨b,2⟩⟩]

def five : Line := ⟨5,⟨4,1⟩,#[[],[],[],[],[],[⟨5,0⟩]],[2,1],
  fun n => lane n 4 2 2 2,fun _ => 4⟩

def seven : Line := ⟨7,⟨4,2⟩,#[[],[],[],[],[],[⟨5,1⟩,⟨5,0⟩]],[3,2,1],
  fun n => lane n (6+n*2) 2 (4+n) 2,fun n => 6+n*2⟩

noncomputable def price : ℕ → ℕ
  | 0 => 7
  | n+1 => (4+n) + price n

noncomputable def eight : Line := ⟨8,⟨4,3⟩,#[[],[],[],[],[],[⟨5,2⟩,⟨5,1⟩,⟨5,0⟩]],[4,3,2,1],
  fun n => lane n (price n) (3+n) (4+n) (4+n),price⟩

private theorem five_start : five.Start := by unfold Start;cbv
private theorem seven_start : seven.Start := by unfold Start;cbv
private theorem eight_start : eight.Start := by unfold Start;cbv

theorem prep (p : Preparation (A 4) l.t) (s : l.Setup) :
    p.reduced = l.start ∧ p.root.column = l.root.column ∧ p.marked = l.marks ∧ p.boundaries = l.bounds := by
  have a : p.initial = l.init := by
    unfold init data X; rw [p.initial_build];rfl
  have b : p.reduced = l.start := by
    unfold start data X; rw [p.reduced_build];rfl
  have u : l.top = some p.lastTop := by unfold top;rw [← a];exact p.initial_top
  obtain ⟨tr,bd,m⟩ := s
  rw [u] at tr
  have w : p.root = l.root := Option.some.inj (p.top_left.symm.trans tr)
  refine ⟨b,congrArg Ref.column w,?_,?_⟩
  · have d := p.markers_built
    rw [b,w] at d
    exact Except.ok.inj (d.symm.trans m)
  · have val := List.map_injective_iff.mpr (Function.LeftInverse.injective
      (f:=Row.toList) (g:=Row.ofList) recover_row) bd
    rw [← val,Preparation.boundaries,a,w,rows,u]
    rfl


def Next : Prop := ∀ (n : ℕ) (m : Mountain), m[2]? = some (entry 0 2) →
    m[5]? = some (l.col 0) → m[4+(n+2)]? = some (l.col (n+1)) →
    ∃ refs, l.bounds.mapM (below m (4+(n+2))) = .ok refs ∧
      copyColumn m l.marks refs 5 (n+2) 4 = .ok (l.col (n+2))

section
attribute [local cbv_opaque] Nat.add Nat.mul Nat.le Nat.lt GetElem?.getElem? view fixed
attribute [local cbv_eval] fixed_read view_read lt_add
@[local cbv_opaque] private def delta (n : ℕ) := n+2
@[local cbv_eval] private theorem test_delta (a b n : ℕ) :
    test (Nat.add a (delta n)) b = (if b < a+2 then false else decide (n = b-(a+2))) := by
  unfold test delta; change decide (a+(n+2) = b) = _
  split
  · exact decide_eq_false (by omega)
  · simp only [show (a+(n+2) = b) = (n = b-(a+2)) by apply propext;omega]

private def cmp (a b n : ℕ) := if a < b+2 then True else a-(b+2) < n
@[local cbv_eval] private theorem lt_delta (a b n : ℕ) :
    Nat.lt a (Nat.add b (delta n)) = cmp a b n := by
  change (a < b+(n+2)) = _; unfold cmp; split
  · exact eq_true (by omega)
  · apply propext;omega
@[local cbv_eval] private theorem cmp_shift (a b n : ℕ) :
    cmp (Nat.add a (delta n)) b n = (a < b) := by
  rw [← lt_delta,lt_add]

private theorem five_next : five.Next := by
  intro n m ha hb hc
  change m[4+delta n]? = _ at hc
  refine ⟨[⟨4+delta n,1⟩,⟨4+delta n,0⟩],?_,?_⟩
  · change List.mapM (below (view _ _ _ _ _ hc hc) (4+delta n)) _ = _
    cbv
  · change copyColumn (fixed (fixed (view _ _ _ _ _ hc hc) _ _ ha) _ _ hb) _ _ _ (delta n) _ =
      .ok (five.col (delta n))
    apply col_eq
    cbv

private theorem seven_next : seven.Next := by
  intro n m ha hb hc
  change m[4+delta n]? = _ at hc
  refine ⟨[⟨4+delta n,2⟩,⟨4+delta n,1⟩,⟨4+delta n,0⟩],?_,?_⟩
  · change List.mapM (below (view _ _ _ _ _ hc hc) (4+delta n)) _ = _
    cbv
  · change copyColumn (fixed (fixed (view _ _ _ _ _ hc hc) _ _ ha) _ _ hb) _ _ _ (delta n) _ =
      .ok (seven.col (delta n))
    apply col_eq
    cbv
    simp only [show Nat.add 6 (Nat.mul (Nat.add n 1) 2) ≠ 0 from
      Nat.ne_of_gt (Nat.add_pos_left (by decide) _),↓reduceIte]
    cbv
    rw [show Nat.add 2 (Nat.add 6 (Nat.mul (Nat.add n 1) 2)) = Nat.add 6 (Nat.mul (delta n) 2) by
      change 2+(6+(n+1)*2) = 6+(n+2)*2;omega]

private theorem price_pos (n : ℕ) : price n ≠ 0 := by
  cases n with
  | zero => decide
  | succ n => rw [price];omega

attribute [local cbv_opaque] price
private theorem eight_next : eight.Next := by
  intro n m ha hb hc
  change m[4+delta n]? = _ at hc
  change m[5]? = some (lane 0 7 3 4 4) at hb
  refine ⟨[⟨4+delta n,3⟩,⟨4+delta n,2⟩,⟨4+delta n,1⟩,⟨4+delta n,0⟩],?_,?_⟩
  · change List.mapM (below (view _ _ _ _ _ hc hc) (4+delta n)) _ = _
    cbv
  · change copyColumn (fixed (fixed (view _ _ _ _ _ hc hc) _ _ ha) _ _ hb) _ _ _ (delta n) _ =
      .ok (eight.col (delta n))
    apply col_eq
    cbv
    simp only [show Nat.add 3 (Nat.add n 1) ≠ 0 from
      Nat.ne_of_gt (Nat.add_pos_left (by decide) _),↓reduceIte]
    cbv
    simp only [price_pos,↓reduceIte]
    cbv
    rw [show Nat.add 1 (Nat.add 3 (Nat.add n 1)) = Nat.add 3 (delta n) by
          change 1+(3+(n+1)) = 3+(n+2);omega,
        show price (delta n) = Nat.add (Nat.add 3 (delta n)) (price (Nat.add n 1)) by
          change price (n+1+1) = (3+(n+2))+price (n+1)
          rw [price,show 4+(n+1) = 3+(n+2) by omega]]
end

private theorem transition (s : l.Start) (q : l.Next) (n : ℕ) (m : Mountain) (w : m.size = 6+n)
    (a : m[2]? = some (entry 0 2)) (b : m[5]? = some (l.col 0))
    (c : m[5+n]? = some (l.col n)) (z : n = 0 → m = l.start) :
    copyBlock m l.marks l.bounds 4 1 (n+1) = .ok (m.push (l.col (n+1))) := by
  cases n with
  | zero =>
    obtain ⟨_,_,_,_,_,_,_,h⟩ := s
    rw [z rfl]
    cases e : copyBlock l.start l.marks l.bounds 4 1 1 with
    | error => rw [e] at h; contradiction
    | ok => rw [e] at h;exact congrArg Except.ok (summary_injective (Except.ok.inj h))
  | succ n =>
    rw [show 5+(n+1) = 4+(n+2) by omega] at c
    obtain ⟨r,f,g⟩ := q n m a b c
    unfold copyBlock
    rw [show m.size-1 = 4+(n+2) by omega,f]
    simp only [show List.range 1 = [0] from rfl,List.forIn_cons,List.forIn_nil,
      show 4+0+1 = 5 from rfl,Nat.mul_one,show m.size = 5+(n+2) by omega,
      ne_eq,not_true_eq_false,↓reduceIte,g,Bind.bind,Except.bind,pure,Except.pure]

def word (n : ℕ) := A 4 ++ (List.range n).map l.num

theorem append_back {m : Mountain} {i : ℕ} {c : Column} (w : m.size = i+1)
    (h : m[i]? = some c) : m = m.pop.push c := by
  apply Array.ext
  · simp only [Array.size_push,Array.size_pop];omega
  intro j hj _
  by_cases z : j < m.pop.size
  · rw [Array.getElem_push_lt z,Array.getElem_pop]
  · rw [Array.size_pop] at z
    obtain rfl : j = i := by omega
    rw [Array.getElem_push,dif_neg (by rw [Array.size_pop];omega)]
    exact Option.some.inj ((Array.getElem?_eq_getElem hj).symm.trans h)

private theorem line_digits (s : l.Start) (q : l.Next)
    (r : ∀ n, ((l.col n)[1]?.getD phantom).value = l.num n)
    (p : Preparation (A 4) l.t) (n : ℕ) :
    Expansion.bottomValues (p.physicalBlock s.1 n).pop = l.word n := by
  obtain ⟨e,h,t,u⟩ := l.prep p s.2.2.1
  have ⟨_,cr,_,w,a,b,c,_⟩ := s
  let M := p.physicalBlock s.1
  have start0 : M 0 = l.start := (p.physicalBlock_zero s.1).trans e
  suffices H : (M n).size = 6+n ∧ (M n)[2]? = some (entry 0 2) ∧
      (M n)[5]? = some (l.col 0) ∧ (M n)[5+n]? = some (l.col n) ∧
      Expansion.bottomValues (M n).pop = l.word n from H.2.2.2.2
  induction n with
  | zero => rw [start0]; exact ⟨w,read_eq a,read_eq b,read_eq b,by simpa [word] using c⟩
  | succ n ih =>
    obtain ⟨size,d2,d5,dj,ds⟩ := ih
    obtain ⟨_,g,_⟩ := p.physicalBlock_step_history s.1 n
    rw [t,u,h.trans cr,show p.reduced.size = 6 by rw [e,w]] at g
    have st : M (n+1) = (M n).push (l.col (n+1)) := Except.ok.inj (g.symm.trans
      (l.transition s q n (M n) size d2 d5 dj (fun eq => eq ▸ start0)))
    rw [st,Array.pop_push,Array.size_push,Array.getElem?_push,Array.getElem?_push,
      Array.getElem?_push,size,if_neg (by omega),if_neg (by omega),if_pos (by omega)]
    refine ⟨by omega,d2,d5,rfl,?_⟩
    rw [append_back (by omega) dj]
    unfold Expansion.bottomValues at ds ⊢
    rw [Array.toList_push,List.map_append,ds,List.map_singleton,r]
    simp [word,List.range_succ]

theorem expand_line (s : l.Start) (q : l.Next)
    (r : ∀ n, ((l.col n)[1]?.getD phantom).value = l.num n) (n : ℕ) :
    expand (X 4 l.t) n = .ok (l.word n) := by
  obtain ⟨p⟩ := preparation_total [4,2,6,4] l.t (by simp) s.1
  have h : expandDiagram (X 4 l.t) n = .ok (p.physicalBlock s.1 n).pop :=
    p.expandDiagram_eq_spliceMountain_all s.1 n
  have g : Legal (X 4 l.t) := build_success_legal p.initial_build
  obtain ⟨_,hm,v⟩ := expandDiagram_total g n
  obtain rfl := Except.ok.inj (hm.symm.trans h)
  unfold expand
  rw [h]
  exact (valuesOf_eq_bottomValues v).trans (congrArg Except.ok (l.line_digits s q r p n))

theorem expand5 (n : ℕ) : expand (X 4 5) n = .ok (A 4 ++ List.replicate n 4) := by
  have h := five.expand_line five_start five_next (fun _ => rfl) n
  change expand (X 4 5) n = .ok (A 4 ++ (List.range n).map (fun _ => 4)) at h
  simpa using h

theorem expand7 (n : ℕ) : expand (X 4 7) n = .ok (A 4 ++ (List.range n).map fun i => 6+i*2) :=
  seven.expand_line seven_start seven_next (fun _ => rfl) n

theorem expand8 (n : ℕ) : expand (X 4 8) n = .ok (A 4 ++ (List.range n).map price) :=
  eight.expand_line eight_start eight_next (fun _ => rfl) n

end Line
end R5PointWeak
