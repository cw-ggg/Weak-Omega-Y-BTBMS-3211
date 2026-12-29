import R5PointWeakLine

/-! A 后添 6 的三列复制。 -/
set_option autoImplicit false
namespace R5PointWeak.Triple
open OmegaY OmegaY.Expansion OmegaY.Canonical R5PointWeak.Copy
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000

def marks : Array (List Ref) :=
  #[[],[],[],[⟨3,2⟩,⟨3,1⟩,⟨3,0⟩],[⟨4,2⟩,⟨4,1⟩,⟨4,0⟩],[⟨5,1⟩,⟨5,0⟩]]
def q (d v : ℕ) : Column := #[phantom,⟨1,v,some ⟨1+d,0⟩⟩,⟨2,1,some ⟨1+d,1⟩⟩]

def post (d v : ℕ) : Column :=
  #[phantom,⟨1,v,some ⟨3+d,0⟩⟩,⟨2,2,some ⟨2+d,1⟩⟩,⟨3,1,some ⟨2+d,2⟩⟩]

section
attribute [local cbv_opaque] Nat.add Nat.mul Nat.le Nat.lt GetElem?.getElem? view fixed
attribute [local cbv_eval] fixed_read view_read lt_add
@[local cbv_opaque] private def delta (n : ℕ) := n+6
@[local cbv_eval] private theorem test_delta (a b n : ℕ) :
    test (Nat.add a (delta n)) b = (if b < a+6 then false else decide (n = b-(a+6))) := by
  unfold test delta; change decide (a+(n+6) = b) = _
  split
  · exact decide_eq_false (by omega)
  · simp only [show (a+(n+6) = b) = (n = b-(a+6)) by apply propext;omega]
@[local cbv_eval] private theorem delta_eq (a b n : ℕ) :
    (Nat.add a (delta n) = Nat.add b (delta n)) = (a = b) := by
  change (a+delta n = b+delta n) = _;simp

private theorem copy_peak (n v : ℕ) (m : Mountain) (hi : m[3]? = some (peak 0 6))
    (hj : m[2+delta n]? = some (q (delta n) (v+5))) :
    copyColumn m marks (refs (delta n)) 3 (delta n) 2 = .ok (peak (delta n) (4+(v+5))) := by
  change copyColumn (fixed (view _ _ _ _ _ hj hj) _ _ hi) _ _ _ _ _ = _
  apply col_eq
  cbv

private theorem copy_post (n v : ℕ) (m : Mountain) (hi : m[4]? = some (post 0 4))
    (hj : m[2+delta n]? = some (q (delta n) (v+5)))
    (hk : m[3+delta n]? = some (peak (delta n) (4+(v+5)))) :
    copyColumn m marks (refs (delta n)) 4 (delta n) 2 = .ok (post (delta n) (2+(v+5))) := by
  change copyColumn (fixed (view _ _ _ _ _ hj hk) _ _ hi) _ _ _ _ _ = _
  apply col_eq
  cbv

private theorem copy_q (n v : ℕ) (m : Mountain) (hi : m[5]? = some (q 3 5))
    (hj : m[2+delta n]? = some (q (delta n) (v+5)))
    (hk : m[4+delta n]? = some (post (delta n) (2+(v+5)))) :
    copyColumn m marks (refs (delta n)) 5 (delta n) 2 = .ok (q (3+delta n) (1+(2+(v+5)))) := by
  change copyColumn (fixed (view _ _ _ _ _ hj hk) _ _ hi) _ _ _ _ _ = _
  apply col_eq
  cbv
  simp only [show Nat.add 2 (Nat.add v 5) ≠ 0 from Nat.ne_of_gt (Nat.add_pos_left (by decide) _),
    ↓reduceIte]
  cbv
  rw [show Nat.add 1 (Nat.add 3 (delta n)) = Nat.add 4 (delta n) from (Nat.add_assoc 1 3 _).symm]

private theorem references (n v : ℕ) (m : Mountain)
    (hj : m[2+delta n]? = some (q (delta n) (v+5))) :
    ([3,2,1] : List Row).mapM (below m (2+delta n)) = .ok (refs (delta n)) := by
  change List.mapM (below (view _ _ _ _ _ hj hj) _) _ = _
  cbv
end

def push3 (m : Mountain) (d v : ℕ) :=
  (((m.push (peak d (4+v))).push (post d (2+v))).push (q (3+d) (1+(2+v))))

private theorem copy_three (n v : ℕ) (m : Mountain) (hm : m.size = 3+delta n)
    (ha : m[3]? = some (peak 0 6)) (hb : m[4]? = some (post 0 4)) (hf : m[5]? = some (q 3 5))
    (hc : m[2+delta n]? = some (q (delta n) (v+5)))
    (b : ℕ) (he : b*3 = delta n) : copyBlock m marks [3,2,1] 2 3 b = .ok (push3 m (delta n) (v+5)) := by
  have bound : 5 < m.size := by rw [hm];unfold delta;omega
  have f := copy_peak n v m ha hc
  have g := copy_post n v (m.push (peak (delta n) (4+(v+5))))
    (by rw [Array.getElem?_push,if_neg (by omega),hb])
    (by rw [Array.getElem?_push,if_neg (by omega),hc])
    (by rw [← hm,Array.getElem?_push_size])
  have k := copy_q n v ((m.push (peak (delta n) (4+(v+5)))).push (post (delta n) (2+(v+5))))
    (by rw [Array.getElem?_push,Array.size_push,if_neg (by omega),Array.getElem?_push,if_neg (by omega),hf])
    (by rw [Array.getElem?_push,Array.size_push,if_neg (by omega),Array.getElem?_push,if_neg (by omega),hc])
    (by rw [Array.getElem?_push,Array.size_push,if_pos (by omega)])
  unfold copyBlock
  rw [show m.size-1 = 2+delta n by omega,references n v m hc]
  simp only [show List.range 3 = [0,1,2] from rfl,List.forIn_cons,List.forIn_nil,he,
    show 2+0+1 = 3 from rfl,show 2+1+1 = 4 from rfl,show 2+2+1 = 5 from rfl,Array.size_push,hm,
    show 3+delta n+1 = 4+delta n by omega,show 4+delta n+1 = 5+delta n by omega,
    ne_eq,not_true_eq_false,↓reduceIte,f,g,k,Bind.bind,Except.bind,pure,Except.pure,push3]

private def line : Line := ⟨6,⟨2,2⟩,marks,[3,2,1],fun n => q (3+3*n) (5+3*n),fun n => 5+3*n⟩
private theorem setup : line.Setup := by unfold Line.Setup;cbv
private abbrev base := line.start
private theorem first : copyBlock base marks [3,2,1] 2 3 1 = .ok (push3 base 3 5) := by
  suffices h : (copyBlock base marks [3,2,1] 2 3 1).map fullSummary =
      .ok (fullSummary (push3 base 3 5)) by
    cases e : copyBlock base marks [3,2,1] 2 3 1 with
    | error => rw [e] at h; contradiction
    | ok => rw [e] at h;exact congrArg Except.ok (summary_injective (Except.ok.inj h))
  cbv

private noncomputable def tower : ℕ → Mountain
  | 0 => base
  | n+1 => push3 (tower n) (3+n*3) (5+n*3)

private theorem size0 : base.size = 6 := by cbv
private theorem read3 : base[3]? = some (peak 0 6) := by apply read_eq;cbv
private theorem read4 : base[4]? = some (post 0 4) := by apply read_eq;cbv
private theorem read5 : base[5]? = some (q 3 5) := by apply read_eq;cbv

private theorem shape (n : ℕ) :
    (tower n).size = 6+n*3 ∧ (tower n)[3]? = some (peak 0 6) ∧
    (tower n)[4]? = some (post 0 4) ∧ (tower n)[5]? = some (q 3 5) ∧
    (tower n)[5+n*3]? = some (q (3+n*3) (5+n*3)) := by
  induction n with
  | zero => exact ⟨size0,read3,read4,read5,read5⟩
  | succ n ih =>
    obtain ⟨w,h3,h4,h5,_⟩ := ih
    rw [tower,push3]
    simp only [Array.size_push,Array.getElem?_push,w]
    rw [if_pos (show 5+(n+1)*3 = 6+n*3+1+1 by omega),
        show 3+(n+1)*3 = 3+(3+n*3) by omega,
        show 5+(n+1)*3 = 1+(2+(5+n*3)) by omega]
    simp (disch:=omega) only [if_neg,h3,h4,h5,and_true]
    omega

private theorem run (n : ℕ) : copyBlock (tower n) marks [3,2,1] 2 3 (n+1) = .ok (tower (n+1)) := by
  cases n with
  | zero => exact first
  | succ n =>
    obtain ⟨w,h3,h4,h5,h⟩ := shape (n+1)
    have l : 3+(n+1)*3 = delta (n*3) := by unfold delta;omega
    have b : 5+(n+1)*3 = 2+delta (n*3) := by omega
    have v : 5+(n+1)*3 = (n+1)*3+5 := by omega
    rw [b,l] at h
    rw [tower.eq_2 (n+1),l,v]
    exact copy_three _ _ _ (by omega) h3 h4 h5 (by rw [← v,b];exact h) _ (by omega)

private theorem block (p : Preparation (A 4) line.t) (n : ℕ) : p.physicalBlock (by decide) n = tower n := by
  obtain ⟨b,r,h,t⟩ := line.prep p setup
  induction n with
  | zero => rw [p.physicalBlock_zero];exact b
  | succ n ih =>
    obtain ⟨_,g,_⟩ := p.physicalBlock_step_history (by decide) n
    rw [ih,h,t,r,show p.reduced.size = 6 from (congrArg Array.size b).trans size0] at g
    exact Except.ok.inj (g.symm.trans (run n))

def triples (n : ℕ) := A 4 ++ (List.range n).flatMap fun i => [5+i*3,9+i*3,7+i*3]
private theorem initial : Expansion.bottomValues base.pop = A 4 := by cbv

private theorem digits (n : ℕ) : Expansion.bottomValues (tower n).pop = triples n := by
  induction n with
  | zero => exact initial
  | succ n ih =>
    obtain ⟨w,_,_,_,h⟩ := shape n
    have f := Line.append_back (by omega) h
    rw [tower,push3,Array.pop_push,f]
    unfold Expansion.bottomValues at ih ⊢
    simp only [Array.toList_push,List.map_append,ih]
    unfold triples
    rw [List.range_succ,List.flatMap_append]
    simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,List.append_assoc]
    change _ ++ (_ ++ [5+n*3,4+(5+n*3),2+(5+n*3)]) = _
    rw [show 4+(5+n*3) = 9+n*3 by omega,show 2+(5+n*3) = 7+n*3 by omega]

theorem expand6 (n : ℕ) : expand (X 4 6) n = .ok (triples n) := by
  obtain ⟨p⟩ := preparation_total [4,2,6,4] line.t (by simp) (by decide)
  have h : expandDiagram (X 4 6) n = .ok (tower n).pop := by
    have h := p.expandDiagram_eq_spliceMountain_all (by decide) n
    change expandDiagram (X 4 6) n = .ok (p.physicalBlock (by decide) n).pop at h
    exact h.trans (congrArg (fun m : Mountain => Except.ok m.pop) (block p n))
  have g : Legal (X 4 6) := build_success_legal p.initial_build
  obtain ⟨_,hm,v⟩ := expandDiagram_total g n
  obtain rfl := Except.ok.inj (hm.symm.trans h)
  unfold expand
  rw [h]
  exact (valuesOf_eq_bottomValues v).trans (congrArg Except.ok (digits n))

end R5PointWeak.Triple
