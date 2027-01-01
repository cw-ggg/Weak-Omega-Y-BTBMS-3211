import R5ZFeeBoundarySharp
import R5ZFeeTreeSquare
set_option autoImplicit false
set_option maxHeartbeats 3500000
namespace R5Z.Fee.Pieces.Forest.Relative.Boundary.Tree.Example
open OY OmegaY.Normalization.Scale Table Failure Failure.FeeStar Outer Cert
open OmegaY.Expansion.Dynamics (Expr)
noncomputable section

def grid : Grid := fun j =>
  let a := Tie.grid 3
  let b := [(publicRow,5)] ++ Cert.low 5 ++ a
  let c := [(Cert.single 6 0,6),(publicRow,6)] ++ Cert.low 6 ++ b
  [[],[(ground,0)],base,a,Tie.grid 4,a,b,c,c][j]?.getD []

def weight (z : Cert.Cell) : ℕ :=
  if z.1 = ground then [1,1,2,4,1,4,7][z.2]?.getD 1
  else if z.1 = secondRow then [1,1,1,2,1,2,3][z.2]?.getD 1
  else 1

def word := [1,2,4,8,16,8,15,27,27]

theorem real : ∃ s : Expr, s.val = word ∧ (code s).bit = Cert.bit grid ∧
    ∀ j < 9, records (code s) j = symbol grid j := by
  have v : ∀ j, Cert.test grid 9 j := by
    intro j
    by_cases h : j < 9
    · have a : (List.range 9).all (Cert.test grid 9) := by decide +kernel
      exact List.all_eq_true.mp a _ (List.mem_range.mpr h)
    have r : grid j = [] := by rw [grid,List.getElem?_eq_none (by change 9 ≤ j;omega)];rfl
    simp [Cert.test,domTest,r]
  have a : ∀ j ∈ List.range 9, weightCheck grid weight j = true ∧ (grid j).Nodup := by decide +kernel
  have k : ∀ j ∈ List.range 9, (symbol grid j).Pairwise (· > ·) := by decide +kernel
  obtain ⟨A,b,l,o⟩ := verified v
  obtain ⟨s,rfl⟩ := o.represent
  refine ⟨s,?_,b,fun j t => record b j (k _ (List.mem_range.mpr t))⟩
  rw [Cert.digits b ((code_n _).symm.trans l) (W:=weight) (by simpa using a) rfl]
  decide +kernel

variable {A : Table}

def prefixGrid : Grid := fun j => if j < 7 then grid j else []

theorem valid (b : A.bit = Cert.bit grid) (o : A.Ordered) (l : A.n = 9) : Local (A.take 7) 2 := by
  have h : (A.take 7).bit = Cert.bit prefixGrid := by
    funext g i j
    by_cases t : j < 7
    · exact propext (by rw [take_same A 7 t,b];unfold Cert.bit prefixGrid;rw [if_pos t])
    apply propext
    refine iff_of_false (fun e => t ?_) (by simp [Cert.bit,prefixGrid,t])
    have m := Table.bound e
    rw [take_n] at m;omega
  have a : ∀ j ∈ List.range 7, (symbol prefixGrid j).Pairwise (· > ·) := by decide +kernel
  exact Cert.inside (n:=7) h (by rw [take_n,l];rfl) (o.take 7) (by simpa using a) (by decide +kernel)

local instance : DecidableEq Addr := fun a b => LinearOrder.toDecidableEq a b

theorem fail (b : A.bit = Cert.bit grid) (o : A.Ordered) (l : A.n = 9)
    (r : ∀ j < 9, records A j = symbol grid j) : FirstFrom A 2 5 1 6 := by
  have link : A.Return 5 (5+1) := by
    intro g x t
    rw [b];unfold Cert.bit
    have u : ret grid 5 6 := by decide +kernel
    rw [ret,List.all_eq_true] at u
    exact ⟨fun a => (of_decide_eq_true (u (g,x) (List.mem_append.mpr (.inl a))) t).mp a,
      fun a => (of_decide_eq_true (u (g,x) (List.mem_append.mpr (.inr a))) t).mpr a⟩
  refine ⟨by decide,?_,?_,fun ⦃_ _ _⦄ _ v _ => v.width,?_⟩
  · refine (over_iff o link (by decide)).mpr ⟨by decide,by omega,by intros;omega,?_⟩
    rw [r _ (by decide),r _ (by decide)];decide +kernel
  · intro x d k a t
    by_contra! e
    exact valid b o l a (t.change ((take_same _ _).restrict e))
  intro x t;have := t.start;omega

theorem positive : ∃ s : Expr, s.val = word ∧ FirstFrom (code s) 2 5 1 6 ∧
    SlotMax (code s) (5+1) 5 publicRow ∧ publicAt (code s) 5 ∧ Review s 5 1 6 publicRow ∧
    tree s 3 = [8,16] ∧ tree s 5 = [8,15,27,27] ∧ tree s 7 = tree s 8 := by
  obtain ⟨s,e,b,r⟩ := real
  have l : (code s).n = 9 := by rw [code_n,len,e];rfl
  have f := fail b (code_order _) l r
  have z := (has (entry 5 publicRow)).mp (show entry 5 publicRow ∈ records (code s) (5+1)
      by rw [r _ (by decide)];decide +kernel)
  have top : SlotMax (code s) (5+1) 5 publicRow := ⟨z.bit,fun ⦃_⦄ h => z.top h⟩
  have p : publicAt (code s) 5 := .inr (by rw [b,Cert.bit];decide +kernel)
  have c := review (by rw [e];rfl) f top public_lt p (by rw [e];decide +kernel)
  have k : len s = 9 := by rw [len,e];rfl
  refine ⟨s,e,f,top,p,c,?_⟩
  rw [←readTree_eq (by omega : 3 < len s),←readTree_eq (by omega : 5 < len s),
    ←readTree_eq (by omega : 7 < len s),←readTree_eq (by omega : 8 < len s),e]
  decide +kernel

theorem negative_suffix : ∃ s : Expr, s.val = word ++ [28] ∧ FirstFrom (code s) 2 5 1 6 ∧
    SlotMax (code s) (5+1) 5 publicRow ∧ publicAt (code s) 5 ∧ Edge (code s) 5 1 7 ∧
    Trials s 5 1 6 publicRow ∧ ¬ Suffix (code s) 7 ∧ ¬ TreeOrder (code s) ∧
    tree s 7 = [27] ∧ tree s 8 = [27,28] := by
  obtain ⟨s,e,f,t,p,_⟩ := positive
  have k : len s = 9 := by rw [len,e];rfl
  let a := snoc s (by omega) 27
  have v : a.val = word ++ [28] := by rw [←e];rfl
  have u : (code s).Same (code a) 9 := by
    apply Outer.same
    rw [e,v];rfl
  have w : FirstFrom (code a) 2 5 1 6 := by
    refine ⟨by decide,f.over.change (u.symm.restrict (by decide)),?_,fun ⦃_ _ _⦄ _ x _ => x.width,?_⟩
    · intro x d j h b
      by_contra! y
      exact y.not_ge (f.time h (b.change (u.restrict (by omega))))
    intro x h;have := h.start;omega
  have t' := (slot_before u (by decide : 5+1 < 9) _ _).mp t
  have p' : publicAt (code a) 5 := p.imp_right ((u (by decide : 5 < 9)).mp)
  have r := (edge_scan w t'.bit p').mpr (by rw [v];decide +kernel)
  have n : ¬ TreeOrder (code a) := by rw [← scan_iff,v];decide +kernel
  have b := (Boundary.boundary (by rw [v];rfl) w t' public_lt p' r).1
  refine ⟨a,v,w,t',p',r,b,fun h => n ((Boundary.split (code_order _) w t'.bit p').mpr ⟨r,h⟩),n,?_⟩
  have length : len a = 10 := by rw [len,v];rfl
  rw [←readTree_eq (by omega : 7 < len a),←readTree_eq (by omega : 8 < len a),v]
  decide +kernel

theorem repeated : ∃ s : Expr, s.val = [1,2,4,8,16,8,16,33] ∧ Square s 5 ∧
    tree s 3 = [8,16] ∧ tree s 5 = [8,16,33] ∧ ¬ Edge (code s) 5 1 7 ∧
    (∃ a b n, ActualTrial s a b 5 1 6 (Cert.single 5 0) n) ∧
    ∀ a b n, ActualTrial s a b 5 1 6 (Cert.single 5 0) n →
      ¬ TreeOrder (code a) ∧ Transfer (code s) (code a) (code b) 5 1 6 := by
  obtain ⟨s,e,h,f,t,r,p,_,n,_,z,g⟩ := Tie.sharp
  have y := of_not_not (mt (square f t.bit p (by decide)).mpr n)
  have k : len s = 8 := by rw [len,e];rfl
  refine ⟨s,e,y,?_,?_,n,z,fun a b m x => ⟨g a b m x,transfer h f t r x⟩⟩
  · rw [←readTree_eq (by omega : 3 < len s),e];decide +kernel
  rw [←readTree_eq (by omega : 5 < len s),e];decide +kernel
end
end R5Z.Fee.Pieces.Forest.Relative.Boundary.Tree.Example
