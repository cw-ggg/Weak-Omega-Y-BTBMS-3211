import R5SeriesGridSolve

/-! 末 8 与任意下标的子项精确保秩。 -/
set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace R5Series
open OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table
open OneY.Normalization (push)
open R5TriProbe (R node)
open OmegaY.PTO (rho child)
open R5PointAnchor (code)
open Layer (only more EndPoint)
open Grid
open R5Series.Ord (V Jk)
noncomputable section
variable {K n : ℕ} {g : Addr}

theorem grid_start (K : ℕ) : Trace (beginAt (K+2)) (code (Jk (K+1))).columns
    (more only 4 2) := by
  have m : 1 ≤ K+2 := by omega
  have s : Trace ((beginAt (K+2)).take 4) (code (node (K+1))).columns only := by
    refine .base (by rw [take_n,begin_n m];decide) ((begin_low m).take _) ?_ ⟨?_,base_fix _,Ord.node_ready _⟩
    · intro i l h;exact take_bit.mpr ⟨(lt_min_iff.mp h).1,begin_chain m l (lt_min_iff.mp h).1⟩
    rw [begin4 m,lifted m,base_eq]
  have v : EndPoint (beginAt (K+2)) 4 2 := by
    refine ⟨begin_peak m,le_rfl,(begin_seam m le_rfl).mpr ⟨rfl,rfl⟩,?_⟩
    intro h i l b
    exact ⟨((begin_seam m l).mp b).1,((begin_seam m l).mp b).2.le⟩
  rw [Ord.codeJ,TBMS.Native.Expr.columns]
  have y : only 2 0 := ⟨rfl,rfl⟩
  have t := Trace.mark (begin_n m) (begin_low m) s (.of_basic v (begin_low m)) y y
  rw [show (code (node (K+1))).columns.length = 2 by rw [Ord.node_eq];rfl] at t
  exact t

theorem eight_end (K n : ℕ) : Stamp (term (eight_peak K) (n+1)) (5+n) (4+n) (4+n) := by
  let p := eight_peak K
  let s := (tiles p (n+1)).block n (Nat.le_succ n)
  have f : p.down.Peak 5 H 4 := by rw [eight_down];exact seven_peak K
  have b : push 4 (n*(5-4)) 5 = 5+n := by rw [push_right (by decide)];omega
  have c : push 4 (n*(5-4)) 4 = 4+n := by rw [push_at];omega
  have w : 5+n < border 5 4 (n+1) := by unfold border;omega
  have u : (term p (n+1)).Peak (5+n) H (4+n) := by
    have v := s.peak (Single.push (by decide) _) f
    rw [map_left (valid f.bit) (by change 3 ≤ 4;decide),c,b] at v
    exact v.transport ((take_same _ _).symm w)
  have t : p.down G 4 5 := (eight_seam K le_rfl).mpr ⟨.inl rfl,rfl⟩
  refine ⟨by omega,le_rfl,?_,u.bit,?_⟩
  · have a := s.carry (Nat.lt_succ_self _) t
    rw [map_left (valid t) (by change 1 ≤ 4;decide),b,c] at a
    exact take_bit.mpr ⟨w,a⟩
  intro g i h
  have y := lt h
  have g0 : Cross (board (eight K)) 2 1 := high_cross _
  rcases dichotomy (g0.next p (by decide) _) (by omega) h (u.high h).1 with rfl|rfl
  · exact .inl ⟨rfl,by omega⟩
  exact .inr ⟨rfl,by omega⟩

theorem eight_trace (K n : ℕ) : ∃ P, Trace (term (eight_peak (K+1)) n)
    (code (R5PointAnchor.child (V (K+1) 2) n)).columns P ∧ P (4+n) (2+n) := by
  induction n with
  | zero =>
    rw [term_zero,Ord.Vstart]
    have h : (board (eight (K+1))).take 5 = beginAt (K+2) := high_head _
    rw [h];exact ⟨_,grid_start K,.inr ⟨rfl,rfl⟩⟩
  | succ n ih =>
    obtain ⟨P,t,r⟩ := ih
    rw [Ord.Vstep]
    have c : Cross (board (eight (K+1))) 2 1 := high_cross _
    have e : R5PointAnchor.seam 2 n = dbl (2+n) (2+n) := by
      unfold dbl;rw [show 2+n+1 = 3+n by omega];rfl
    rw [e]
    have w := unit_width _ (eight_peak (K+1)) (n+1)
    rw [← Nat.add_assoc] at w
    have m := Trace.mark w (c.next _ (by decide) _) (by rw [unit_head];exact t)
      (eight_end (K+1) n) r r
    refine ⟨_,m,.inr ⟨by omega,?_⟩⟩
    rw [Ord.Vcols,Ord.Jcols,List.length_append,List.length_map,List.length_range]
    change _ = 3+n;omega

theorem eightSub (K n : ℕ) : EqualFixed (term (eight_peak (K+1)) n)
    (R5PointAnchor.child (V (K+1) 2) n) := by
  obtain ⟨_,q,_⟩ := eight_trace K n
  exact Grid.solve _ q rfl

theorem eight_children (K n : ℕ) : rho (child (eight (K+1)) n) =
    R (R5PointAnchor.child (V (K+1) 2) n) :=
  restore_child (eight_peak (K+1)) (eight_attach _) (eightSub K n)

theorem eight_eq (K : ℕ) : rho (eight (K+1)) = R (V (K+1) 2) :=
  restore_top (by decide : 1 < 8) (Ord.Vlive _ _) (eight_children K)

end
end R5Series
