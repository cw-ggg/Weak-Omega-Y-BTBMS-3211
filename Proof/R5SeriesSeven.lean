import R5SeriesLadder

/-! 末 7 及全体子项。每次在上一公开位后增加一个双头。 -/
set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace R5Series
open OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table
open OneY.Normalization (push)
open R5TriProbe (R node)
open OmegaY.PTO (rho child)
open R5PointAnchor (code)
open Layer
open R5Series.Ord (V Jk)
noncomputable section
variable {K n : ℕ} {g : Addr}

theorem point_start (K : ℕ) : Trace (beginAt (K+2)) (code (Jk (K+1))).columns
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
  have t := Trace.mark (begin_n m) (begin_low m) s v (show only 2 0 from ⟨rfl,rfl⟩)
  rw [show (code (node (K+1))).columns.length = 2 by rw [Ord.node_eq];rfl] at t
  exact t

theorem unit_width (A : Table) (p : A.Peak 5 g 4) (n : ℕ) : (term p n).n = 5+n := by
  rw [term_n,border];simp

theorem unit_head (A : Table) (p : A.Peak 5 g 4) (n : ℕ) : (term p (n+1)).take (5+n) = term p n := by
  rw [← show border 5 4 n = 5+n by simp [border]];exact term_head _ _

theorem seven_end (K n : ℕ) : EndPoint (term (seven_peak K) (n+1)) (5+n) (4+n) := by
  let p := seven_peak K
  let s := (tiles p (n+1)).block n (Nat.le_succ n)
  have f : p.down.Peak 5 (bare 2 0) 2 := by rw [seven_down];exact six_peak K
  have b : push 4 (n*(5-4)) 5 = 5+n := by rw [push_right (by decide)];omega
  have c : push 4 (n*(5-4)) 4 = 4+n := by rw [push_at];omega
  have w : 5+n < border 5 4 (n+1) := by unfold border;omega
  have u : (term p (n+1)).Peak (5+n) (bare 2 0) 2 := by
    have v := s.peak (Single.push (by decide) _) f
    rw [map_left (valid f.bit) (by change 3 ≤ 4;decide),push_left (by decide : 2 < 4),b] at v
    exact v.transport ((take_same _ _).symm w)
  have t : p.down G 4 5 := (seven_seam K le_rfl).mpr ⟨rfl,rfl⟩
  refine ⟨u,by omega,(u.right_iff (by omega)).mpr ⟨?_,Addr.tip_left _ (by decide : 0 < 2) _ _⟩,?_⟩
  · have a := s.carry (Nat.lt_succ_self _) t
    rw [map_left (valid t) (by change 1 ≤ 4;decide),b,c] at a
    exact take_bit.mpr ⟨w,a⟩
  intro g i l a
  obtain ⟨k,h⟩ := (u.right_iff l).mp a
  refine ⟨?_,by have := lt k;omega⟩
  have t' := (take_bit.mp k).2
  rw [← b] at t'
  rcases lt_or_ge i 4 with y|y
  · have t'' := (s.early (Nat.lt_succ_self _) y).mp t'
    rw [seven_down] at t''
    exact ((six_edges K l).mp t'').elim And.left (fun r => (h.ne r.1).elim)
  have o : Group (push 4 (n*(5-4))) 4 i := by
    refine ⟨by rw [c];have := lt k;omega,?_⟩
    intro j l;rw [push_left l];omega
  obtain ⟨_,h,e,z⟩ := s.back (Nat.lt_succ_self _) (by decide) o t'
  obtain ⟨rfl,_⟩ := (seven_seam K le_rfl).mp e
  rw [map_left (valid e) (by change 1 ≤ 4;decide)] at z
  exact z.antisymm (minG k)

theorem seven_trace (K n : ℕ) : ∃ P, Trace (term (seven_peak (K+1)) n)
    (code (R5PointAnchor.child (V (K+1) 1) n)).columns P ∧ P (4+n) (2+n) := by
  induction n with
  | zero =>
    rw [term_zero,Ord.Vstart]
    have h : (board (seven (K+1))).take 5 = beginAt (K+2) := high_head _
    rw [h];exact ⟨_,point_start K,.inr ⟨rfl,rfl⟩⟩
  | succ n ih =>
    obtain ⟨P,t,r⟩ := ih
    rw [Ord.Vstep]
    have c : Cross (board (seven (K+1))) 2 1 := high_cross _
    have e : R5PointAnchor.seam 1 n = paircol (2+n) := by
      unfold paircol;rw [show 2+n+1 = 3+n by omega];rfl
    rw [e]
    have w := unit_width _ (seven_peak (K+1)) (n+1)
    rw [← Nat.add_assoc] at w
    have m := Trace.mark w (c.next _ (by decide) _) (by rw [unit_head];exact t)
      (seven_end (K+1) n) r
    refine ⟨_,m,.inr ⟨by omega,?_⟩⟩
    rw [Ord.Vcols,Ord.Jcols,List.length_append,List.length_map,List.length_range]
    change _ = 3+n;omega

theorem sevenSub (K n : ℕ) : EqualFixed (term (seven_peak (K+1)) n)
    (R5PointAnchor.child (V (K+1) 1) n) := by
  obtain ⟨_,q,_⟩ := seven_trace K n
  exact Layer.solve _ q rfl

theorem seven_children (K n : ℕ) : rho (child (seven (K+1)) n) =
    R (R5PointAnchor.child (V (K+1) 1) n) :=
  restore_child (seven_peak (K+1)) (seven_attach _) (sevenSub K n)

theorem seven_eq (K : ℕ) : rho (seven (K+1)) = R (V (K+1) 1) :=
  restore_top (by decide : 1 < 7) (Ord.Vlive _ _) (seven_children K)

end
end R5Series
