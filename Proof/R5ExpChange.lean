import R5ExpGate

/-! 整个低层 J 以下的任意局部指数均能搬至相邻高层。 -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace R5Global.Exponents.Twins
open R5Series OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table
open R5Series.Figure.Affine (num num_take)
open R5Global.Level (Slice J)
open OmegaY.Expansion.Dynamics (GeneratedExpr)
open R5PointWeak.Seam (entry)
open Ordinal
open scoped Ordinal
noncomputable section
variable {A B : Table} {K x i a : ℕ} {s t : GeneratedExpr} {h : Addr}

def ground (K : ℕ) := OmegaY.PTO.child (R5PointWeak.y (K+2)) 1

theorem ground_size (K : ℕ) : (board (ground K)).n = 4 := by
  rw [board,code_n,len,ground,R5PointWeak.Seam.first (by omega : 1 ≤ K+2)];rfl

theorem ground_peak (K : ℕ) : (board (ground K)).Peak 3 (bare 2 (K+2)) 2 := by
  rw [ground,native _ (y_size _) (py _ (by omega))]
  exact y_high (by omega : 1 ≤ K+2)

theorem base4 (K : ℕ) : Slice K (board (ground K)) := by
  have e : board (ground K) = term (py (K+2) (by omega)) 1 := by
    rw [ground,native _ (y_size _) (py _ (by omega))]
  exact ⟨⟨_,rfl⟩,by rw [e,y_head (by omega : 1 ≤ K+2)],by rw [e];exact y_attached (by omega) _⟩

theorem entry5 (K : ℕ) : Slice K (beginAt (K+2)) := by
  have l : 1 ≤ K+2 := by omega
  exact ⟨⟨_,rfl⟩,begin2 l,by rw [begin_eq l];exact (y_attached l _).take _⟩

theorem three (v : Slice K A) (p : A.Peak 3 (bare 2 x) 2) {g i} (l : 2 ≤ i) :
    A g i 3 ↔ i = 2 ∧ (g = G ∨ ∃ k, k ≤ x ∧ g = bare 2 k) := by
  constructor
  · intro b
    obtain rfl : i = 2 := by have := lt b;omega
    rcases low_or_own (v.cross (by decide)) b with ⟨k,rfl⟩|e
    · exact ⟨rfl,.inr ⟨k,(bare_mono 2).le_iff_le.mp (p.high b).1,rfl⟩⟩
    exact ⟨rfl,.inl e⟩
  rintro ⟨rfl,rfl|⟨k,m,rfl⟩⟩
  · exact lower p.bit (Loc.of_bit
      ((v.attached le_rfl (by decide) le_rfl (by have := p.bound;omega)).mpr ⟨rfl,rfl⟩)) (minG p.bit)
  exact lower p.bit (Loc.head _ _ _) ((bare_mono _).monotone m)

theorem next_peak (p : A.Peak 3 (bare 2 (x+1)) 2) : p.down.Peak 3 (bare 2 x) 2 := by
  refine ⟨down_bare p,?_⟩
  intro g i b
  have l := lt b
  rcases lt_or_ge i 2 with m|m
  · have v := (p.left_iff m).mp b
    rcases own_or_lt (k:=0) v with ⟨t,rfl⟩|t
    · exact ⟨(Addr.tip_left _ m _ _).le,fun _ => m.le⟩
    exact ⟨(t.trans (Addr.tip_left _ m _ _)).le,fun _ => m.le⟩
  obtain rfl : i = 2 := by omega
  obtain ⟨u,r⟩ := (p.right_iff m).mp b
  exact ⟨less_bare u r,fun _ => le_rfl⟩

theorem pulse (p : A.Peak 3 (bare 2 (x+1)) 2) (v : Slice K (term p 2)) : term p 2 G 3 4 := by
  have y : term p 2 (bare 3 x) 3 4 := by
    exact take_bit.mpr ⟨by decide,((tiles p 2).block 1 (by decide)).carry (Nat.lt_succ_self _) (down_bare p)⟩
  exact lower y (Loc.of_bit
      ((v.attached le_rfl (by decide) (by decide : 2 ≤ 3) (by rw [term_n];decide)).mpr ⟨rfl,rfl⟩)) (minG y)

theorem digits (p : (board (ground (K+1))).Peak 3 (bare 2 (K+2+1)) 2)
    (f : (board s).take 4 = p.down) : num s.val.val 2 = 2 ∧ num s.val.val 3 = K+6 := by
  have z := ground_size (K+1)
  obtain ⟨t,_,u,o,h⟩ := Figure.Affine.reduce ((code_n _).symm.trans z) p
  have v : OmegaY.Expansion.Dynamics.take s.val 4 = t := by
    apply code_injective;rw [code_take,u];exact f
  have e : s.val.val.take 4 = t.val := congrArg Subtype.val v
  rw [← num_take _ (by decide : 2<4),← num_take s.val.val (by decide : 3<4),e,o _ (by decide)]
  rw [ground,R5PointWeak.Seam.first (by omega : 1 ≤ K+1+2)] at h ⊢
  have q : K+7 = num t.val 3+1 := h
  exact ⟨rfl,by omega⟩

theorem endpoint (K : ℕ) : ∃ B, Twins K (beginAt (K+2)) B := by
  let p := ground_peak (K+1)
  have w := ground_size (K+1)
  have v := Shift.term_slice (base4 (K+1)) w p le_rfl 2
  have c : (term p 2).n = 5 := by rw [term_n]
  have u : (term p 2).take 4 = p.down := by
    have h : (term p 2).take 4 = term p 1 := term_head p 1
    rw [h,← Power.lower p,take_long (by rw [term_n])]
  have b := pulse p v
  obtain ⟨s,z⟩ := v.real
  rw [← z] at v c u b
  have j := gt_parent c (by decide : 0 < 3) rfl b
  have k := (digits p u).2
  obtain ⟨t,q,d,y,r⟩ := lower_four v c (by omega)
  have a := r.trans u
  obtain ⟨i,o⟩ := digits p a
  have l : 1 ≤ K+2 := by omega
  have m := begin_n l
  have f := entry5 K
  have e := R5PointWeak.Seam.entry_values l
  have f1 : num (entry (K+2)).val.val 2 = 2 := by rw [e];rfl
  have f2 : num (entry (K+2)).val.val 3 = K+6 := by rw [e];rfl
  have f3 : num (entry (K+2)).val.val 4 = 4 := by rw [e];rfl
  refine ⟨_,f,q,m.trans d.symm,?_⟩
  intro g n j h
  by_cases eq : j = 4
  · subst j
    rw [shape f m f1 (by omega) f3 h,shape q d i (by omega) y h]
  by_cases e0 : j = 3
  · subst j
    have e1 : (beginAt (K+2)).Peak 3 (bare 2 (K+2)) 2 := by
      have y0 := y_high l
      rw [← begin4 l] at y0
      exact y0.transport (fun {_ _} => take_same _ _ (by decide : 3 < 4))
    have e2 : (board t).Peak 3 (bare 2 (K+2)) 2 := by
      have y0 := next_peak p
      rw [← a] at y0
      exact y0.transport (fun {_ _} => take_same _ _ (by decide : 3 < 4))
    rw [three f e1 h,three q e2 h]
  exact iff_of_false (fun b => by have := lt b;have := bound b;omega)
    (fun b => by have := lt b;have := bound b;omega)

theorem jump (K : ℕ) : wt 2 (beginAt (K+2)) = J K := by
  have l : 1 ≤ K+2 := by omega
  rw [wt_limit (begin_peak l) (begin_n l) le_rfl]
  simp_rw [local_value l]
  rw [R5TriAnchor.jump_limit (fixed l) _ (z0 (K+2)) (z_next (K+2)),← entry_rank l]

theorem lt_base (K : ℕ) : J K < Level.root (K+1) := by
  change OmegaY.PTO.rho (entry (K+2)) < OmegaY.PTO.rho (OmegaY.PTO.root (K+1+2))
  rw [R5Global.less,R5PointWeak.Seam.entry_values (by omega : 1 ≤ K+2)]
  exact .cons (.rel (show K+4 < K+5 by omega))

theorem lt_jump (K : ℕ) : J K < J (K+1) := by
  have h : Level.root (K+1) < J (K+1) := by
    change OmegaY.PTO.rho (OmegaY.PTO.root (K+1+2)) < _
    rw [J,R5Global.less,R5PointWeak.Seam.entry_values (by omega : 1 ≤ K+1+2)]
    exact .cons (.cons .nil)
  exact (lt_base K).trans h

theorem attach (h : Power.Window K s.val.val) : ∃ t : GeneratedExpr,
    Power.Window (K+1) t.val.val ∧ index t = index s ∧ t.val.val.drop 2 = s.val.val.drop 2 := by
  obtain ⟨B,b⟩ := endpoint K
  obtain ⟨C,D,v,e⟩ := b.descend ((Level.bounded h).le.trans_eq (jump K).symm)
  obtain ⟨u,rfl⟩ := v.one.real
  obtain ⟨t,rfl⟩ := v.two.real
  obtain rfl := Level.unique (win v.one (e.trans_lt (Level.bounded h))) h e
  exact ⟨t,win v.two (v.rank.symm.trans_lt ((Level.bounded h).trans (lt_jump K))),v.rank.symm,v.words⟩

end
end R5Global.Exponents.Twins
