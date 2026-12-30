import R5ExpTwins

/-! 在高一层种子下构造与较低层 J 具有相同内部地址的真实五列入口。 -/
set_option autoImplicit false
set_option maxHeartbeats 1350000
namespace R5Global.Exponents.Twins
open R5Series OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table
open R5Series.Figure.Affine (num num_take)
open R5Global.Level (Slice)
open OmegaY.Expansion.Dynamics (GeneratedExpr)
noncomputable section
variable {A B : Table} {K x i a : ℕ} {s t : GeneratedExpr} {h : Addr}

theorem gt_parent (w : (board s).n = x+1) (l : 0 < i) (m : i+1 = x)
    (v : board s G i x) : num s.val.val i < num s.val.val x := by
  induction s using (InvImage.wf board Table.wellFounded.transGen).induction with
  | h s ih =>
    obtain ⟨g,a,p⟩ := (split_last (board s) x).resolve_left (fun r => r v)
    have k := p.left
    have d : len s.val = x+1 := (code_n _).symm.trans w
    rcases (minG p.bit).eq_or_lt with e|e
    · subst g
      have j : i ≤ a := (p.high v).2 rfl
      obtain rfl : a = i := by omega
      rw [Figure.Affine.base d l p];omega
    obtain ⟨y,_,u,o,f⟩ := Figure.Affine.reduce d p
    obtain ⟨z,b⟩ := Power.real_down (A:=board s) ⟨s,rfl⟩ w p
    obtain rfl : y = z.val := code_injective (u.trans b.symm)
    have m0 := p.desc w
    have a0 := p.down_n
    have g0 := (p.lower_iff e).mpr v
    rw [← b] at m0 a0 g0
    have j := ih z m0 a0 g0
    rw [o _ (by omega)] at j;omega

theorem from2 (v : Slice K (board s)) (w : (board s).n = 5) (n : num s.val.val 4 ≠ 2) :
    ∃ g a, (board s).Peak 4 g a ∧ 2 ≤ a := by
  rcases active_or (board s) 2 4 with b|⟨g,i,l,r⟩
  · have z := Shift.raw_two w (peak0 v w (by decide) b)
    have m : (s.val.val.take 4).length = 4 := by rw [List.length_take];rw [board,code_n,len] at w;omega
    apply False.elim;apply n
    rw [num,z,List.getElem?_append_right m.le,m];rfl
  obtain ⟨g,a,p⟩ := (split_last (board s) 4).resolve_left (fun b => b r)
  exact ⟨_,_,p,(v.cross (by decide : 0 < 1)).active p l r⟩

theorem lower_four (v : Slice K (board s)) (w : (board s).n = 5) (l : 4 ≤ num s.val.val 4) :
    ∃ t : GeneratedExpr, Slice K (board t) ∧ (board t).n = 5 ∧ num t.val.val 4 = 4 ∧
      (board t).take 4 = (board s).take 4 := by
  induction s using (InvImage.wf board Table.wellFounded.transGen).induction with
  | h s ih =>
    rcases l.eq_or_lt with q|q
    · exact ⟨s,v,w,q.symm,rfl⟩
    obtain ⟨g,a,p,b⟩ := from2 v w (by omega)
    have d := reduce v w p b
    obtain ⟨t,r⟩ := d.real
    obtain ⟨y,_,u,_,f⟩ := Figure.Affine.reduce ((code_n s.val).symm.trans w) p
    obtain rfl : y = t.val := code_injective (u.trans r.symm)
    have x := p.desc w
    have y := p.down_n
    have z := Power.pre p (le_refl _)
    rw [← r] at d x y z
    obtain ⟨a,b,c,e,h⟩ := ih t x d y (by omega)
    exact ⟨a,b,c,e,h.trans z⟩

theorem smaller_digit (w : (board s).n = x+1) (l : 0 < i) (v : board s G i x) :
    ∃ j, i ≤ j ∧ j < x ∧ num s.val.val j < num s.val.val x := by
  induction s using (InvImage.wf board Table.wellFounded.transGen).induction with
  | h s ih =>
    obtain ⟨g,a,p⟩ := (split_last (board s) x).resolve_left (fun r => r v)
    have k := p.left
    have d : len s.val = x+1 := (code_n _).symm.trans w
    rcases (minG p.bit).eq_or_lt with e|e
    · subst g
      have j : i ≤ a := (p.high v).2 rfl
      exact ⟨a,j,k,by rw [Figure.Affine.base d (l.trans_le j) p];omega⟩
    obtain ⟨y,_,u,o,f⟩ := Figure.Affine.reduce d p
    obtain ⟨z,b⟩ := Power.real_down (A:=board s) ⟨s,rfl⟩ w p
    obtain rfl : y = z.val := code_injective (u.trans b.symm)
    have m0 := p.desc w
    have a0 := p.down_n
    have g0 := (p.lower_iff e).mpr v
    rw [← b] at m0 a0 g0
    obtain ⟨j,q,a,r⟩ := ih z m0 a0 g0
    rw [o _ a] at r;exact ⟨j,q,a,by omega⟩

theorem min_value (v : Slice K (board s)) (w : (board s).n = 5) (a : num s.val.val 2 = 2)
    (c : 4 ≤ num s.val.val 3) (b : board s (bare 2 0) 2 4) : 4 ≤ num s.val.val 4 := by
  obtain ⟨g,i,p⟩ := (split_last (board s) 4).resolve_left (fun r => r b)
  have k := (p.high b).1
  have e : G < g := lt_of_lt_of_le (Addr.tip_left _ (by decide : 0 < 2) 0 0) k
  have y := (p.lower_iff e).mpr (lower b (Loc.of_bit
    ((v.attached le_rfl (by decide) le_rfl (by omega)).mpr ⟨rfl,rfl⟩)) (minG b))
  obtain ⟨t,d,u,o,f⟩ := Figure.Affine.reduce ((code_n s.val).symm.trans w) p
  obtain ⟨z,r⟩ := Power.real_down (A:=board s) ⟨s,rfl⟩ w p
  obtain rfl : t = z.val := code_injective (u.trans r.symm)
  rw [← r] at y
  obtain ⟨j,l,b,t⟩ := smaller_digit ((code_n z.val).trans d) (by decide : 0 < 2) y
  rw [o _ b] at t
  rcases (show j = 2 ∨ j = 3 by omega) with rfl|rfl <;> omega

theorem shape (v : Slice K (board s)) (w : (board s).n = 5) (a : num s.val.val 2 = 2)
    (c : 4 ≤ num s.val.val 3) (r : num s.val.val 4 = 4) {g i} (l : 2 ≤ i) :
    board s g i 4 ↔ i = 2 ∧ (g = G ∨ g = bare 2 0) := by
  have single {j u} (m : 2 ≤ j) (b : board s u j 4) : j = 2 := by
    have e := lt b
    rcases (show j = 2 ∨ j = 3 by omega) with t|t
    · exact t
    subst j
    have k : board s G 3 4 := lower b (Loc.of_bit
      ((v.attached le_rfl (by decide) (by decide : 2 ≤ 3) (by omega)).mpr ⟨rfl,rfl⟩)) (minG b)
    have z := gt_parent w (by decide) rfl k;omega
  obtain ⟨h,j,p,b⟩ := from2 v w (by omega)
  obtain rfl : j = 2 := single b p.bit
  have e : h = bare 2 0 := by
    rcases low_or_own (v.cross (by decide)) p.bit with ⟨k,rfl⟩|e
    · cases k with
      | zero => rfl
      | succ k =>
        have m := p.edge_iff.mpr ⟨Loc.head 2 0 _,bare_mono _ (Nat.succ_pos k)⟩
        have f := reduce v w p le_rfl
        obtain ⟨y,t⟩ := f.real
        obtain ⟨z,d,u,o,h⟩ := Figure.Affine.reduce ((code_n s.val).symm.trans w) p
        obtain rfl : z = y.val := code_injective (u.trans t.symm)
        rw [← t] at f m
        have q := min_value f ((code_n _).trans d) (by rw [o _ (by decide),a]) (by rw [o _ (by decide)];exact c) m
        omega
    subst h
    have m := Figure.Affine.base ((code_n s.val).symm.trans w) (by decide : 0 < 2) p
    omega
  subst h
  constructor
  · intro t
    obtain rfl : i = 2 := single l t
    refine ⟨rfl,?_⟩
    rcases low_or_own (v.cross (by decide)) t with ⟨k,rfl⟩|e
    · have m := (bare_mono 2).le_iff_le.mp (p.high t).1
      exact .inr (by rw [Nat.eq_zero_of_le_zero m])
    exact .inl e
  rintro ⟨rfl,rfl|rfl⟩
  · exact lower p.bit (Loc.of_bit
      ((v.attached le_rfl (by decide) le_rfl (by omega)).mpr ⟨rfl,rfl⟩)) (minG p.bit)
  exact p.bit

end
end R5Global.Exponents.Twins
