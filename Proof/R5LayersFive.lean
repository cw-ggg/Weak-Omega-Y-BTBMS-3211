import R5ExpTierFamily

/-! 高一层的五列入口。下降到第五位为 5 时，控制峰是第 2 列的第二个裸地址。 -/
set_option autoImplicit false
set_option maxHeartbeats 1350000
namespace R5Global.Layers
open R5Series OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table
open R5Series.Figure.Affine (num num_take)
open R5Global.Level (Slice)
open R5Global.Exponents (Shift Twins)
open OmegaY.Expansion.Dynamics (GeneratedExpr)
noncomputable section
variable {A B : Table} {K x i a : ℕ} {s t : GeneratedExpr} {h : Addr}

theorem lower_five (v : Slice K (board s)) (w : (board s).n = 5) (l : 5 ≤ num s.val.val 4) :
    ∃ t : GeneratedExpr, Slice K (board t) ∧ (board t).n = 5 ∧ num t.val.val 4 = 5 ∧
      (board t).take 4 = (board s).take 4 := by
  induction s using (InvImage.wf board Table.wellFounded.transGen).induction with
  | h s ih =>
    rcases l.eq_or_lt with q|q
    · exact ⟨s,v,w,q.symm,rfl⟩
    obtain ⟨g,a,p,b⟩ := Twins.from2 v w (by omega)
    have d := Twins.reduce v w p b
    obtain ⟨t,r⟩ := d.real
    obtain ⟨y,_,u,_,f⟩ := Figure.Affine.reduce ((code_n s.val).symm.trans w) p
    obtain rfl : y = t.val := code_injective (u.trans r.symm)
    have x := p.desc w
    have y := p.down_n
    have z := Power.pre p (le_refl _)
    rw [← r] at d x y z
    obtain ⟨a,b,c,e,h⟩ := ih t x d y (by omega)
    exact ⟨a,b,c,e,h.trans z⟩

structure Gate (K : ℕ) (A : Table) : Prop where
  slice : Slice (K+1) A
  size : A.n = 5
  first : A.Peak 3 (bare 2 (K+2)) 2
  peak : A.Peak 4 (bare 2 1) 2
  down : ∀ {g i}, 2 ≤ i → (peak.down g i 4 ↔ i = 2 ∧ (g = G ∨ g = bare 2 0))

def ceiling (K : ℕ) := [1,K+5,2,K+6,5]

theorem gate_of (v : Slice (K+1) (board s)) (w : (board s).n = 5)
    (a : num s.val.val 2 = 2) (c : num s.val.val 3 = K+6) (r : num s.val.val 4 = 5)
    (f : (board s).Peak 3 (bare 2 (K+2)) 2) : Gate K (board s) := by
  obtain ⟨g,i,p,b⟩ := Twins.from2 v w (by omega)
  have u := p.left
  have m : i = 2 := by
    by_contra ne
    obtain rfl : i = 3 := by omega
    have k : board s G 3 4 := lower p.bit (Loc.of_bit
      ((v.attached le_rfl (by decide) (by decide : 2 ≤ 3) (by omega)).mpr ⟨rfl,rfl⟩)) (minG p.bit)
    have z := Twins.gt_parent w (by decide : 0 < 3) rfl k;omega
  subst i
  have d := Twins.reduce v w p le_rfl
  obtain ⟨t,e⟩ := d.real
  obtain ⟨y,l,k,o,z⟩ := Figure.Affine.reduce ((code_n _).symm.trans w) p
  obtain rfl : y = t.val := code_injective (k.trans e.symm)
  rw [← e] at d
  have q {h i} (m : 2 ≤ i) : p.down h i 4 ↔ i = 2 ∧ (h = G ∨ h = bare 2 0) := by
    rw [← e];exact Twins.shape d ((code_n _).trans l) (by rw [o _ (by decide),a])
      (by rw [o _ (by decide)];omega) (by omega) m
  have y0 : bare 2 0 < g := (p.edge_iff.mp ((q le_rfl).mpr ⟨rfl,.inr rfl⟩)).2
  obtain ⟨j,rfl⟩ := (low_or_own (v.cross (by decide)) p.bit).resolve_right
    (fun h => (Grid.GH.trans y0).ne h.symm)
  have h : j = 1 := by
    have k := (bare_mono 2).lt_iff_lt.mp y0
    by_contra ne
    have z := ((q le_rfl).mp (p.edge_iff.mpr ⟨Loc.head 2 1 _,bare_mono _ (by omega : 1 < j)⟩)).2
    exact z.elim (Grid.GH.trans (bare_mono 2 (by decide : 0 < 1))).ne' (bare_mono 2 (by decide : 0 < 1)).ne'
  subst j
  exact ⟨v,w,f,p,fun m => q m⟩

theorem gate (K : ℕ) : ∃ t : GeneratedExpr, Gate K (board t) ∧ t.val.val = ceiling K := by
  let p := Twins.ground_peak (K+1)
  have w := Twins.ground_size (K+1)
  have v := Shift.term_slice (Twins.base4 (K+1)) w p le_rfl 2
  have c : (term p 2).n = 5 := by rw [term_n]
  have u : (term p 2).take 4 = p.down := by
    have h : (term p 2).take 4 = term p 1 := term_head p 1
    rw [h,← Power.lower p,take_long (by rw [term_n])]
  have b := Twins.pulse p v
  obtain ⟨s,z⟩ := v.real
  rw [← z] at v c u b
  have j := Twins.gt_parent c (by decide : 0 < 3) rfl b
  have k := (Twins.digits p u).2
  obtain ⟨t,q,d,y,r⟩ := lower_five v c (by omega)
  have a := r.trans u
  obtain ⟨i,o⟩ := Twins.digits p a
  have f := Twins.next_peak p
  rw [← a] at f
  refine ⟨t,gate_of q d i o y (f.transport (fun {_ _} => take_same _ _ (by decide : 3 < 4))),?_⟩
  have h : OmegaY.Expansion.Dynamics.take t.val 2 = (OmegaY.PTO.root (K+1+2)).val := by
    apply code_injective;rw [code_take];exact q.base
  have m : t.val.val.take 2 = [1,K+5] := congrArg Subtype.val h
  rw [board,code_n,len] at d
  have step {n v} (l : n < 5) (b : num t.val.val n = v) :
      t.val.val.take (n+1) = t.val.val.take n ++ [v] := by
    rw [List.take_add_one,List.getElem?_eq_getElem (l.trans_eq d.symm)]
    rw [num,List.getElem?_eq_getElem (l.trans_eq d.symm),Option.getD_some] at b
    rw [b];rfl
  rw [← List.take_of_length_le d.le,step (by decide) y,step (by decide) o,step (by decide) i,m];rfl

end
end R5Global.Layers
