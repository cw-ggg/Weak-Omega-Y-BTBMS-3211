import R5LayersBlocks

/-! 低层末 3 的第 n+1 个孩子与高层五列入口的第 n 个孩子相配。 -/
set_option autoImplicit false
set_option maxHeartbeats 1550000
namespace R5Global.Layers
open R5Series OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table
open R5Global.Level (Slice)
open R5Global.Exponents (Shift Twins)
open OneY.Normalization (push)
noncomputable section
variable {A B : Table} {K j x i a n k r d : ℕ} {h : Addr}

theorem parity (b : 3 ≤ j) : ∃ r, j = 3+r*2 ∨ j = 4+r*2 := ⟨(j-3)/2,by omega⟩

theorem bottom (m : 1 ≤ K+2) (n : ℕ) : Pattern K (term (py (K+2) m) (n+1)) := by
  let p := py (K+2) m
  have u : Point p.down 1 0 (K+2) := by
    refine ⟨(base_peak _).transport (fun {_ _} => ((p.down_same.trans (y_pre _)) (by decide : 1 < 2)).symm),?_⟩
    intro g i l y;have := lt y;omega
  have v : Point p.down 2 0 0 := ⟨py_down m,fun l y => l.ne' ((py_bits m).mp y).2⟩
  intro j b w
  rw [term_n,border] at w
  obtain ⟨r,rfl|rfl⟩ := parity b
  · left;refine ⟨r,rfl,?_⟩
    have q := u.copy p (r:=r+1) (n:=n+1) (by decide) (by unfold border;omega) (by omega)
    rw [show 1+(r+1)*2 = 3+r*2 by omega,show 0+(r+1)*2 = 2+r*2 by omega] at q;exact q
  right;refine ⟨r,rfl,?_⟩
  have q := v.copy p (r:=r+1) (n:=n+1) le_rfl (by unfold border;omega) (by omega)
  rw [show 2+(r+1)*2 = 4+r*2 by omega,show 0+(r+1)*2 = 2+r*2 by omega] at q;exact q

theorem Gate.top (v : Gate K A) (n : ℕ) : Pattern K (term v.peak n) := by
  let p := v.peak
  have u : Point p.down 3 2 (K+2) := by
    refine ⟨v.first.transport (fun {_ _} => (p.down_same (by decide : 3 < 4)).symm),?_⟩
    intro g i l y;have := lt y;omega
  have d : Point p.down 4 2 0 := by
    refine ⟨⟨(v.down le_rfl).mpr ⟨rfl,.inr rfl⟩,?_⟩,fun l y => l.ne' ((v.down l.le).mp y).1⟩
    intro g i t
    rcases lt_or_ge i 2 with l|l
    · have e := ((Twins.reduce v.slice v.size p le_rfl).cross (by decide : 0 < 1) l (by decide) t).1
      exact ⟨e.trans_le Grid.GH.le,fun _ => l.le⟩
    obtain ⟨rfl,rfl|rfl⟩ := (v.down l).mp t
    · exact ⟨Grid.GH.le,fun _ => le_rfl⟩
    exact ⟨le_rfl,fun _ => le_rfl⟩
  intro j b w
  rw [term_n,border] at w
  obtain ⟨r,rfl|rfl⟩ := parity b
  · left;exact ⟨r,rfl,u.copy p (by decide) w (by omega)⟩
  right;exact ⟨r,rfl,d.copy p le_rfl w (by omega)⟩

theorem low_slice (m : 1 ≤ K+2) (n : ℕ) : Slice K (term (py (K+2) m) n) :=
  ⟨⟨_,native _ (y_size _) _ _⟩,y_head m n,y_attached m n⟩

theorem Gate.twins (v : Gate K A) (n : ℕ) :
    Twins K (term (py (K+2) (by omega)) (n+1)) (term v.peak n) := by
  have m : 1 ≤ K+2 := by omega
  have u := low_slice m (n+1)
  have t := Shift.term_slice v.slice v.size v.peak le_rfl n
  have e : (term (py (K+2) m) (n+1)).n = (term v.peak n).n := by rw [term_n,term_n,border,border];omega
  have a := maps u t (bottom m n) (v.top n) e
  have b := maps t u (v.top n) (bottom m n) e.symm
  exact ⟨u,t,e,fun ⦃_ _ _⦄ l => Twins.iff_maps u t a b l⟩

end
end R5Global.Layers
