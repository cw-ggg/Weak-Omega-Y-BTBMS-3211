import R5SeriesFigureArchBridge

/-! 4、6 的首个孩子是 4，其后每个实际孩子可作为同一闭段的下一指标。 -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace R5Series.Figure.Gate.Arch
open OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table
open OmegaY.Expansion.Dynamics (GeneratedExpr)
open R5PointAnchor (code child)
open R5WReselectReview (Cut)
open R5TriProbe (R)
open R5Global.Level (Slice)
open Grid (Trace Roll Stamp dbl)
open Layer (Points After)
open Nest (Level Bridge Matched)
open Fall (Step Mark four)
open OneY.Normalization (push)
variable {K j r i n a d e h : ℕ} {v y u w : GeneratedExpr} {z x t b : Cut}
  {A B C D : Table} {p q s : Data}
noncomputable section
namespace Peak
variable (f : Peak K v z y x w t)
include f

theorem base : raw (OmegaY.PTO.child w 0) (child t 0) = four (raw v z) := by
  have e : term f.mark.peak 0 = board y := by rw [term_zero,f.over.front]
  have h : OmegaY.PTO.child w 0 = y := by
    apply Subtype.ext;apply code_injective;exact (native w f.over.size f.mark.peak 0).trans e
  have g := (f.fixed 0).eq;rw [e,f.step.level.fixed.eq] at g
  rw [h,← Anchor.eq_rank g,f.step.eq]

theorem link (h : t.val.val < (Ord.V (K+1) 2).val.val) (n : ℕ) :
    Link K v z y x (OmegaY.PTO.child w n) (child t n) (OmegaY.PTO.child w (n+1)) (child t (n+1)) := by
  have b0 := f.bridge n
  have eq := f.fixed n
  have m : Index K (raw (OmegaY.PTO.child w n) (child t n)) := by
    have l := f.mark.peak.left
    refine ⟨_,_,rfl,?_,?_⟩
    · rw [← eq.eq];exact wt_pos (l.trans_le (by rw [term_n];exact border_ge _ _ _))
    rw [← core,native w f.over.size f.mark.peak,wt_power (cross_zero _ _) (by decide : 0 < 2)
      b0.attached,b0.base,eq.eq,show wt 0 (R5Series.base (K+2)) = OmegaY.PTO.b (K+2) from core _]
  refine ⟨f.step,f.pre,⟨m,((Nest.rank_lt _ _).mp (R5PointAnchor.smaller f.active.ne n)).trans h⟩,
    ⟨_,by rw [native w f.over.size f.mark.peak,native w f.over.size f.mark.peak];exact b0⟩,?_,f.step_code _⟩
  rw [native w f.over.size f.mark.peak,term_cut _ _ le_rfl,f.over.front]

end Peak

namespace High
variable (d0 : High K s) (g : Mark K j r p s)
include d0 g

theorem above (a : Wave.Real K q) (l : q.2 < (peak s).2) :
    ∃ t, Holds K s t ∧ t.2 < (peak s).2 ∧ q.2 < t.2 ∧ q.2 < (roof s t).2 := by
  have h := (d0.short g).2
  obtain ⟨v,z,y,x,w,t,rfl,f⟩ := d0
  obtain ⟨b,e⟩ := Cycle.ordinary a
  rw [f.eq] at h l ⊢;rw [e] at l ⊢
  obtain ⟨n,k⟩ := R5PointAnchor.cofinal ((Nest.rank_lt t b).mpr l)
  have c := f.link h (n+1)
  exact ⟨_,⟨_,_,_,_,_,_,_,_,rfl,rfl,c⟩,(Nest.rank_lt _ _).mp (R5PointAnchor.smaller f.active.ne _),
    (Nest.rank_lt _ _).mp (k.trans_lt (R5PointAnchor.increasing f.active (by omega))),
    by rw [c.eq];exact (Nest.rank_lt _ _).mp (k.trans_lt (R5PointAnchor.increasing f.active (by omega)))⟩

theorem place (m : Short K q) (l : q.2 < (peak s).2) : Holds K s q := by
  obtain ⟨_,h,_,k,_⟩ := d0.above g (.inr m.1) l;exact h.down m k.le

theorem children (n : ℕ) : next (peak s) 0 = four s ∧
    next (peak s) (n+1) = roof s (next (peak s) n) ∧ Holds K s (next (peak s) n) := by
  have h := (d0.short g).2
  obtain ⟨v,z,y,x,w,t,rfl,f⟩ := d0
  rw [f.eq] at h ⊢
  rw [raw_next,raw_next,raw_next]
  have c := f.link h n
  exact ⟨f.base,c.eq.symm,_,_,_,_,_,_,_,_,rfl,rfl,c⟩

end High
end
end R5Series.Figure.Gate.Arch
