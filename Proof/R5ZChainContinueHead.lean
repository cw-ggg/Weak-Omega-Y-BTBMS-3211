import R5ZChainContinuePeak

/-! 不计列数的单头支付。以原生截点秩作材料，所有截点内部下降均能严格应答。 -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace R5ZChainContinue
open OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table R5Series
open R5ZChain.HZY R5ZChain.HZY.Segment
open R5WReselectReview (Cut)
open R5PointAnchor (code child)
open R5TriProbe (R)
open Ordinal
noncomputable section
variable {T V : Table} {j n i d : ℕ} {x y z t : Cut}

def load (j : ℕ) (x : Cut) := Height.put (Cap.prefixB j) (Cap.pair (j+1) (j-1)) (j+1) x

structure Head (j : ℕ) (T : Table) (x z : Cut) : Prop where
  label : R x = wt 7 T
  diagram : code z = load j x

theorem Head.lower (b : Head j T x z) : R (child C j) ≤ R z := by
  apply Zero.lower;rw [b.diagram,load,Height.put,TBMS.Native.Expr.columns]
  exact List.prefix_append _ _

theorem beginAt (l : 2 ≤ j) (p : wt 7 T < R (child C j)) :
    ∃ x z, Head j T x z ∧ R z < R (child C (j+1)) := by
  obtain ⟨x,f⟩ := Height.obtain_rank p
  obtain ⟨z,e,h⟩ := Cap.initialized (g:=j-1) (by omega) (by omega) (f.trans_lt p) 0
  exact ⟨x,z,⟨f,e⟩,h⟩

theorem Head.write (b : Head j T x z) (l : wt 7 V < wt 7 T) (n : ℕ) :
    ∃ y t : Cut, R y = wt 7 V ∧ code t = Height.copies (Cap.prefixB j) (Cap.pair (j+1) (j-1))
      (j+1) y n ∧ R t < R z := by
  obtain ⟨y,p⟩ := Height.obtain_rank (l.trans_eq b.label.symm)
  obtain ⟨t,m,k⟩ := Height.supply b.diagram (p.trans_lt (l.trans_eq b.label.symm)) n
  exact ⟨y,t,p,m,k⟩

theorem Head.step (b : Head j T x z) (e : Edge 7 V T) : ∃ y t, Head j V y t ∧ R t < R z := by
  obtain ⟨y,t,p,m,k⟩ := b.write (lt_wt e) 0
  exact ⟨y,t,⟨p,m⟩,k⟩

theorem Head.path (b : Head j T x z) (e : Reach 7 V T) : ∃ y t, Head j V y t ∧ R t ≤ R z := by
  induction e generalizing x z with
  | refl => exact ⟨x,z,b,le_rfl⟩
  | tail _ f ih =>
    obtain ⟨y,t,p,m⟩ := b.step f
    obtain ⟨u,v,r,k⟩ := ih p
    exact ⟨u,v,r,k.trans m.le⟩

theorem Head.order (b : Head j T x z) (c : Head j V y t) : R z < R t ↔ wt 7 T < wt 7 V := by
  have f {T V : Table} {x y z t : Cut} (u : Head j T x z) (v : Head j V y t) (l : wt 7 T < wt 7 V) : R z < R t := by
    obtain ⟨w,g,k⟩ := Height.supply v.diagram (u.label.trans_lt (l.trans_eq v.label.symm)) 0
    exact (R5PointAnchor.code_inj (u.diagram.trans g.symm)) ▸ k
  refine ⟨fun h => ?_,f b c⟩
  rcases lt_trichotomy (wt 7 T) (wt 7 V) with y|e|m
  · exact y
  · obtain rfl := Height.ordinal_eq (b.label.trans (e.trans c.label.symm))
    obtain rfl := R5PointAnchor.code_inj (b.diagram.trans c.diagram.symm)
    exact (lt_irrefl _ h).elim
  exact (h.asymm (f c b m)).elim

theorem compressed (l : 2 ≤ j) (p : OmegaY.PTO.rho (row 0 i) < R (child C j)) :
    ∃ x z, Head j (Blocks.B 0 (i+1)) x z ∧ R z < R (child C (j+1)) ∧
      ∀ T, Reach 7 T (Blocks.B 0 (i+1)) → ∃ y t, Head j T y t ∧ R t ≤ R z := by
  obtain ⟨x,z,b,h⟩ := beginAt l ((prior 0 i).trans_lt p)
  exact ⟨x,z,b,h,fun _ e => b.path e⟩
end
end R5ZChainContinue
