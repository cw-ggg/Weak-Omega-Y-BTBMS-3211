import R5HighLowCut
import OneYTruth.OmegaPTO.StaticSeedBound

/-! 每列的静态系数至多是从零起算的列号，故无需额外的带数。 -/
set_option autoImplicit false
namespace R5HighLow
open OmegaY Canonical Geometry Frame Expansion PTO
open WeakE
open WeakE.Cover (Shape star)
variable {F : Frame} {D n : ℕ} {m : Mountain} {X : Segment}

theorem column_bound (h : F.Normal) (s : Supported F (D+1)) (u : F.Node) :
    Row.coeff (F.height u) (D+1) ≤ u.1.val := by
  generalize eq : u.1.val = j
  induction j using Nat.strongRecOn generalizing u with
  | ind j ih =>
    subst j
    have hl := u.2.isLt
    by_cases z : u.2.val = 0
    · change Row.coeff (F.cells u.1 u.2).row _ ≤ _
      rw [show u.2 = ⟨0,by omega⟩ from Fin.ext z,h.phantom]
      exact (Row.coeff_zero _).le.trans (Nat.zero_le _)
    by_cases o : u.2.val = 1
    · change Row.coeff (F.cells u.1 u.2).row _ ≤ _
      rw [show u.2 = ⟨1,by omega⟩ from Fin.ext o,h.bottom_row]
      change Row.coeff (Row.ofList [1]) (D+1) ≤ _
      rw [Row.coeff_ofList_above _ _ (by simp)]
      exact Nat.zero_le _
    let v : F.Node := ⟨u.1,⟨u.2.val-1,by omega⟩⟩
    have hr : Real v := by change 0 < u.2.val-1; omega
    have up : F.upper v = some u := upper_of_refs (before := v) rfl
      (congrArg₂ Ref.mk rfl (show u.2.val = u.2.val-1+1 by omega))
    obtain ⟨a,ha,_⟩ := h.rawRowGeometry v u hr up
    let e : RealStoredEdge F := ⟨v,u,a,hr,up,ha⟩
    have lt : a.1.val < u.1.val := by exact (rawParent_column_lt h.toOrdered ha : a.1.val < v.1.val)
    have le : Row.coeff (F.height v) (D+1) ≤ a.1.val :=
      (band_parent h.rawRowGeometry s e).trans_le (ih _ lt a rfl)
    change Row.coeff (F.height e.upper) (D+1) ≤ _
    rw [e.row_eq h.rawRowGeometry,Row.coeff_bump]
    change Row.coeff (F.height e.lower) (D+1) ≤ a.1.val at le
    split_ifs <;> omega

def charge (h : F.Ordered) (D : ℕ) (e : RealStoredEdge F) : Price D :=
  (band (D+1) e,SourceEdges.key h D e)

theorem bounded (h : F.Normal) (s : Supported F (D+1)) (e : RealStoredEdge F) :
    Bound (charge h.toOrdered D e) e.parent.1.val := by
  refine ⟨(band_parent h.rawRowGeometry s e).trans_le (column_bound h s _),?_⟩
  intro i v eq
  simp only [charge,SourceEdges.key,Keys.eval,Pi.toLex_apply] at eq
  cases hi : e.keyTemplate h.toOrdered D i with
  | none => simp [hi] at eq
  | some c =>
    have ev : c.val = v := by
      apply WithTop.coe_injective
      simpa only [hi] using eq
    exact ev.ge.trans (e.keyTemplate_column_bound h.toOrdered hi).1

theorem higher (h : F.Normal) (s : Supported F (D+1)) (e f : RealStoredEdge F)
    (col : e.lower.1 = f.lower.1) (idx : e.lower.2.val < f.lower.2.val) :
    cost (charge h.toOrdered D e) < cost (charge h.toOrdered D f) := by
  have a := tail_sorted (K:=D+1) h.toOrdered e (fun c => c.val) (fun _ _ l => l)
  have l := PTO.strict h s e f col idx (fun c => c.val) (fun _ _ l => l)
  rw [tail_succ] at a
  rw [tail_succ,tail_succ] at l
  exact cost_lt a l

structure Covered (D : ℕ) (m : Mountain) (X : Segment) : Prop where
  shape : Shape X
  width : X.val.columns.length = m.size
  paths : ∀ (h : (Frame.ofMountain m).Ordered) (e : RealStoredEdge (Frame.ofMountain m)),
    Chain X (charge h D e) e.lower.1.val e.parent.1.val

theorem pop_path (cov : Covered D m X) (norm : (Frame.ofMountain m).Normal)
    (dim : MountainKeyDimension m (D+1)) (h : (Frame.ofMountain m.pop).Ordered)
    (a : RealStoredEdge (Frame.ofMountain m.pop)) :
    Bound (charge h D a) a.parent.1.val ∧ Chain X (charge h D a) a.lower.1.val a.parent.1.val := by
  let f := PreservesColumns.pop_prefix m
  have eq : charge norm.toOrdered D (f.storedEdge a) = charge h D a := by
    refine Prod.ext ?_ (f.storedEdge_key_eval h norm.toOrdered a D (fun c => c.val))
    simp only [charge,band,PreservesColumns.storedEdge,f.mapNode_height]
  have path := cov.paths norm.toOrdered (f.storedEdge a)
  have bd := bounded norm dim (f.storedEdge a)
  have ep : (f.storedEdge a).parent.1.val = a.parent.1.val := f.mapNode_column _
  have ec : (f.storedEdge a).lower.1.val = a.lower.1.val := f.mapNode_column _
  rw [eq,ep] at bd
  rw [eq,ep,ec] at path
  exact ⟨bd,path⟩

theorem pop_step (cov : Covered D m X) (norm : (Frame.ofMountain m).Normal)
    (dim : MountainKeyDimension m (D+1)) (ne : 0 < m.size) :
    ∃ Y, Covered D m.pop Y ∧ prior Y X := by
  obtain ⟨y,l,s,w,k⟩ := Cover.delete cov.shape (ne.trans_eq cov.width.symm)
  have len : y.val.columns.length = m.pop.size := by rw [w,cov.width,Array.size_pop]
  refine ⟨y,⟨s,len,?_⟩,l⟩
  intro h e
  have hi : e.lower.1.val < m.pop.size := e.lower.1.isLt
  exact (pop_path cov norm dim h e).2.copy fun i le => k i ((le.trans_lt hi).trans_eq len.symm)
end R5HighLow
