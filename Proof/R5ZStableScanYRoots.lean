import R5ZStableEntryY
import R5ZTipStructBridge
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace R5ZStableScanY
open R5Z R5Z.OY R5Z.Fee R5Z.Fee.Pieces R5Z.Failure R5Z.Outer R5Z.Failure.FeeStar
open R5Z.Letter.SupportY R5ZZoneYRun R5ZHeadWF R5ZStableY R5ZStableEntryY
open OmegaY.Normalization Scale Table OmegaY.Expansion Dynamics
open R5Series.Figure.Affine (num)
variable {s : Expr} {w : Letter.Word} {x d : ℕ}

abbrev Price := Pieces.Packet Word Word Word
abbrev Payment := Projection.Slot Price
abbrev Charge := Projection.Letter Price
noncomputable def receipts (s : Expr) := Forest.fees Forest.original (code s)
noncomputable def ledger (s : Expr) (x : ℕ) :=
  published (receipts s) (code s) (priceStop (code s)) secondRow x
noncomputable def ranked (s : Expr) (x : ℕ) :=
  rankedFees (receipts s) (code s) (priceStop (code s)) x
noncomputable def quote (s : Expr) := quoteBody (code s) (Forest.original.fill (code s))

/-- 公开头的实号、名次和逆查在同一张表上。 -/
structure Seen (s : Expr) (x : ℕ) : Prop where
  root : Root s x
  raw : ∀ t ∈ ledger s x, (ofLex t).1 = 2
  embedded : ∀ t ∈ ledger s x, ∀ i, useName (ofLex (ofLex t).2).2 i → i = 2
  zero : ∀ t ∈ ranked s x, (ofLex t).1 = 0
  back : (ranked s x).map (rankSlot (unrank (code s) x)) = ledger s x

theorem seen (r : Root s x) (v : Forest.Relative.Readable (code s) Forest.original) : Seen s x := by
  obtain ⟨k,h,z⟩ := v.2.2.2 r.registered (priceStop (code s))
  have raw (t) (a : t ∈ ledger s x) : (ofLex t).1 = 2 := by
    have b := (k t a).2
    rw [r.trail] at b
    exact List.mem_singleton.mp b
  refine ⟨r,raw,?_,?_,z⟩
  · intro t a i y
    have b := h _ a _ y
    rw [r.trail] at b
    exact List.mem_singleton.mp b
  intro t a
  obtain ⟨u,e,rfl⟩ := List.mem_map.mp a
  change (pathOf (code s) x).idxOf (ofLex u).1 = 0
  rw [raw u e,r.trail];rfl

theorem first (f : yFace.Fin w) (h : stable w = true) :
    ∃ s : Expr, s.val = fullHead w ∧ Input s ∧ Local (code s) 2 ∧
    Forest.Relative.Readable (code s) Forest.original ∧
    (visibleRoots w).head? = some 3 ∧
    visibleRoots w = directSites (receipts s) (code s) 2 (priceStop (code s)) ∧
    directHeads (receipts s) (code s) 2 (priceStop (code s)) =
      (visibleRoots w).map (fun x => toLex (1,ranked s x)) ∧
    ∀ x ∈ visibleRoots w, Seen s x := by
  classical
  obtain ⟨s,e,a,l,v,o,k⟩ := first_layer f h
  have u := Forest.Relative.internal a.first l
  have r : ∀ x ∈ visibleRoots w, Seen s x := fun x t => seen ((k x).mp t).1 u
  have eq : visibleRoots w = directSites (receipts s) (code s) 2 (priceStop (code s)) := by
    refine o.eq_of_mem_iff ?_ ?_
    · exact (((List.pairwise_lt_range.filter _).filter _).filter _)
    intro x
    rw [k,directSites,List.mem_filter,publicSites,List.mem_filter,mem_sites,decide_eq_true_eq,decide_eq_true_eq]
    constructor
    · rintro ⟨p,n⟩
      exact ⟨⟨⟨p.direct.1.bound,p.direct.1⟩,p.registered,n⟩,p.direct⟩
    rintro ⟨⟨_,_,n⟩,p⟩
    obtain ⟨t,b,_,_,_,_,_,_,_,q⟩ := R5ZStableEntryY.readY f h
    obtain rfl := Subtype.ext (b.trans e.symm)
    exact ⟨(q x).mp (((roots_spec a e).2 x).mpr p),n⟩
  refine ⟨s,e,a,l,u,v,eq,?_,r⟩
  rw [directHeads,←eq]
  apply List.map_congr_left
  intro x m
  rw [publicHead,publicTag,(r x m).root.position];rfl
end R5ZStableScanY
