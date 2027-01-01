import R5ZFeeForestInputs
/-! 片内全部树和片间全部副列由原生短返回和单树比较同时给出降序。 -/
set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace R5Z.Fee.Pieces.Forest
open Classical OY OmegaY.Normalization.Scale Table Failure Failure.FeeStar Outer
open OneY.Normalization (push)
noncomputable section
variable {A : Table} {u v m f q d r n i j x y k w z : ℕ} {h : Addr} {a b : Side}
  {γ β ν : Type} [LinearOrder γ] [LinearOrder β] [LinearOrder ν] [OrderBot ν]
  {P : Parts γ β ν} {L : List ℕ} {tags : ℕ → Option ℕ}

theorem scan_desc (h : L.Pairwise (fun i j => ∀ k n, tags i = some k → tags j = some n →
    twig P j n ≤ twig P i k)) : Desc (ofLex (scan P tags u v L)).1 := by
  induction L with
  | nil => exact .nil
  | cons i L ih =>
    obtain ⟨c,t⟩ := List.pairwise_cons.mp h
    rw [scan_step,join.eq_def]
    split
    · exact .nil
    next k a =>
      refine List.pairwise_cons.mpr ⟨?_,ih t⟩
      intro x b
      obtain ⟨j,r,n,e,rfl⟩ := scan_inside x b
      exact c j r _ _ a e

variable (c : Input A q d P) (s : Anchors A) (o : A.Ordered)
include c s o

theorem Input.trees (p : Site A m u v) : Desc (ofLex (all A P m u v)).1 := by
  apply scan_desc
  apply (roots_sorted _ _ _ _).imp_of_mem
  intro x i hx hi l k n tk tn
  obtain ⟨x0,x1,X⟩ := roots_mem.mp hx
  obtain ⟨i0,i1,I⟩ := roots_mem.mp hi
  have z := c.marked s o p
  obtain ⟨y,y1,Y⟩ := find_root o z.block X.1.left x1
  obtain ⟨j,j1,J⟩ := find_root o z.block I.1.left i1
  have e := direct_return o l Y J X I (c.checks.inside p X l I J j1)
  have req : Request A q d (here m u v) (shiftSide m u v x (i-x)) := .peer p X.1.left
  have t : y ≤ i := le_of_not_gt fun a => X.1.left.not_ge (I.2 ((Y.span _).mpr ⟨l,a⟩))
  have cmp := tree_step (req.aligned c.checks c.exceptional s o) (c.single req) ⟨I,J,j1⟩ ⟨X,Y,y1⟩ (.inr rfl) (.inl le_rfl)
    (by simp only [Side.index,here,shiftSide];omega) tn tk
    (by change run A 2 0 i j ≤ _;rwa [run_zero]) (fun _ _ => t.trans_lt i1)
  exact cmp.elim le_of_lt (fun h => h.1.le)

theorem Input.copies (a : Copy A f m h x y) (b : Copy A f m h u v) (l : x < u) :
    all A P m u v ≤ all A P m x y := by
  have m0 := a.source.direct.1.left.trans (a.first o)
  have e := same_return o l (a.range o) (b.range o) (c.checks.outside a b l)
  have r : Request A q d (here m u v) (shiftSide m x y x (u-x)) := by
    have r := Request.back (q:=q) (d:=d) (n:=u-x) a.site (r:=x) (y:=v) (by
      rw [push_left m0,Nat.add_sub_of_le l.le];exact b.site) m0.le le_rfl
    rwa [push_left m0,Nat.add_sub_of_le l.le] at r
  have t := c.assembly s o r (by simp only [here,shiftSide];omega)
    (by change run A 2 0 (u+1) v ≤ _;rwa [run_zero])
  exact t.elim le_of_lt (fun h => h.1.le)

omit c s o in
theorem ranges_up (L : List Word) (u : ℕ) : (ranges u L).Pairwise (fun a b => a.1 < b.1) ∧
    ∀ z ∈ ranges u L, u ≤ z.1 := by
  induction L generalizing u with
  | nil => exact ⟨.nil,fun _ t => by contradiction⟩
  | cons W L ih =>
    obtain ⟨a,b⟩ := ih (u+1+W.length)
    have r : ∀ z ∈ ranges (u+1+W.length) L, u < z.1 := fun z t => by have := b z t;omega
    refine ⟨List.pairwise_cons.mpr ⟨r,a⟩,?_⟩
    intro z t
    rcases List.mem_cons.mp t with rfl|t
    · exact le_rfl
    exact (r z t).le

theorem Input.sorted : SortedBodies A (priceStop A) (fill A P) := by
  intro f m h a t
  constructor
  · rw [readBundles,OY.Desc,List.pairwise_map]
    apply (ranges_up _ _).1.imp_of_mem
    rintro ⟨x,y⟩ ⟨u,v⟩ i j l
    have g : Copy A f m h x y := ⟨a,t,i⟩
    have b : Copy A f m h u v := ⟨a,t,j⟩
    apply (bundle_strict (unrank_strict A m)).le_iff_le.mp
    rw [read_all (c.checks.place s o b.site),read_all (c.checks.place s o g.site)]
    exact c.copies s o g b l
  intro z hz
  obtain ⟨⟨u,v⟩,j,rfl⟩ := List.mem_map.mp hz
  have r : Site A m u v := ⟨f,h,a,t,j⟩
  have T := c.trees s o r
  rw [← read_all (c.checks.place s o r) _ (priceStop A)] at T
  change Desc ((ofLex (readBundle A (priceStop A) (fill A P) m (u,v))).1.map
    (rankTree (unrank A m))) at T
  rw [OY.Desc,List.pairwise_map] at T
  exact T.imp (fun y => (rank_tree_strict (unrank_strict A m)).le_iff_le.mp y)
end
end R5Z.Fee.Pieces.Forest
