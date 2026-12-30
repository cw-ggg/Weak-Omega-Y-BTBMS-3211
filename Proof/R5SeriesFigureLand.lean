import R5SeriesFigureFloor

/-! 同一弱子项的普通精确读回是挂接区的首列。 -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace R5Series.Figure.Nest.Floor
open R5PointAnchor (code child)
open R5WReselectReview (Cut)
open R5TriProbe (R node)
open OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table
open OmegaY.Expansion.Dynamics (GeneratedExpr)
open TBMS.Native (one)
open scoped Ordinal
variable {K j i : ℕ} {p : Data} {x z t : Cut} {y u v : GeneratedExpr}

def edge (j : ℕ) (p : Data) := plug j p (Power.root (tierY p.1))

def stop (j : ℕ) (p : Data) := cut (edge j p) (j+1)

theorem edge_size (b : Last j p) : (edge j p).1.length = j+4 ∧ (edge j p).2.cols.length = j+2 := by
  have t := Axis.site b (rfl : tierY p.1 = _)
  exact ⟨t.length (Power.local_root _),t.measure (Power.local_root _)⟩

theorem length (b : Last j p) : (stop j p).1.length = j+3 ∧ (stop j p).2.cols.length = j+1 := by
  rw [stop,cut,BTBMS.Tree.cols,List.length_take,List.length_take,(edge_size b).1,(edge_size b).2]
  omega

theorem first (b : Last j p) : (stop j p).1 = (next (edge j p) 0).1 := by
  have v := (edge_size b).1
  have h : Matched (tierY p.1) (edge j p) :=
    (inner_insert b rfl (Power.local_root _) (lower b rfl)).1
  obtain ⟨y,x,g,_⟩ := h
  rw [stop,g,raw_next]
  rw [g] at v
  change y.val.val.length = _ at v
  change y.val.val.take _ = (OmegaY.Expansion.Dynamics.next y.val 0).val
  rw [OmegaY.Expansion.Dynamics.next_zero,v,show j+4-1=j+1+2 by omega]

theorem ordinary (b : Last j p) : (stop j p).2 =
    .node (p.2.cols.take j ++ [[(j-1,.empty)]]) := by
  have w : (p.2.cols.take j).length = j := by rw [List.length_take,(LastSize b).2];omega
  rw [stop,cut,edge,plug,mountB,BTBMS.Tree.cols,List.take_append,
    List.take_of_length_le (by omega : (p.2.cols.take j).length ≤ j+1),w,Nat.add_sub_cancel_left,
    List.take_succ_cons,List.take_zero]

theorem label (_a : Host K j y x) (b : Last j (Figure.raw y x)) (e : code z = one) :
    R4Validity.enc (stop j (Figure.raw y x)).2 = Socket.out ((code x).columns.take j) (j-1) (code z) := by
  apply TBMSY.BTBMS.NER.Raw.Scope.cols_inj
  rw [ordinary b,e,Socket.out_cols,Socket.run,R4Validity.columns,BTBMS.Tree.cols,List.map_append,
    List.map_take,← R4Validity.columns]
  simp only [one,TBMS.Native.Expr.columns,List.nil_append,List.map_cons,List.map_nil,
    R4Validity.col,R4Validity.cell,R4Validity.enc_empty,Socket.port_nil];rfl

theorem local_result (a : Host K j y x) (b : Bridge K (j+2) (j+1) a.mark.peak.down
    (board (OmegaY.PTO.child (ground K) 0)) (board u)) (g : R z = 1)
    (f : code t = Socket.out ((code x).columns.take j) (j-1) (code z)) : Level K (board u) t := by
  have h := a.wide
  have d := b.len
  have w : (board (OmegaY.PTO.child (ground K) 0)).n = 3 := by
    rw [native _ (size K) (peak K),term_zero,take_n,size];rfl
  have e : (board u).take (j+2) = (board y).take (j+2) := by
    rw [← take_take _ (Nat.le_succ (j+2)),b.front (by omega)]
    exact take_eq (a.mark.peak.down_same.trans (take_same _ _).symm)
      (by rw [Peak.down_n];omega) (by rw [take_n,a.size];omega)
  obtain ⟨P,m,r⟩ := a.site
  have f' := Grid.Trace.part (A:=board u) (by omega : j+2 ≤ (board u).n)
    (by rw [e];exact m) b.exit r (b.rank.symm.trans ((local_one _).trans g.symm))
  exact ⟨by rw [← take_take _ (by omega : 5 ≤ j+2),e,take_take _ (by omega),a.shape.beginY],
    f'.chain,b.attached',Grid.solve _ f' (by rw [f,Socket.out_cols])⟩

theorem strict (b : Last j p) : Matched (tierY p.1) (stop j p) ∧
    (stop j p).2 < (next (edge j p) 0).2 := by
  obtain ⟨y,x,rfl,a⟩ := host b rfl
  let K := tierY (Figure.raw y x).1
  have w := b.wide
  have f := lower b (rfl : tierY (Figure.raw y x).1 = K)
  have l := Power.local_root K
  rw [raw] at f l
  obtain ⟨u,t,c,m,_⟩ := a.inner_place l.info ((rank_lt x _).mpr f)
  have q : edge j (Figure.raw y x) = Figure.raw u t := by
    rw [edge,raw]
    exact Prod.ext (a.inner_mount l.info c) (R4Validity.enc_injective ((mount_code a l.info.ready).trans m.symm))
  have cs : j-1 < ((code x).columns.take j).length := by rw [a.count];omega
  have e := Socket.step cs (live _) m 0
  obtain ⟨z,z0,z1,v⟩ := one_exists K
  obtain ⟨d,h,g⟩ := Rows.shrink cs e v
  have r : R d < R (child t 0) := by
    refine h.lt_of_ne fun u => ?_
    have eq : d = child t 0 := by
      letI := R5WEqualityWindow.orderF
      apply Ordinal.typein_injective R5WReselectReview.below
      rw [← R5TriProbe.position,← R5TriProbe.position,u]
    exact socket a z z0 e (g.symm.trans (congrArg R5PointAnchor.code eq))
  have s : stop j (Figure.raw y x) = Figure.raw (OmegaY.PTO.child u 0) d := by
    apply Prod.ext
    · rw [first b,q,raw_next];rfl
    exact R4Validity.enc_injective ((label a b z0).trans g.symm)
  rw [s,q,raw_next]
  exact ⟨⟨_,_,rfl,local_result a (c.transfer (size K) (peak K) le_rfl 0) z1 g⟩,
    (rank_lt _ _).mp r⟩

theorem mismatch (b : Last j p) : ¬ R5Translator.EqualRank (next (edge j p) 0).1 (next (edge j p) 0).2 := by
  intro h
  obtain ⟨m,e⟩ := strict b
  exact e.ne ((m.rank.identify h).mp (first b))

end R5Series.Figure.Nest.Floor
