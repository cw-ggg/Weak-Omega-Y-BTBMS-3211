import R5SeriesFigureZeroMove

/-! 以零父号双头前缀为底，任意较低正指标均可代入，所得是指标层的真实配对。 -/
set_option autoImplicit false
set_option maxHeartbeats 1450000
namespace R5Series.Figure.Gate.Zero
open OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table
open OmegaY.Expansion.Dynamics (GeneratedExpr)
open R5PointAnchor (code child Ready)
open R5WReselectReview (Cut)
open R5TriProbe (R)
open Nest (Level Vertical)
open Nest.Power (Bar)
open Ordinal
open scoped Ordinal
open R5Global.Level (Slice)
open OmegaY.PTO (rho)
noncomputable section
variable {K j n : ℕ} {y u v : GeneratedExpr} {x t z : Cut} {p q : Data}

theorem identified (a : Slice K (board y)) (b : Index K (raw v z)) (f : wt 2 (board y) = R z) : y = v := by
  apply (typein_inj OmegaY.PTO.Before).mp
  change rho y = rho v
  rw [← core,a.rank,b.info.2,f]

theorem slice (a : Short K (raw v z)) : Slice K (board v) ∧ wt 2 (board v) = R z ∧ 2 < (board v).n := by
  obtain ⟨y,_,u,h,w⟩ := represent a.1.info.1 ((Nest.rank_lt _ _).mpr a.2)
  have m : Slice K (board y) := ⟨⟨_,rfl⟩,h,u⟩
  obtain rfl := identified m a.1 w
  exact ⟨m,w,lt_of_not_ge fun b => a.1.info.1.ne ((wt_empty b).symm.trans w)⟩

theorem small (a : Roof K j 0 p) (b : Index K q) (h : q.2 < p.2) : Short K q :=
  ⟨b,h.trans (All.double a.good).below⟩

theorem lower (a : Short K q) : 2 < q.1.length ∧ Affine.num q.1 2 = 2 ∧ q.1.take 2 = [1,K+4] ∧
    ClearY 0 2 q.1 := by
  obtain ⟨⟨v,z,rfl,g⟩,h⟩ := a
  obtain ⟨c,_,w⟩ := slice (K:=K) (v:=v) (z:=z) ⟨⟨_,_,rfl,g⟩,h⟩
  have f : OmegaY.Expansion.Dynamics.take v.val 2 = (OmegaY.PTO.root (K+2)).val := by
    apply code_injective;rw [code_take];exact c.base
  exact ⟨w.trans_eq (code_n _),top_two c.attached w,congrArg Subtype.val f,
    fun _ l m => attached_lower c.attached l m⟩

theorem code_eq (b : Bar K j y x) (z : Cut) : R4Validity.enc (placeB j 0 x.val.val z.val.val) =
    Socket.out (code (child x 0)).columns 0 (code z) := by
  apply TBMSY.BTBMS.NER.Raw.Scope.cols_inj
  rw [Socket.out_cols,Socket.run,b.count,moved,placeB,R4Validity.columns,BTBMS.Tree.cols,
    List.map_append,List.map_take,← R4Validity.columns,R4Validity.columns (BTBMS.Scan.shift 0 j z.val.val),
    List.map_map,List.map_map]
  change (code x).columns.take j ++ _ = _
  rw [b.front];exact congrArg ((code (child x 0)).columns ++ ·) (List.map_congr_left (fun c _ => filled c 0))

theorem place (b : Bar K j y x) (h : R z < R x) :
    ∃ t : Cut, placeB j 0 x.val.val z.val.val = t.val.val ∧ R t = R (child x 0)*ω ^ R z ∧ R t < R x := by
  obtain ⟨n,a⟩ := R5PointAnchor.cofinal h
  have w := b.wide
  obtain ⟨t,d,f⟩ := Rows.shrink (by rw [b.count];omega) (b.step n) a
  exact ⟨t,R4Validity.enc_injective ((code_eq b z).trans f.symm),b.rank f,
    d.trans_lt (R5PointAnchor.smaller (by simp [b.col]) _)⟩

theorem move (b : Bar K j y x) (a : Index K (raw v z)) (h : R z < R x) :
    ∃ u, Vertical K (j+2) b.mark.down (board v) (board u) ∧ wt 2 (board v) = R z := by
  obtain ⟨n,d⟩ := R5PointAnchor.cofinal h
  obtain ⟨_,_,c,f⟩ := (b.bridge n).descend (d.trans_eq (b.equal n).symm)
  obtain ⟨u,rfl⟩ := c.image
  obtain ⟨w,rfl⟩ := c.real
  obtain rfl := identified (y:=w) ⟨c.real,c.base,c.attached⟩ a f
  exact ⟨u,c,f⟩

theorem start (b : Bar K j y x) (c : Vertical K (j+2) b.mark.down (board v) (board u))
    (w : 2 < (board v).n) : (board u).take (j+2) = (board y).take (j+2) := by
  rw [← take_take _ (Nat.le_succ (j+2)),c.front w,R5Global.Power.pre b.mark le_rfl]

theorem power (a : Roof K j 0 (raw y x)) (b : Index K (raw v z)) (h : R z < R x) :
    ∃ u t, pack j 0 (raw y x) (raw v z) = raw u t ∧ Index K (raw u t) ∧
      R t = R (child x 0)*ω ^ R z ∧ R t < R x := by
  have k := bar a
  obtain ⟨u,c,d⟩ := move k b h
  obtain ⟨t,e,f,g⟩ := place k h
  have w : 2 < (board v).n := lt_of_not_ge fun l => b.info.1.ne ((wt_empty l).symm.trans d)
  have q := start k c w
  have front : OmegaY.Expansion.Dynamics.take u.val (j+2) = OmegaY.Expansion.Dynamics.take y.val (j+2) := by
    apply code_injective;rw [code_take,code_take];exact q
  have l : Affine.num y.val.val (j+2) = 4 := a.base
  have m : Affine.step j y.val.val v.val.val = u.val.val := by
    have eq : (fun n => n+4-3) = Nat.succ := by funext n;omega
    rw [Affine.step,l,eq,← word c,← show u.val.val.take (j+2) = y.val.val.take (j+2) from
      congrArg Subtype.val front,List.take_append_drop]
  have p : Slice K (board u) := by
    refine ⟨c.image,?_,c.attached'⟩
    rw [← take_take _ (by omega : 2 ≤ j+2),q,take_take _ (by omega),k.level.base]
  have r := (base a).2.2
  refine ⟨u,t,Prod.ext m e,⟨u,t,rfl,?_,?_⟩,f,g⟩
  · rw [f];exact mul_pos ((root_positive _).trans r.upper) (opow_pos _ omega0_pos)
  rw [← core,p.rank,wt_power (p.cross (by decide)) c.wide c.exit,q,r.fixed.eq,← c.rank,d,f]

theorem raised (a : Roof K j 0 p) (b : Index K q) (h : q.2 < p.2) :
    Index K (pack j 0 p q) ∧ (pack j 0 p q).2 < p.2 := by
  obtain ⟨y,x,rfl,_⟩ := a.good
  obtain ⟨v,z,rfl,u⟩ := b
  obtain ⟨_,_,e,d,_,l⟩ := power a (v:=v) (z:=z) ⟨_,_,rfl,u⟩ ((Nest.rank_lt _ _).mpr h)
  rw [e];exact ⟨d,(Nest.rank_lt _ _).mp l⟩

end
end R5Series.Figure.Gate.Zero
