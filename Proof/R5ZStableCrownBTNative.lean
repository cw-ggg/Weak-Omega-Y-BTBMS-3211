import R5ZStableCrownBT
set_option maxHeartbeats 1800000
namespace R5ZStableCrownBT
open R5Z BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History R5Z.HistRun
open R5Z.HistLocal R5Z.HistStart R5Z.HistPrefix R5ZStableInflate
open R5ZZoneBTRun (RealHead)
open R5ZRenameBT (FiniteLeaves)
variable {d D W V J H K : Forest} {s : List Key} {R P T B : Stack} {a c l : Column} {z p q x : ℕ}
open R5ZStableBT (decodeHead stable decode_std)
variable {E : Forest} {A : Stack} {o : ColAddr} {b : Column}

/-- 任意真实栈的原件上界。地址可在任一附件内，冠可带非空回复尾。 -/
theorem native_crown (std : IsStd E) (st : StackAt E o A) (get : E.colAt o = some b)
    (k : KeyOK A.length s)
    (lay : (Phys.body E o).cols = P ++ History.crown A.length b s P :: R) :
    PhysBT.body (A.length+1+P.length) R < shift A.length (1+P.length) (Phys.body E o) ∧
    forest (top (A.length+1+P.length) s R) ≤ shift A.length (1+P.length) (forest P) := by
  have ear := st.sound (std_inL std).1 get A.length (by simp)
  rw [read_prefix (List.prefix_refl _)] at ear
  have ord := native_order std o
  rw [← st.equation get] at ord
  have rows := (native_fit std st get).2
  obtain ⟨i,e,_⟩ := crown_exit (A:=A) ear k P
  have v : Place (A ++ [b]).length (Phys.body E o) P (History.crown A.length b s P)
      (PhysBT.body (A.length+1+P.length) R) := by
    rw [← unpack (Phys.body E o),lay,List.length_append,List.length_singleton];exact here _ _ _ _
  obtain ⟨_,t,g,r,l⟩ := actual_place st get (List.prefix_refl _) v
  have h := l.trans_lt (exits std t g r e)
  rw [show (A ++ [b] ++ P).length-A.length=1+P.length by simp;omega] at h
  exact ⟨h,cut_raw ear ord k rows lay ((forest_prefix (D:=forest (top _ _ _))
    (high_prefix _ _ _)).trans h.le)⟩

/-- 不预设冠内高段能退号。退号坐标的上下界分别来自原件和试放比较。 -/
theorem native_image (std : IsStd E) (st : StackAt E o A) (get : E.colAt o = some b)
    (k : KeyOK A.length s)
    (lay : (Phys.body E o).cols = P ++ History.crown A.length b s P :: R) :
    ∃! W, shift (A.length+1) P.length W = forest (top (A.length+1+P.length) s R) ∧
      W ≤ shift A.length 1 (forest P) ∧ project A.length W ≤ forest P ∧
      ∀ V, Drops A.length s (A.length+2) (shift A.length 1 (forest P)) V →
        V ≤ W → project A.length W = forest P := by
  obtain ⟨Z,t⟩ := (native_borders std st get _ _ _ lay _ (first_crown k.2.2 k.2.1 b P) le_rfl).image
  have j := congrArg Tree.cols t
  rw [PhysBT.shift_cols] at j
  let U := top (A.length+1+P.length) s R
  let W := forest ((Z.cols.drop 1).take U.length)
  have eq : shift (A.length+1) P.length W = forest U := by
    apply cols_inj
    rw [PhysBT.shift_cols,show W.cols = (Z.cols.drop 1).take U.length from rfl,List.map_take,List.map_drop,j,Tree.cols,
      List.drop_succ_cons,List.drop_zero]
    exact (List.prefix_iff_eq_take.mp (show U <+: R from (read_high _ _ _ _).1)).symm
  have cap : W ≤ shift A.length 1 (forest P) := by
    have g := gap_comp P.length (Nat.le_succ A.length) le_rfl (forest P)
    rw [show A.length.succ-A.length=1 by omega,show A.length.succ+P.length-A.length=1+P.length by omega] at g
    exact le_of_not_gt fun bad => (native_crown std st get k lay).2.not_gt
      (by rw [← g,← eq];exact (shift_lt_shift _ _).mpr bad)
  have p := (project_le A.length W (forest P)).mpr cap
  refine ⟨W,⟨eq,cap,p,?_⟩,fun _ v => shift_inj _ _ (v.1.trans eq.symm)⟩
  intro V v l
  exact le_antisymm p (v.landing.cancel.symm.trans_le (project_mono _ l))

/-- 实际 `lower` 保留稳定性，并让任意稳定实头在低名坐标获得首笔与唯一回读。 -/
theorem lowered_roundtrip (u : RealHead d) (h : stable d = true) :
    ∃! e, R5ZZoneBTRun.lower d = some e ∧ RealHead e ∧ stable e = true ∧ FiniteLeaves e ∧
      R5ZZoneBTRun.rename (R5Z.Cantor.Codec.forests.high (R5ZBTZone.atoms d)) e = some d ∧
      ∃! J, RootTop (decodeHead e) J ∧ Legal 1 (forest J.cols.tail) ∧
        ∀ E, UndoRoot J E ↔ E = decodeHead e := by
  obtain ⟨e,l,_,r,t,_,rev⟩ := R5ZStableBT.stable_run u (R5ZStableBT.stable_iff.mp h)
  have f := R5ZRenameBT.finite_low (R5ZRenameBT.lowered u.1 l)
  have a := R5ZStableBT.stable_iff.mpr t
  obtain ⟨J,⟨w,_,j⟩,_⟩ := roundtrip r a f
  exact ⟨e,⟨l,r,a,f,rev,J,⟨w,legal r a f w,j⟩,fun _ p => (first_apply r a f).unique p.1 w⟩,
    fun _ p => Option.some.inj (p.1.symm.trans l)⟩
end R5ZStableCrownBT
