import R5ZFrontCallEntryScan
import R5ZFrontBTReturn

/-! 从普通侧原表在双裸列处的实际付款，沿首次早父截取，传给压名实头。 -/
set_option autoImplicit false
set_option maxHeartbeats 3600000
namespace R5ZFrontCallEntry.BT
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5ZFan R5ZSupportBT
open R5ZFrontBTGate R5ZFrontBTReturn
open R5ZStableBT (decodeHead)
open R5Z.Cantor R5Z.Cantor.Queries R5Z.Cantor.Queries.LiftRun
open R5ZHeadWF (bFace)
variable {H f X Y : Forest} {r : ℕ} {xs ys : List Column}

/-- 出口处写末双裸只会增大压名表。此方向不消耗 Big。 -/
theorem switch_lt (s : Switch H r xs ys) : board ys < board xs := by
  induction s with
  | hit => exact List.Lex.rel (List.Lex.cons List.Lex.nil)
  | keep _ _ ih => exact List.Lex.cons ih
  | skip _ _ _ _ ih =>
    rw [gap,gap,← List.cons_append,← List.cons_append,R5ZRaisedBT.cancel]
    exact ih
  | @inner r p X Y P Q ds _ ih =>
    have a : Y < X := by rwa [← board_lt,R5ZPaste.node_cols,R5ZPaste.node_cols] at ih
    apply List.Lex.rel
    rw [tokens,tokens,List.map_append,List.map_append]
    have g : toLex (p,Y) < toLex (p,X) := Prod.Lex.lt_iff.mpr (.inr ⟨rfl,a⟩)
    exact List.Lex.append_left _ (List.Lex.rel g) _

theorem below (s : Shape H) (g : Tagged Codec.forests (R5ZZoneBTRun.supportLeaves H))
    (p : R5ZZoneBTRun.RealHead f) (a : Reading H f Y) (l : Y < tail (decodeHead H)) : f < H := by
  cases a with
  | plain =>
    have k : primary f < decodeHead H := rooted_lt.mpr l
    have u := (original s).2.2
    have e : lift (decodeHead H) = H :=
      (R5ZStableBT.lift_same (y:=decodeHead H) (by rw [u];exact R5ZStableBT.stable_iff.mp s.literal)).trans u
    exact lt_of_not_ge fun b => k.not_ge (R5ZBTAdmit.primary_high p.1.1 rfl (e.trans_le b))
  | @raised n y h a =>
    apply (R5ZFrontBTGate.compare a s ((width_iff g).mp h)).mpr
    exact a.start.trans_lt (rooted_lt.mpr l)

theorem paid_lt (v : bFace.Fin H) (t : bRun.stable H = true) {c : ColAddr} {u p : ℕ}
    (a : Paid (decodeHead H) c u p) : outlet (decodeHead H) c < tail (decodeHead H) := by
  have s := of_real v.1 t
  have n := (real_iff s v.2).mp v.1
  have y := R5ZRaisedBT.local_iff.mpr (R5ZPaste.check_iff.mpr n)
  exact a.bound ⟨s,y.1,fun i l b r _ => y.2.1 i l b r⟩ (fun i l b r _ => y.2.1 i l b r)

theorem exit (v : bFace.Fin H) (t : bRun.stable H = true) {c : ColAddr} {u p : ℕ}
    (a : Paid (decodeHead H) c u p) (e : R5ZFrontBTReturn.Source H f X) (g : Before X (outlet (decodeHead H) c))
    (r : R5ZZoneBTRun.RealHead f) : f < H := by
  obtain ⟨Y,k,q⟩ := e
  have l := g.le.trans_lt (paid_lt v t a)
  apply below (of_real v.1 t) v.2 r k
  rcases q with rfl|i
  · exact l
  have m := switch_lt i
  rw [← board_lt,R5ZPaste.node_cols,R5ZPaste.node_cols] at m
  exact m.trans l

/-- 真前缀、直接供给的升层读物，以及允许截至首次早父的共同册反装。 -/
inductive Origin (H : Forest) : Forest → Prop where
  | cut {f : Forest} : R5ZTipDescent.Cut f.cols H.cols → Origin H f
  | lifted {f y x : Forest} {c : ColAddr} {u p n : ℕ} : Paid (decodeHead H) c u p →
      R5ZFrontBTGate.width H ≤ n → R5ZRaisedBT.Raised (table n f) f y →
      R5ZBTZone.bare 1 ∉ f.cols.tail → R5ZZoneBTRun.pair 1 ∉ f.cols.tail →
      (x = tail y ∨ Switch H 1 x.cols (tail y).cols) → Before x (outlet (decodeHead H) c) → Origin H f
  | material {f x : Forest} {c : ColAddr} {u p : ℕ} : Paid (decodeHead H) c u p →
      Image bRun bFace B Supplied f → R5ZFrontBTReturn.Source H f x → Before x (outlet (decodeHead H) c) →
      Origin H f

theorem descend (v : bFace.Fin H) (t : bRun.stable H = true) (o : Origin H f) : bFace.real f ∧ f < H := by
  cases o with
  | cut i => exact R5ZTipDescent.prefixB v.1 i
  | lifted a h b l k q g =>
    have r : R5ZZoneBTRun.RealHead f := ⟨b.block,l,k⟩
    exact ⟨r,exit v t a ⟨_,.raised h b,q⟩ g r⟩
  | material a j e g => exact ⟨j.real rulesB,exit v t a e g (j.real rulesB)⟩
end R5ZFrontCallEntry.BT
