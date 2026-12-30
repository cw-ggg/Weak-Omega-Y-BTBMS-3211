import R5SeriesFigureArchOrder

/-! 达到一个可重复的指标后，仍能使用该指标及任意更低的正指标。 -/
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
variable {t0 c : Data}

def Stack (K : ℕ) (s q : Data) := ∀ n, Holds K (iterate s q n) q

theorem shift (s q : Data) (n : ℕ) : iterate (roof s q) q n = iterate s q (n+1) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate_succ,ih,iterate_succ s q (n+1)]

theorem Loop.stack (b : Loop K s q t0) : Stack K s q := b.all

theorem Stack.head (d0 : Stack K s q) : Holds K s q := d0 0

theorem Stack.tail (d0 : Stack K s q) : Stack K (roof s q) q := fun n => by rw [shift];exact d0 _

theorem Holds.less (d0 : Holds K s q) (m : Short K p) (l : p.2 < q.2) : Stack K s p := by
  have b0 := (succ (d0.down m.bump (bump_le m d0.cap l)) m).stack
  intro n;cases n with
  | zero => exact d0.down m l.le
  | succ n => rw [← shift];exact b0 n

theorem Stack.lower (d0 : Stack K s q) (m : Short K p) (l : p.2 ≤ q.2) : Stack K s p := by
  rcases l.eq_or_lt with e|e
  · have k : p = q := Prod.ext ((m.1.equal d0.head.cap.1).mpr e) e;rw [k];exact d0
  exact d0.head.less m e

theorem Stack.order (d0 : Stack K s q) : StrictMono (fun n => (iterate s q n).2) :=
  strictMono_nat_of_lt_succ fun n => Arch.lower (d0 n)


theorem prefix_peak (m : Short K q) (l : (roof s q).1 <+: t0.1) : t0.1 < (peak s).1 := by
  obtain ⟨d,e⟩ := l
  have k := (Zero.lower m).1
  have h : q.1.drop 2 = 2 :: q.1.drop (2+1) := by
    have v0 := (Zero.lower m).2.1;rw [Affine.num,List.getElem?_eq_getElem k,Option.getD_some] at v0
    rw [List.drop_eq_getElem_cons k,v0]
  rw [← e,roof,four,List.append_assoc,List.append_assoc,peak,h,List.map_cons]
  exact (List.lt_iff_lex_lt _ _).mpr (List.Lex.append_left _ (.cons (.rel (by decide : 5 < 6))) _)

theorem iter_pre (s q : Data) (n : ℕ) : s.1 <+: (iterate s q n).1 := by
  induction n with
  | zero => exact List.prefix_rfl
  | succ n ih =>
    rw [iterate_succ,roof,four,List.append_assoc]
    exact ih.trans (List.prefix_append _ _)

theorem Stack.above (d0 : Stack K s q) (n : ℕ) : (iterate s q n).1 < (peak s).1 := by
  cases n with
  | zero =>
    change s.1 < s.1 ++ [4,6]
    exact (List.lt_iff_lex_lt _ _).mpr (by simpa only [List.append_nil] using
      (List.Lex.append_left (fun a b : ℕ => a < b) (t₁:=[]) (t₂:=[4,6]) .nil s.1))
  | succ n => rw [← shift];exact prefix_peak d0.head.cap (iter_pre _ _ _)

theorem Holds.jump (m : Holds K s (unit K)) : Cycle.Jump K s := by
  obtain ⟨v,z,y,x,u,b,w,t,rfl,e,f⟩ := m
  obtain ⟨q,g,h⟩ := unit_value K
  have d : b = q := Subtype.ext (Subtype.ext ((congrArg Prod.snd e).symm.trans g))
  have d0 : R b = 1 := by rw [d,h]
  obtain ⟨o,p0⟩ := Cycle.one f.after ⟨⟨_,rfl⟩,f.level.base,f.level.attached⟩ f.front (f.rank.trans d0)
  have h0 : (code t).columns = (code x).columns ++ [R5PointAnchor.bare ((code z).columns.length+1)] := by
    rw [f.out,Cycle.ordinary_one d0,Socket.out_cols,Socket.run,TBMS.Native.one,TBMS.Native.Expr.columns,
      TBMS.Native.Expr.columns,List.nil_append,List.map_cons,List.map_nil,Socket.port_nil]
  exact ⟨_,_,_,_,_,_,rfl,⟨f.step,f.trace,_,_,o,p0,h0⟩,o,p0,h0⟩

theorem Holds.first (d0 : Holds K s q) : Cycle.Jump K s :=
  (d0.down (short_unit _) (unit_le d0.cap)).jump

theorem far_stack (g : Mark K j r p s) (h : High K s) (m : Short K q) (l : q.2 < (peak s).2) : Stack K s q := by
  obtain ⟨_,f,_,u0,_⟩ := h.above g (.inr m.1) l
  exact f.less m u0

end R5Series.Figure.Gate.Arch
