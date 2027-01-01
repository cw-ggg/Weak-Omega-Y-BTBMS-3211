import R5ZFirstTurn
import R5ZOYTrace
/-! §10.5 首次失败的实际逐行付款。仅在本父取得同一自由位时比较早父。 -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace R5Z.Failure
open OmegaY.Normalization.Scale Table
open OneY.Normalization (push)
variable {A B : Table} {H g h : Addr} {q r i j d f m : ℕ}

/-- `x` 列在 `i` 的实格最大要求。 -/
structure SlotMax (A : Table) (x i : ℕ) (g : Addr) : Prop where
  bit : A g i x
  high : ∀ ⦃h⦄, A h i x → h ≤ g

theorem slotMax {x : ℕ} (h : A.BelowCol i x) : ∃ g, SlotMax A x i g := by
  obtain ⟨g,b,e⟩ := Table.slot_max h
  exact ⟨g,b,fun ⦃_⦄ => e _⟩

theorem SlotMax.same {x : ℕ} (v : SlotMax A x i g) (w : SlotMax B x i g)
    (e : A.Same B x) : SameDemand A B i x := by
  have l := Table.lt v.bit
  exact fun _ => ⟨fun t => Table.lower w.bit ((e.loc l).mp (Table.loc t)) (v.high t),
    fun t => Table.lower v.bit ((e.loc l).mpr (Table.loc t)) (w.high t)⟩

theorem Ceiling.next (c : Ceiling A q r H) (s : SlotMax A (r+1) r g)
    (l : H.tip r 0 ≤ g) (v : g < H) : Ceiling A q (r+1) H := by
  intro i k u y
  rcases Nat.lt_succ_iff.mp (Table.lt y) |>.eq_or_lt with rfl|t
  · exact (s.high y).trans_lt v
  exact c u ((c.freeze s.bit l u t _).mp y)

theorem Ceiling.high (c : Ceiling A q r H) (e : A g i r) (l : H ≤ g) : i < q :=
  lt_of_not_ge fun z => (c z e).not_ge l

namespace Forecast
variable (w : Forecast A B q d j)
include w

theorem shift (u : q ≤ r) (z : r < j) (s : SlotMax A (r+1) r g) :
    SlotMax B (r+1+d) (r+d) (g.map (push q d)) := by
  have b := w.matchAll
  have t : r+1 < j+1 := by omega
  have v := u.trans (Nat.le_succ _)
  rw [← push_right u (d:=d),← push_right v (d:=d)]
  refine ⟨b.carry t s.bit,?_⟩
  intro h e
  obtain ⟨_,_,a,k⟩ := b.back t (Nat.lt_succ_self _) (.last b.strict r) e
  exact k.trans ((Addr.strict b.strict).monotone (s.high a))

theorem slot_cases (u : q ≤ r) (t : r < j) (s : SlotMax A (r+1) r g) :
    (r+1 = j ∧ ∃ h, SlotMax A (r+1+d) (r+d) h ∧ g.map (push q d) < h) ∨
    SlotMax A (r+1+d) (r+d) (g.map (push q d)) := by
  have b := w.next t u s.bit
  obtain ⟨h,v⟩ := slotMax (show A.BelowCol (r+d) (r+1+d) from ⟨_,b⟩)
  rcases (v.high b).eq_or_lt with e|e
  · exact .inr (e.symm ▸ v)
  have y : ¬ r+1 < j := fun l => e.not_ge
    ((w.shift u t s).high ((w.pre (by omega : r+1+d < j+d)).mpr v.bit))
  exact .inl ⟨by omega,h,v,e⟩

theorem high_dom (u : q ≤ r) (t : r < j) (e : A g r (r+1)) (l : H.tip r 0 ≤ g)
    (frozen : ∀ i, q ≤ i → i < r+1+d → SameDemand B A i (r+1+d)) :
    Dom (OY.screen (H ≤ ·) (col A (r+1))) (OY.screen (H ≤ ·) (col A (r+1+d))) q := by
  rintro i h a ⟨k,p⟩ n
  obtain ⟨x,y,b,c,s,v⟩ := w.early_dom u t frozen a p (fun h => n ⟨k,h⟩)
  exact ⟨x,y,b,c,⟨le_of_not_gt (fun z => v (w.below_fixed u t e l c s z)),s⟩,fun r => v r.2⟩

theorem high_strict (u : q ≤ r) (t : r < j) (e : A g r (r+1)) (l : H.tip r 0 ≤ g)
    (frozen : ∀ i, q ≤ i → i < r+1+d → SameDemand B A i (r+1+d))
    (c : Ceiling A q (r+1) H) (c' : Ceiling A q (r+1+d) H) :
    ∃ X Y, OY.Trace (col A (r+1)) (r+1) (H ≤ ·) X ∧
      OY.Trace (col A (r+1+d)) (r+1+d) (H ≤ ·) Y ∧
      (r+1 < j ∧ X = Y ∨ r+1 = j ∧ X < Y) := by
  obtain ⟨X,p⟩ := OY.trace_exists (A.fits (r+1)) (H ≤ ·) q
  obtain ⟨Y,v⟩ := OY.trace_exists (A.fits (r+1+d)) (H ≤ ·) q
  refine ⟨X,Y,p.widen (by omega) (fun ⦃_ _⦄ h b => c.high b h),
    v.widen (by omega) (fun ⦃_ _⦄ h b => c'.high b h),?_⟩
  have le := (OY.trace_order (A.fits _) (A.fits _) p v).mp (w.high_dom u t e l frozen)
  have rev := OY.trace_order (A.fits _) (A.fits _) v p
  rcases w.two_cases u t e l frozen with ⟨b,a⟩|⟨b,i,h,x,y,z,n,k⟩
  · left; refine ⟨b,le_antisymm le (rev.mp ?_)⟩
    rintro _ _ j ⟨m,o⟩ f
    exact (f ⟨m,(a j).mpr o⟩).elim
  right; refine ⟨b,lt_of_not_ge fun m => ?_⟩
  obtain ⟨i',g,t',y',s',n'⟩ := rev.mpr m x ⟨y,z⟩ (fun a => n a.2)
  exact n' ⟨s'.1,(k i' t' y' g).mp s'.2⟩

theorem same_slot (u : q ≤ r) (t : r < j) (b : OY.Pays (col A r) H m)
    (ml : m < q) (a : Ceiling A q (q+d) H) (s : SlotMax A (r+1) r g)
    (l : H.tip r 0 ≤ g) (v : g < H) (s' : SlotMax A (r+1+d) (r+d) (g.map (push q d))) :
    Ceiling A q (r+1) H ∧ Ceiling A q (r+1+d) H ∧
      ∀ i, q ≤ i → i < r+1+d → SameDemand B A i (r+1+d) := by
  have e := early_map (d:=d) b.1 ml
  have y := (Addr.strict (pushMono q d)).monotone l
  rw [Addr.map_tip,e,push_right u] at y
  have k := ((Addr.strict (pushMono q d)) v).trans_eq e
  refine ⟨(ceiling_of_paid b ml).next s l v,?_,
    w.turn u t b ml a s.bit l (s'.same (w.shift u t s) (w.pre.restrict (by omega)).symm)⟩
  rw [show r+1+d = r+d+1 by omega] at s' ⊢
  exact (ceiling_of_paid (w.early_paid t u b ml a) ml).next s' y k

/-- 首笔若未直接升档，整个原生父字（非只截到 q 的前段）相等或严格增大。
    严格增大只能恰在 X 处；父字相等才可再读下一位。 -/
theorem real_trace (u : q ≤ r) (t : r < j) (b : OY.Pays (col A r) H m)
    (ml : m < q) (a : Ceiling A q (q+d) H) (s : SlotMax A (r+1) r g)
    (l : H.tip r 0 ≤ g) (v : g < H) :
    (r+1 = j ∧ ∃ h, SlotMax A (r+1+d) (r+d) h ∧ g.map (push q d) < h) ∨
    (SlotMax A (r+1+d) (r+d) (g.map (push q d)) ∧
      ∃ X Y, OY.Trace (col A (r+1)) (r+1) (H ≤ ·) X ∧
        OY.Trace (col A (r+1+d)) (r+1+d) (H ≤ ·) Y ∧
        (r+1 < j ∧ X = Y ∨ r+1 = j ∧ X < Y)) := by
  rcases w.slot_cases u t s with h|s'
  · exact .inl h
  obtain ⟨c,c',f⟩ := w.same_slot u t b ml a s l v s'
  exact .inr ⟨s',w.high_strict u t s.bit l f c c'⟩

end Forecast
end R5Z.Failure
