import R5ExpFamily

/-! 相邻高位种子的后段具有完全相同的内部地址。 -/
set_option autoImplicit false
set_option maxHeartbeats 1050000
namespace R5Global.Exponents
open R5Series OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table
open R5Series.Figure.Affine (align)
open R5Global.Level (Slice slice J)
open OmegaY.Expansion.Dynamics (GeneratedExpr)
open Ordinal
open scoped Ordinal
noncomputable section
variable {A B : Table} {K x a : ℕ} {h : Addr} {s t : GeneratedExpr}

structure Twins (K : ℕ) (A B : Table) : Prop where
  one : Slice K A
  two : Slice (K+1) B
  size : A.n = B.n
  same : ∀ ⦃g i j⦄, 2 ≤ i → (A g i j ↔ B g i j)

namespace Twins

theorem move {i : ℕ} (l : 2 ≤ i) : mv 2 2 i = i := by unfold mv;split <;> omega

theorem addr (u : Slice K A) {i j : ℕ} (l : 2 ≤ i) (v : A h i j) : h.map (mv 2 2) = h := by
  refine Eq.trans ?_ (Addr.map_id h)
  exact (u.cross (by decide : 0 < 2)).mapEq (by intros;rfl) (fun _ t => move t) l v

theorem up (v : Twins K A B) : Maps 2 2 A B A.n := by
  intro g i j a _ t;rw [addr v.one a t,move a,move (a.trans (lt t).le)];exact (v.same a).mp t

theorem back (v : Twins K A B) : Maps 2 2 B A B.n := by
  intro g i j a _ t;rw [addr v.two a t,move a,move (a.trans (lt t).le)];exact (v.same a).mpr t

theorem rank (v : Twins K A B) : wt 2 A = wt 2 B :=
  shifted (v.one.cross (by decide)) (v.two.cross (by decide)) (by rw [v.size]) v.up v.back

theorem take (v : Twins K A B) (l : 2 ≤ x) : Twins K (A.take x) (B.take x) := by
  refine ⟨Shift.cut v.one l,Shift.cut v.two l,by rw [take_n,take_n,v.size],?_⟩
  intro g i j s;rw [take_bit,take_bit,v.same s]

theorem match_peak (v : Twins K A B) (w : A.n = x+1) (p : A.Peak x h a) (l : 2 ≤ a) :
    B.Peak x h a := by
  obtain ⟨q,_⟩ := align (v.one.cross (by decide)) (v.two.cross (by decide))
    (by rw [v.size]) w v.up v.back p l
  rw [addr v.one l p.bit,move l,move (l.trans p.left.le)] at q;exact q

theorem iff_maps (u : Slice K A) (v : Slice (K+1) B) (c : Maps 2 2 A B A.n) (e : Maps 2 2 B A B.n) {g i j} (l : 2 ≤ i) :
    A g i j ↔ B g i j := by
  constructor
  · intro t;have z := c l (bound t) t;rw [addr u l t,move l,move (l.trans (lt t).le)] at z;exact z
  intro t;have z := e l (bound t) t;rw [addr v l t,move l,move (l.trans (lt t).le)] at z;exact z

theorem moved (v : Slice K A) (l : 2 ≤ a) (p : A.Peak x h a) : A.Peak (mv 2 2 x) (h.map (mv 2 2)) (mv 2 2 a) := by
  rw [addr v l p.bit,move l,move (l.trans p.left.le)];exact p

theorem copy (v : Twins K A B) (w : A.n = x+1) (p : A.Peak x h a) (l : 2 ≤ a) (n : ℕ) :
    Twins K (term p n) (term (v.match_peak w p l) n) := by
  let q := v.match_peak w p l
  refine ⟨Shift.term_slice v.one w p l n,Shift.term_slice v.two (v.size.symm.trans w) q l n,
    by rw [term_n,term_n],?_⟩
  have u := Maps.child (v.one.cross (by decide)) v.up p l (moved v.two l q) n
  have t := Maps.child (v.two.cross (by decide)) v.back q l (moved v.one l p) n
  rw [(Free.unique q (moved v.two l q) (move (l.trans p.left.le))).2] at u
  rw [(Free.unique p (moved v.one l p) (move (l.trans p.left.le))).2] at t
  exact fun ⦃_ _ _⦄ h => iff_maps (Shift.term_slice v.one w p l n)
    (Shift.term_slice v.two (v.size.symm.trans w) q l n) u t h

theorem reduce (u : Slice K A) (w : A.n = x+1) (p : A.Peak x h a) (l : 2 ≤ a) : Slice K p.down :=
  ⟨Power.real_down u.real w p,by rw [Power.pre p (l.trans p.left.le),u.base],Power.down u.attached p l⟩

theorem down (v : Twins K A B) (w : A.n = x+1) (p : A.Peak x h a) (l : 2 ≤ a) :
    Twins K p.down (v.match_peak w p l).down := by
  let q := v.match_peak w p l
  refine ⟨reduce v.one w p l,reduce v.two (v.size.symm.trans w) q l,
    by rw [Peak.down_n,Peak.down_n],?_⟩
  have u := Maps.correspond (v.one.cross (by decide)) v.up p l (moved v.two l q)
  have t := Maps.correspond (v.two.cross (by decide)) v.back q l (moved v.one l p)
  rw [(Free.unique q (moved v.two l q) (move (l.trans p.left.le))).1,← p.down_n] at u
  rw [(Free.unique p (moved v.one l p) (move (l.trans p.left.le))).1,← q.down_n] at t
  exact fun ⦃_ _ _⦄ h => iff_maps (reduce v.one w p l)
    (reduce v.two (v.size.symm.trans w) q l) u t h

theorem descend (s : Twins K A B) {o : Ordinal.{0}} (l : o ≤ wt 2 A) :
    ∃ D E, Twins K D E ∧ wt 2 D = o := by
  induction A using (wf 2).induction generalizing B with
  | h A ih =>
    rcases l.eq_or_lt with e|l
    · exact ⟨A,B,s,e.symm⟩
    obtain ⟨T,e,k⟩ : ∃ T, Edge 2 T A ∧ o ≤ wt 2 T := by
      by_contra! bad;exact l.not_ge (wt_le bad)
    have t : ∃ D, Twins K T D := by
      cases e with
      | take w l => exact ⟨_,s.take l⟩
      | copy w p l a b => rw [term_eq p a b];exact ⟨_,s.copy w p l _⟩
    obtain ⟨_,a⟩ := t
    exact ih _ e a k

theorem peak0 (u : Slice K A) (w : A.n = x+1) (l : 2 ≤ x)
    (b : ∀ {g i}, 2 ≤ i → ¬ A g i x) : A.Peak x G 0 := by
  refine ⟨(u.attached le_rfl (by decide) l (by omega)).mpr ⟨rfl,rfl⟩,?_⟩
  intro h i t
  rcases lt_or_ge i 2 with o|o
  · obtain ⟨rfl,rfl⟩ := (u.attached (Nat.zero_le _) o l (bound t)).mp t
    exact ⟨le_rfl,fun _ => le_rfl⟩
  exact (b o t).elim
theorem words (v : Twins K (board s) (board t)) : t.val.val.drop 2 = s.val.val.drop 2 := by
  induction s using (InvImage.wf board Table.wellFounded.transGen).induction generalizing t with
  | h s ih =>
    have y := v.size
    rcases le_or_gt (board s).n 2 with a|a
    · rw [board,code_n,board,code_n,OmegaY.Normalization.Scale.len,OmegaY.Normalization.Scale.len] at y;rw [board,code_n,OmegaY.Normalization.Scale.len] at a
      rw [List.drop_eq_nil_of_le (by omega : t.val.val.length ≤ 2),List.drop_eq_nil_of_le a]
    obtain ⟨x,w⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : (board s).n ≠ 0)
    have l : 2 ≤ x := by omega
    have c : (board t).n = x + 1 := by omega
    have m : 2 ≤ (s.val.val.take x).length := by rw [List.length_take];rw [board,code_n,OmegaY.Normalization.Scale.len] at w;omega
    have n : 2 ≤ (t.val.val.take (x)).length := by
      rw [List.length_take];rw [board,code_n,OmegaY.Normalization.Scale.len] at c;omega
    rcases active_or (board s) 2 x with b|⟨g,i,r,f⟩
    · have p := peak0 v.one w l b
      have q := peak0 v.two c l (fun a t => b a ((v.same a).mpr t))
      let s0 : GeneratedExpr := ⟨_,s.property.take x⟩
      let t0 : GeneratedExpr := ⟨_,t.property.take (x)⟩
      have e : board s0 = (board s).take x := code_take _ _
      have u : board t0 = (board t).take (x) := code_take _ _
      have k := v.take l
      rw [← e,← u] at k
      have z := ih s0 (show Table.Desc (board s0) (board s) by rw [e];exact desc_take (by omega)) k
      rw [Shift.raw_two w p,Shift.raw_two c q,List.drop_append_of_le_length n,List.drop_append_of_le_length m]
      exact congrArg (· ++ [2]) z
    obtain ⟨h,a,p⟩ := (split_last (board s) x).resolve_left fun u => u f
    let l0 := (v.one.cross (by decide : 0 < 1)).active p r f
    let q := v.match_peak w p l0
    have u := v.down w p l0
    obtain ⟨s',e⟩ := u.one.real
    obtain ⟨t',k⟩ := u.two.real
    have h1 := p.desc w
    rw [← e,← k] at u
    rw [← e] at h1
    have z := ih s' h1 u
    obtain ⟨s0,j,h0,b0,r0⟩ := last_peak ((code_n s.val).symm.trans w) p
    obtain ⟨t0,i,h2,b2,r2⟩ := last_peak ((code_n t.val).symm.trans c) q
    obtain rfl : s0 = s'.val := code_injective (h0.symm.trans e.symm)
    obtain rfl : t0 = t'.val := code_injective (h2.symm.trans k.symm)
    rw [b0,b2,List.drop_append_of_le_length n,List.drop_append_of_le_length m] at z
    have eq : i = j := by have y := congrArg List.getLast? z;simpa using y
    subst i
    rw [r0,r2,List.drop_append_of_le_length n,List.drop_append_of_le_length m,List.append_cancel_right z]

end Twins
end
end R5Global.Exponents
