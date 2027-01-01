import R5ZChainBillSurface

/-! 有叶串仍能保持高边的上限与末端只收底边。这里不要求末端所有祖先均不晚于高父。 -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace R5ZChainBill
open OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table R5ZChainArms R5ZChainNested
open R5Series hiding mv
open R5ZChain.HZY R5ZChainContinue
variable {A B : Table} {h g : Addr} {r t u i j a x n k : ℕ}

theorem carry_sources (o : Sources A) (size : A.n = x+1)
    (q : A.Peak x h a) (d : 4 ≤ a) (n : ℕ) : Sources (term q n) := by
  refine ⟨o.layer.copy q d _,(term_step q size d n).goes.ordered o.ord,?_,?_⟩
  · intro r i j g l p b
    obtain ⟨k,t,u,v,e,c,rfl,y,z⟩ := source_back q b
    obtain ⟨r',t',f,m,w⟩ := high_back o d (R5Series.tiles q n) e l c (take_bit.mp p).2
    obtain rfl := (pushMono a (k*(x-a))).injective (f.symm.trans m)
    subst r
    exact z.trans ((shiftMono a _).monotone (o.cap (unmoved d l) w y))
  · intro r i j t g l f p b
    obtain ⟨k,j',u,v,e,c,rfl,y,z⟩ := source_back q b
    obtain ⟨r',i',rfl,rfl,w⟩ := high_back o d (R5Series.tiles q n) e l c (take_bit.mp p).2
    have m := o.sink (unmoved d l) ((pushMono a (k*(x-a))).lt_iff_lt.mp f) w y
    rw [m,mv,map_left (by exact ⟨trivial,Nat.zero_le _,trivial⟩ : G.Valid) (show G.size ≤ a from by change 1 ≤ a;omega)] at z
    exact z.antisymm (minG b)

theorem start_sources : Sources (board (left 0)) := by
  have w : (board (left 0)).n = 9 := R5ZChain.HZY.size 0 0 (by decide)
  have q : (board (left 0)).Peak 8 (bare 4 0) 4 := Blocks.pk 0
  have d : (board (left 0)).take 8 = R5ZChainContinue.source := (term_zero q).symm.trans original
  have m : Sources ((board (left 0)).take 8) := by rw [d];exact root_sources
  have e {g i} (v : (board (left 0)) g i 8) : g = G ∨ i = 4 := by
    rcases (lvl 0 0 (by decide)).all v with f|⟨b,_,_,_⟩
    · exact .inl f
    exact .inr b
  have h {r t u} (l : 4 ≤ r) (p : (board (left 0)) (H r) t u) : u < 8 := by
    have f := Table.bound p
    by_contra! v
    obtain rfl : u = 8 := by omega
    rcases l.eq_or_lt with rfl|l
    · exact (bare_mono 4 (by decide : 0 < 1)).not_ge (q.high p).1
    exact (Addr.tip_left .sky l 0 1).not_ge (q.high p).1
  refine ⟨⟨?_,?_⟩,code_order _,?_,?_⟩
  · intro g i j y z b
    have l := Table.bound b
    rcases (by omega : j = 8 ∨ j < 8) with rfl|v
    · exact ⟨(e b).resolve_right (by omega),by decide⟩
    exact m.layer.cross y z (take_bit.mpr ⟨v,b⟩)
  · intro g i j y b
    have l := Table.bound b.bit
    rcases (by omega : j = 8 ∨ j < 8) with rfl|v
    · exact (q.high b.bit).1.trans (y.eq_or_lt.elim (fun a => by rw [← a];exact (bare_mono _ (by decide : 0 < 1)).le)
        (fun a => (Addr.tip_left .sky a 0 1).le))
    exact m.layer.all y (take_bit.mpr ⟨v,b.bit⟩)
  · intro r i j g y p b
    have l := Table.bound b
    rcases (by omega : j = 8 ∨ j < 8) with rfl|v
    · refine (q.high b).1.trans ?_
      rcases y.eq_or_lt with rfl|a
      · exact (bare_mono _ (by decide : 0 < 1)).le
      exact (Addr.tip_left .sky a 0 1).le
    exact m.cap y (take_bit.mpr ⟨h y p,p⟩) (take_bit.mpr ⟨v,b⟩)
  intro r t u i g y f p b
  have l := Table.bound b
  rcases (by omega : i = 8 ∨ i < 8) with rfl|v
  · have := Table.lt p;exact (e b).resolve_right (by omega)
  exact m.sink y f (take_bit.mpr ⟨h y p,p⟩) (take_bit.mpr ⟨v,b⟩)

theorem via (o : Sources A) (p : Reach 4 B A) : Sources B := by
  induction p with
  | refl => exact o
  | tail _ e ih =>
    apply ih
    cases e with
    | take =>
      exact ⟨o.layer.trim _,o.ord.take _,fun ⦃_ _ _ _⦄ l u b => o.cap l (take_bit.mp u).2 (take_bit.mp b).2,
        fun ⦃_ _ _ _ _⦄ l v u b => o.sink l v (take_bit.mp u).2 (take_bit.mp b).2⟩
    | copy w q l t b => rw [term_eq q t b];exact carry_sources o w q l _

theorem sources (p : Reach 4 A (Blocks.B 0 i)) : Sources A :=
  via (carry_sources start_sources (R5ZChain.HZY.size 0 0 (by decide)) (Blocks.pk 0) le_rfl i) p
end R5ZChainBill
