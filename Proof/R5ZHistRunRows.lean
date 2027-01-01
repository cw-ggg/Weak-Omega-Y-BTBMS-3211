import R5ZHistRunWrite
/-! 实列的排序、向前父号和成形性同时沿整列读写。 -/
set_option autoImplicit false
namespace R5Z.HistRun
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5Z.PhysBT R5Z.History
variable {x z w d i : ℕ} {A B P R T : Stack} {a b c : Column} {D H V F : Forest}

def Fit (z : ℕ) (F : Forest) := Formed F ∧ Rows z F

structure Line (z : ℕ) (c : Column) : Prop where
  live : c ≠ []
  ear : Earlier z c
  ord : Noninc (tokens (priceRow z c))
  inner : ∀ e ∈ c, Fit (z+1) e.2

theorem fit_empty (z : ℕ) : Fit z Tree.empty := ⟨Protect.empty_formed,fun _ _ _ v => (empty_no_place v).elim⟩

theorem read_fit (f : Fit z (forest R)) (e : R = P ++ c::T) : Line (z+P.length) c := by
  subst R
  obtain ⟨form,v⟩ := f
  cases form with
  | node ne y =>
    have u := v _ _ _ (here _ P c T)
    have m : c ∈ P ++ c::T := by simp
    refine ⟨ne _ m,u.1,u.2,?_⟩
    rintro ⟨p,G⟩ w
    refine ⟨y _ m _ w,?_⟩
    intro B a H k
    have b := v _ _ _ (inside T w k)
    rw [show z+(P ++ [c] ++ B).length = z+P.length+1+B.length by simp;omega] at b
    exact b

theorem make_fit (u : ∀ P c T, R = P ++ c::T → Line (z+P.length) c) : Fit z (forest R) := by
  refine ⟨.node ?_ ?_,?_⟩
  · intro c m;obtain ⟨P,T,e⟩ := List.mem_iff_append.mp m;exact (u _ _ _ e).live
  · intro c m b n;obtain ⟨P,T,e⟩ := List.mem_iff_append.mp m;exact ((u _ _ _ e).inner _ n).1
  intro B a H k
  rcases k.cases' with ⟨T,e,_⟩|⟨P,c,T,p,G,U,e,h,v,rfl⟩
  · exact ⟨(u _ _ _ e).ear,(u _ _ _ e).ord⟩
  rw [show z+(P ++ [c] ++ U).length = z+P.length+1+U.length by simp;omega]
  exact ((u _ _ _ e).inner _ h).2 _ _ _ v

theorem fit_cons : Fit z (forest (c::R)) ↔ Line z c ∧ Fit (z+1) (forest R) := by
  constructor
  · intro u
    refine ⟨read_fit (P := []) u rfl,make_fit ?_⟩
    intro P a T e
    have f := read_fit (P := c::P) u (by rw [e];rfl)
    rw [show z+(c::P).length = z+1+P.length by simp;omega] at f
    exact f
  rintro ⟨v,t⟩
  apply make_fit
  intro P a T e
  cases P with
  | nil => obtain ⟨rfl,_⟩ := List.cons.inj e;exact v
  | cons b P =>
    rw [show z+(b::P).length = z+1+P.length by simp;omega]
    exact read_fit t (List.cons.inj e).2

theorem fit_append : Fit z (forest (P ++ R)) ↔ Fit z (forest P) ∧ Fit (z+P.length) (forest R) := by
  induction P generalizing z with
  | nil => exact ⟨fun h => ⟨fit_empty _,h⟩,And.right⟩
  | cons b P ih =>
    rw [List.cons_append,fit_cons,ih,fit_cons,and_assoc,show z+(b::P).length=z+1+P.length by simp;omega]

theorem sorted_shift (w d : ℕ) (r : Row Key) :
    Noninc (tokens (moved w d r)) ↔ Noninc (tokens r) := by
  induction r with
  | nil => exact Iff.rfl
  | cons a r ih =>
    simp only [Noninc,moved,List.map_cons,tokens_cons,List.pairwise_cons] at ih ⊢
    rw [ih]
    apply and_congr_left'
    simp only [tokens,List.forall_mem_map]
    apply forall_congr'
    intro y
    apply forall_congr'
    intro _
    rw [← not_lt,← not_lt]
    simp only [Prod.Lex.lt_iff,ofLex_toLex,stepSlot,
      (ker_shiftVal_strictMono w d).lt_iff_lt,(ker_shiftVal_strictMono w d).injective.eq_iff,(kappa_strictMono w d 1).lt_iff_lt]

theorem line_shift (l : w ≤ z) (h : ∀ e ∈ c, Fit (z+1+d) (shift w d e.2) ↔ Fit (z+1) e.2) :
    Line (z+d) (move w d c) ↔ Line z c := by
  have q : priceRow (z+d) (move w d c) = moved w d (priceRow z c) := moved_inner d l _
  have u : Earlier (z+d) (move w d c) ↔ Earlier z c := by
    simp only [Earlier,move,mapCol_eq_map,List.forall_mem_map,shiftVal]
    apply forall_congr'
    intro y
    apply forall_congr'
    intro _
    split <;> omega
  constructor
  · rintro ⟨m,e,n,r⟩
    rw [q,sorted_shift] at n
    refine ⟨by simpa [move,mapCol_eq_map] using m,u.mp e,n,?_⟩
    intro a y
    apply (h _ y).mp
    rw [show z+1+d=z+d+1 by omega]
    exact r (shiftVal w d a.1,shift w d a.2) (by rw [move,mapCol_eq_map];exact List.mem_map.mpr ⟨_,y,rfl⟩)
  rintro ⟨m,e,n,r⟩
  refine ⟨by simpa [move,mapCol_eq_map] using m,u.mpr e,by rw [q,sorted_shift];exact n,?_⟩
  intro a y
  rw [move,mapCol_eq_map] at y
  obtain ⟨v,k,rfl⟩ := List.mem_map.mp y
  rw [show z+d+1=z+1+d by omega];exact (h _ k).mpr (r _ k)

theorem fit_shift (l : w ≤ z) : Fit (z+d) (shift w d D) ↔ Fit z D := by
  induction n : sizeOf D using Nat.strongRecOn generalizing z D with
  | ind m ih =>
    cases D with
    | node R =>
      have small {P : Stack} {c : Column} {T : Stack} (e : R = P ++ c::T) :
          Line (z+P.length+d) (move w d c) ↔ Line (z+P.length) c := by
        apply line_shift (by omega)
        intro a u
        have k := List.sizeOf_lt_of_mem (show c ∈ R by rw [e];simp)
        have h := List.sizeOf_lt_of_mem u
        have t : sizeOf a.2 < m := by
          cases a;rw [Tree.node.sizeOf_spec] at n;rw [Prod.mk.sizeOf_spec] at h;simp;omega
        exact ih _ t (by omega) rfl
      change Fit _ (shift _ _ (forest R)) ↔ _
      rw [Phys.shift_cols]
      constructor
      · intro h
        refine make_fit ?_
        intro P c T e
        have f := read_fit (P := P.map (move w d)) h (by rw [e,List.map_append,List.map_cons])
        rw [List.length_map,show z+d+P.length=z+P.length+d by omega] at f
        exact (small e).mp f
      intro h
      apply make_fit
      intro P c T e
      obtain ⟨Q,b,U,k,rfl,rfl,rfl⟩ := split_map e
      rw [List.length_map,show z+d+Q.length=z+Q.length+d by omega]
      exact (small k).mpr (read_fit h k)

end R5Z.HistRun
