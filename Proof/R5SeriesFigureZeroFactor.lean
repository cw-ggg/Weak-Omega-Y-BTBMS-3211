import R5SeriesFigureZeroPrincipal

/-! 局部加法的直接拼接、精确拆分及双侧严格缩短。 -/
set_option autoImplicit false
set_option maxHeartbeats 1250000
namespace R5Series.Figure.Gate.Zero
open OmegaY.Normalization.Scale OmegaY.Normalization.Scale.Table
open OmegaY.Expansion.Dynamics (GeneratedExpr)
open R5WReselectReview (Cut)
open R5TriProbe (R)
open OmegaY.PTO (rho)
open Ordinal
open scoped Ordinal
variable {K i : ℕ} {u v w : GeneratedExpr} {z t x : Cut} {p q : Data}

def Fits (p q : Data) := Clean p.1 ∧ q.1 < p.1 ++ [3]
instance (p q : Data) : Decidable (Fits p q) := by unfold Fits;infer_instance

noncomputable section

theorem add_rank (a : Short K (raw v z)) (c : Clean v.val.val) (b : Short K (raw u t))
    (l : R t < R z * ω) : ∃ w x, add (raw v z) (raw u t) = raw w x ∧
      Short K (raw w x) ∧ R x = R z + R t := by
  obtain ⟨w,g,e,d⟩ := weak_add a c b.1 l
  obtain ⟨x,f,h⟩ := room a c l
  have m : R z < R z * ω := by
    simpa using (isNormal_mul_right a.1.info.1).strictMono one_lt_omega0
  have y := R5Global.Nested.upper ((Nest.rank_lt _ _).mpr a.2) (Ord.Vfixed (K+1) 1)
  refine ⟨w,x,Prod.ext e.symm f.symm,⟨⟨w,x,rfl,?_,?_⟩,?_⟩,h⟩
  · rw [h];exact a.1.info.1.trans_le (self_le_add_right _ _)
  · rw [← core,g.rank,d,h]
  exact (Nest.rank_lt _ _).mp (h.trans_lt ((R5Global.cap_principal _ a.1.info.1 m l).trans_le y))

theorem sum (a : Short K p) (b : Short K q) (l : Fits p q) : Short K (add p q) := by
  obtain ⟨⟨v,z,rfl,f⟩,h⟩ := a
  obtain ⟨⟨u,t,rfl,c⟩,d⟩ := b
  have a : Short K (raw v z) := ⟨⟨_,_,rfl,f⟩,h⟩
  have b : Short K (raw u t) := ⟨⟨_,_,rfl,c⟩,d⟩
  obtain ⟨_,_,e,k,_⟩ := add_rank a l.1 b ((below a l.1 b.1).mpr l.2)
  rw [e];exact k

theorem sizes (a : Short K p) (b : Short K q) :
    (add p q).1.length = p.1.length + (q.1.length - 2) ∧ width (add p q) = width p + width q ∧
      p.1.length < (add p q).1.length ∧ q.1.length < (add p q).1.length ∧
      width p < width (add p q) ∧ width q < width (add p q) := by
  have u := (lower a).1;have v := (lower b).1;have r := a.1.positive;have s := b.1.positive
  have e : (add p q).1.length = p.1.length + (q.1.length - 2) := by
    rw [add,List.length_append,List.length_drop]
  have f : width (add p q) = width p + width q := by
    rw [Nest.Floor.wide,Nest.Floor.wide,Nest.Floor.wide,add,R5Global.plus_cols]
  rw [e,f];exact ⟨rfl,rfl,by omega,by omega,by omega,by omega⟩

theorem sum_not_clean (a : Short K p) (b : Short K q) : ¬ Clean (add p q).1 := by
  intro c
  have d := (lower a).1
  have e := (sizes a b).2.2.1
  apply clear_iff.mp c _ d e
  rw [add,Affine.num,List.getElem?_append_right le_rfl,Nat.sub_self,List.getElem?_drop,Nat.add_zero]
  exact (lower b).2.1

theorem factor (a : Short K p) : ¬ Clean p.1 ↔ ∃ q s, Short K q ∧ Short K s ∧ Fits q s ∧ p = add q s := by
  refine ⟨fun e => ?_,?_⟩
  · obtain ⟨⟨v,z,rfl,d⟩,l⟩ := a
    have a : Short K (raw v z) := ⟨⟨_,_,rfl,d⟩,l⟩
    obtain ⟨u,t,b,c,m,n⟩ := cover a
    have h := m.lt_of_ne (by
      intro r
      obtain rfl := Anchor.eq_rank r
      have f : u.val.val = v.val.val := (b.1.equal a.1).mpr rfl
      exact e (by rw [f] at c;exact c))
    obtain ⟨w,x,f,r,k,_⟩ := interval b c a h n
    obtain ⟨y,s,g,v',q⟩ := add_rank b c f (r.trans n)
    obtain rfl := Anchor.eq_rank (q.trans k.symm)
    refine ⟨_,_,b,f,⟨c,(below b c f.1).mp (r.trans n)⟩,?_⟩
    rw [g];exact Prod.ext ((a.1.equal v'.1).mpr rfl) rfl
  rintro ⟨_,_,b,c,_,rfl⟩;exact sum_not_clean b c

end
end R5Series.Figure.Gate.Zero
