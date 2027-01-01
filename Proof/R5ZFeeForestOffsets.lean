import R5ZFeeForestSorted
/-! 把原来的第 i 份检查落到真正的半开区间。相同前缀给出相同的物理偏移。 -/
set_option autoImplicit false
set_option maxHeartbeats 2300000
namespace R5Z.Fee.Pieces.Forest
open Classical OY OmegaY.Normalization.Scale Table Failure Failure.FeeStar Outer
open OneY.Normalization (push)
noncomputable section
variable {A : Table} {u v m f q d r n i j x y k w z : ℕ} {h : Addr}
    {V : List Word} {s : Symbol} {X : Word}

def width (V : List Word) := (V.map (fun a => 1+a.length)).sum

theorem width_move (q d : ℕ) (V : List Word) : width (V.map (moveWord q d)) = width V := by
  simp [width,List.map_map,Function.comp_def,moveWord]

theorem actual_range (o : A.Ordered) (e : after A f = splice s V X) (p : Spread s V X)
    (a : i < V.length) : ∃ u v, (ranges (f+1) V)[i]'(by rw [ranges_size];exact a) = (u,v) ∧
    u = f+1 + width (V.take i) ∧ V[i] = rows A (u+1) v := by
  induction V generalizing f i with
  | nil => simp at a
  | cons T V ih =>
    obtain ⟨r,b⟩ := spread_range o e p
    cases i with
    | zero =>
      refine ⟨f+1,f+1+1+T.length,rfl,rfl,?_⟩
      have l := r.nonempty
      have y := r.bound
      have k := rows_take l y
      rw [Nat.add_sub_cancel_left] at k
      rw [splice_cons,after_cons (by omega : f+1 < A.n)] at e
      rw [(List.cons.inj e).2,List.take_left] at k
      exact k
    | succ i =>
      obtain ⟨u,v,c,t,z⟩ := ih b p.drop (Nat.succ_lt_succ_iff.mp a)
      refine ⟨u,v,?_,?_,z⟩
      · rw [Nat.add_right_comm (f+1) T.length 1] at c
        exact c
      rw [t,List.take_succ_cons,width,width,List.map_cons,List.sum_cons];omega

def words (A : Table) (f m : ℕ) (h : Addr) (q d : ℕ) := (mirrors A f m h).map (moveWord q d)

theorem words_zero (A : Table) (f m : ℕ) (h : Addr) (q : ℕ) : words A f m h q 0 = mirrors A f m h := by
  have eq : push q 0 = id := by funext i;simp [push]
  have c (h : Addr) : h.map id = h := by
    induction h with
    | sky => rfl
    | tip P i d ih => rw [Addr.map_tip,ih];rfl
  refine map_self fun W _ => map_self fun T _ => map_self fun t _ => ?_
  rw [moved,eq,c];rfl

variable {γ β ν : Type} [LinearOrder γ] [LinearOrder β] [LinearOrder ν] [OrderBot ν]
    {P : Parts γ β ν}

theorem Input.offset (c : Input A r n P) (z : Anchors A) (o : A.Ordered) (p : Issuer A f m h)
    (t : after A f < limit f m h) (a : i < (words A f m h q d).length)
    (b : i < (portions A (fill A P) f m h).length) :
    ∃ u v, Copy A f m h u v ∧ u = f+1 + width ((words A f m h q d).take i) ∧
    (words A f m h q d)[i] = run A q d (u+1) v ∧
    (portions A (fill A P) f m h)[i] = all A P m u v := by
  have e : i < (mirrors A f m h).length := by simpa [words] using a
  obtain ⟨X,f0,q0⟩ := mirrors_spec t
  obtain ⟨u,v,g,k,w⟩ := actual_range o f0 q0 e
  have l : Copy A f m h u v := ⟨p,t,g ▸ List.getElem_mem _⟩
  refine ⟨u,v,l,?_,?_,?_⟩
  · rw [words,← List.map_take,width_move];exact k
  · simp only [words,List.getElem_map,w];rfl
  simp only [portions,openedBodies,readBundles,rawRanges,List.getElem_map,g]
  exact read_all (c.checks.place z o l.site) P _

theorem Input.match (c : Input A r n P) (z : Anchors A) (o : A.Ordered)
    {f' m' q' d' : ℕ} {h' : Addr}
    (p : Issuer A f m h) (t : after A f < limit f m h)
    (p' : Issuer A f' m' h') (t' : after A f' < limit f' m' h')
    (sync : f+d = f'+d')
    (need : ∀ ⦃u v x y⦄, Copy A f m h u v → Copy A f' m' h' x y → u+d = x+d' →
      Request A r n (shiftSide m u v q d) (shiftSide m' x y q' d')) :
    PieceCheck (words A f m h q d) (words A f' m' h' q' d')
      (portions A (fill A P) f m h) (portions A (fill A P) f' m' h') := by
  intro i a b x y same _ _ e
  obtain ⟨u,v,l,g,k,w⟩ := c.offset z o p t a x
  obtain ⟨i,j,h,g',k',w'⟩ := c.offset z o p' t' b y
  rw [same] at g
  have v0 : u+d = i+d' := by omega
  rw [k,k'] at e
  rw [k,k',w,w']
  exact c.assembly z o (need l h v0) v0 e
end
end R5Z.Fee.Pieces.Forest
