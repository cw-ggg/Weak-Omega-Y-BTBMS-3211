import R5ZFeeForestAssemble
/-! 只在严格私片中检查较小的单树和普通尾。原生返回上界仅到相应后树的最后一格。 -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace R5Z.Fee.Pieces.Forest
open Classical OY OmegaY.Normalization.Scale Table Failure Failure.FeeStar Outer
open OneY.Normalization (push)
noncomputable section
variable {A : Table} {u v m f q d r n i j x y k w z : ℕ} {h : Addr} {a b : Side}

/-- `u` 是开在 `m` 上的发出者 `f` 的真实副列根。 -/
structure Copy (A : Table) (f m : ℕ) (h : Addr) (u v : ℕ) : Prop where
  source : Issuer A f m h
  strict : after A f < limit f m h
  index : (u,v) ∈ rawRanges A f m h

def Site (A : Table) (m u v : ℕ) := ∃ f h, Copy A f m h u v

theorem Copy.site (p : Copy A f m h u v) : Site A m u v := ⟨_,_,p⟩

theorem Copy.range (p : Copy A f m h u v) (o : A.Ordered) : RootRange A (mirror f m h) u v :=
  ((raw_ranges o p.strict).range p.index).1

theorem Copy.first (p : Copy A f m h u v) (o : A.Ordered) : f < u :=
  ((mirror_iff p.source).mp (p.range o).starts).choose_spec.1.direct.1.left

structure Returns (A : Table) : Prop where
  outside : ∀ ⦃f m h x y u v⦄, Copy A f m h x y → Copy A f m h u v → x < u → Clear A x u v
  inside : ∀ ⦃m u v x i j⦄, Site A m u v → Direct A u x → x < i → Direct A u i →
    RootRange A (records A i) i j → j ≤ v → records A x = records A i → Clear A x i j

theorem Returns.place (k : Returns A) (s : Anchors A) (o : A.Ordered) (p : Site A m u v) :
    Place A m u v := by
  obtain ⟨f,h,c⟩ := p
  apply Forest.place s o c.source c.strict (c.range o)
  intro b l j a
  have first : ∃ y, Copy A f m h (f+1) y := by
    have t := c.index
    cases e : rawRanges A f m h with
    | nil => rw [e] at t;contradiction
    | cons z T =>
      have r0 := raw_ranges o c.strict
      rw [e] at r0
      generalize rawStop A f m h = k at r0
      cases r0 with
      | cons => exact ⟨_,c.source,c.strict,by rw [e]; exact List.mem_cons_self⟩
  obtain ⟨y,h0⟩ := first
  exact k.outside h0 c l j (by omega)

/-- 只剩非公用旧父的第二条记录形状。 -/
def Inactive (A : Table) := ∀ ⦃m u v i⦄, Site A m u v → ¬ publicAt A m →
  Direct A u i → i < v → OpenSecond A u i

theorem Returns.marked (k : Returns A) (s : Anchors A) (o : A.Ordered) (e : Inactive A)
    (p : Site A m u v) : Marked A m u v := by
  have y := k.place s o p
  refine ⟨y,fun ⦃_⦄ d l => ?_⟩
  exact y.mark_of l d s o (or_iff_not_imp_left.mpr fun n => e p n d l)

/-- `back` 覆盖副列、同胞和同档返回。`forth` 只用于首败本身，且原父不早于 `q`。 -/
def here (m u v : ℕ) : Side := ⟨m,u,v,2,0⟩
def shiftSide (m u v q d : ℕ) : Side := ⟨m,u,v,q,d⟩

inductive Request (A : Table) (q d : ℕ) : Side → Side → Prop where
  | peer {m u v x n : ℕ} : Site A m u v → u < x →
      Request A q d (here m u v) (shiftSide m u v x n)
  | back {m u v y r n : ℕ} : Site A m u v → Site A (push r n m) (u+n) y → m ≤ r → r ≤ u →
      Request A q d (here (push r n m) (u+n) y) (shiftSide m u v r n)
  | forth {m u v y : ℕ} : Site A m u v → Site A (m+d) (u+d) y → 2 ≤ q → q ≤ m →
      Request A q d (shiftSide m u v q d) (here (m+d) (u+d) y)

variable {γ β ν : Type} [LinearOrder γ] [LinearOrder β] [LinearOrder ν] [OrderBot ν]
    {P : Parts γ β ν}

structure Input (A : Table) (q d : ℕ) (P : Parts γ β ν) : Prop where
  checks : Returns A
  exceptional : Inactive A
  single : ∀ ⦃a b⦄, Request A q d a b → Single A P a b
  tails : ∀ ⦃a b⦄, Request A q d a b → a.u+a.d = b.u+b.d → Tails A P a b

theorem Input.marked (k : Input A q d P) (s : Anchors A) (o : A.Ordered) (p : Site A m u v) :
    Marked A m u v := k.checks.marked s o k.exceptional p

theorem Request.aligned (checks : Returns A) (ex : Inactive A) (s : Anchors A) (o : A.Ordered) (p : Request A q d a b) :
    Aligned A a b := by
  cases p with
  | @peer m u v x n l t =>
    have z := checks.marked s o ex l
    have m0 := z.base
    have m1 := z.before
    exact ⟨z,z,le_rfl,by change 2 ≤ x;omega,.inr (m1.trans t).le,
      by simp only [here,shiftSide,push_left t];simp [push]⟩
  | @back m u v y r n l h t f =>
    have z := checks.marked s o ex l
    exact ⟨checks.marked s o ex h,z,le_rfl,z.base.trans t,.inr t,
      by simp only [here,shiftSide,push_right f];simp [push]⟩
  | @forth m u v y l h t f =>
    have z := checks.marked s o ex l
    exact ⟨z,checks.marked s o ex h,t,le_rfl,.inl rfl,
      by simp only [here,shiftSide,push_right (f.trans z.before.le)];simp [push]⟩

theorem Input.assembly (k : Input A q d P) (s : Anchors A) (o : A.Ordered) (p : Request A q d a b)
    (sync : a.u+a.d = b.u+b.d) (e : a.raw A (a.u+1) a.v ≤ b.raw A (b.u+1) b.v) :
    Keeps (a.raw A (a.u+1) a.v) (b.raw A (b.u+1) b.v) (all A P a.m a.u a.v) (all A P b.m b.u b.v) :=
  whole o (p.aligned k.checks k.exceptional s o) (k.single p) (k.tails p sync)
    (by cases p with
        | peer | back => exact .inr rfl
        | forth l _ _ f => exact .inl (f.trans (k.checks.place s o l).before.le))
    (by cases p with
        | peer => exact .inr (by simp only [here,shiftSide] at *;omega)
        | back _ _ _ t => exact .inl t
        | forth => exact .inr rfl) (by unfold Side.index;omega) e
end
end R5Z.Fee.Pieces.Forest
