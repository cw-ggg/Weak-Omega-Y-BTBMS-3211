import R5WGoodPartGraph
set_option autoImplicit false
set_option maxHeartbeats 2300000
namespace R5WGoodPart
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open BoundedDef (up)
open BoundedDef HullTriangle
open HeadClock R5WRegister R5WDescent R5WPrices R5WChoose R5WArrivals
open _root_.OmegaY.PTO.Gap.Thin.Canonical
noncomputable section
variable {U X A C B : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  {Γ : Set (X → U)} {n : Nat} {M : Thin.Model true (n+1) V} {Q : Raw (Tests V)}

theorem squares {P : Old V → Old V → Prop}
    (t : Test M.toHeadData (up {old} old) (fun z => P z.1 z.2)) : OnSquares M P := by
  apply of_old
  intro b
  obtain ⟨w,d,q⟩ := t.approx b
  obtain ⟨g,k⟩ := (R5WFreeze.Safe.square (M := M) (P := fun x y => w (x,y)) d).restrict b
  refine ⟨g,fun x y u v => (k _ _).trans ?_⟩
  rw [and_iff_right u,and_iff_right v]
  apply q
  rintro _ (rfl|⟨⟨j,h⟩,rfl⟩)
  · exact v
  obtain rfl : j = old := h
  exact u

variable {P : Old V → Old V → Prop}

theorem orbit (names : BareRun.Named M.toHeadData) (h : letI := numOrder M.toHeadData; KeyDecode.Numbers Q)
    (p : Ranking M.toHeadData) (pr : OnSquares M (fun x y => p.rank x ≤ p.rank y))
    (s : Old V) (non : ∃ x, Mem (part V) x s)
    (test : Test M.toHeadData (up {old} old) (fun z => P z.1 z.2))
    (trans : ∀ {x y z}, P x y → P y z → P x z) (move : ∀ x, Mem (part V) x s → ∃ y, Mem (part V) y s ∧ P x y) :
    letI := numOrder M.toHeadData
    ∃ d, Admissible M.toHeadData d ∧ (∀ i, Mem (part V) (d i) s) ∧ ∀ i j, i < j → P (d i) (d j) := by
  let H := M.toHeadData
  letI := numOrder H
  obtain ⟨a,ma⟩ := non
  let E := fun x y => Mem (part V) y s ∧ P x y
  have et : Test H (up {old} old) (fun z => E z.1 z.2) :=
    (Test.ofDef (Bare.Endpoint.Local.Def.mem (Bare.Endpoint.Local.Term.snd H _ _)
      (.const _ (.old s.property)))).and test
  let r := Rule.mk (fun z => z = a) (fun x => Opt p (E x))
  have ed {Z : Type} {Δ : Set (Z → U)} {x y : Z → Old V} (l : Term Δ (old ∘ x)) (u : Term Δ (old ∘ y)) :
      Def V Δ (fun z => E (x z) (y z)) := by
    apply et.read.comp (fun z => (x z,y z))
    rintro _ (rfl|⟨⟨j,hj⟩,rfl⟩)
    · exact u
    obtain rfl : j = old := hj
    exact l
  have small {Z : Type} {Δ : Set (Z → U)} {j : Z → Num V} {z : Z → Old V}
      (u : Term Δ (nat ∘ j)) (v : Term Δ (old ∘ z)) : Def V Δ (fun x => r.Reach H Q (j x) (z x)) := by
    refine Rule.low (r := fun _ => r) ?_ names h (i := j) (y := z) u v
    refine ⟨eq_old_def (x := Prod.snd) (y := fun _ => a) (Term.snd _ _) (Term.const _),?_⟩
    refine opt_def p (P := fun t : (Z × Old V) × Old V => E t.1.2) (y := Prod.snd) (Term.snd _ _) ?_
    exact ed (x := fun v : ((Z × Old V) × Old V) × Old V => v.1.1.2) (y := Prod.snd) (((Term.snd _ _).fst _).fst _) (Term.snd _ _)
  have inside (i x) (c : r.Reach H Q i x) : Mem (part V) x s := by
    obtain ⟨_,t,b⟩ := c
    rcases h.pred i with rfl|⟨j,rfl⟩
    · exact (show x = a from (t _ _ b).1 rfl).symm ▸ ma
    obtain ⟨_,_,q⟩ := (t _ _ b).2 _ rfl
    exact q.1.1
  have tick (i x) (c : r.Reach H Q i x) : ∃! y, r.step x y :=
    opt_unique p (P := E x) (ed (x := fun _ => x) (y := id) (Term.const _) (.inl rfl)) (move x (inside i x c))
  obtain ⟨d,v,w,_,step⟩ := r.run names h @small ⟨a,rfl,fun _ k => k⟩ tick
  refine ⟨d,compress names h p (squares (P := E) et) pr v step,
    fun i => inside i _ ((w _ _).mpr rfl),?_⟩
  refine strictThrough names h (R := fun i j => P (d i) (d j)) ?_ (fun i => (step i).1.2) (fun _ _ _ u t => trans u t)
  intro i
  refine Eval.bind v (olds H) (S := fun z => P (d i) z.2) ?_
  apply test.read.comp (fun z : Num V × Old V => (d i,z.2))
  rintro _ (rfl|⟨⟨j,hj⟩,rfl⟩)
  · exact Term.snd _ _
  obtain rfl : j = old := hj
  exact Term.const (d i).val

variable {G : Type} [LinearOrder G] {c : G → Old V}

def Relation (c : G → Old V) (u v : Old V) := ∃ x y, c x = u ∧ c y = v ∧ x ≤ y

theorem minimum_of_no_path (names : BareRun.Named M.toHeadData)
    (h : letI := numOrder M.toHeadData; KeyDecode.Numbers Q)
    (p : Ranking M.toHeadData) (pr : OnSquares M (fun x y => p.rank x ≤ p.rank y))
    (inj : Injective c)
    (test : Test M.toHeadData (up {old} old) (fun z => Relation c z.1 z.2))
    (stop : letI := numOrder M.toHeadData
      ∀ w : Num V → G, Admissible M.toHeadData (c ∘ w) → StrictAnti w → False)
    (s : Old V) (all : ∀ z, Mem (part V) z s → ∃ x, c x = z) (non : ∃ z, Mem (part V) z s) :
    ∃ x, Mem (part V) (c x) s ∧ ∀ y, Mem (part V) (c y) s → ¬y < x := by
  letI := numOrder M.toHeadData
  let E := fun x y => Relation c y x ∧ y ≠ x
  have t : Var {old} (old (V := V)) := rfl
  have et : Test M.toHeadData (up {old} old) (fun z => E z.1 z.2) :=
    (lift₂ (x := Prod.snd) (y := Prod.fst) test (Var.snd _ _) (t.fst _)).and
      (.ofDef (R5WFreeze.Safe.eq_old_def (x := Prod.snd) (y := Prod.fst)
        (Bare.Endpoint.Local.Term.snd _ _ _) ((t.fst _).term _)).neg)
  have cmp (x y) : E (c x) (c y) ↔ y < x := by
    constructor
    · rintro ⟨⟨a,b,l,r,k⟩,ne⟩
      exact lt_of_le_of_ne (inj l ▸ inj r ▸ k) (mt (congrArg c) ne)
    intro l
    exact ⟨⟨_,_,rfl,rfl,l.le⟩,mt (fun e => inj e) l.ne⟩
  have tr : ∀ {x y z}, E x y → E y z → E x z := by
    rintro _ _ _ ⟨⟨y,x,rfl,rfl,k⟩,ne⟩ ⟨⟨z,w,rfl,r,l⟩,_⟩
    obtain rfl := inj r
    exact (cmp _ _).mpr (l.trans_lt (lt_of_le_of_ne k (mt (congrArg c) ne)))
  by_contra fail
  push Not at fail
  have tick (x) (m : Mem (part V) x s) : ∃ y, Mem (part V) y s ∧ E x y := by
    obtain ⟨z,rfl⟩ := all x m
    obtain ⟨u,a,b⟩ := fail z m
    exact ⟨_,a,(cmp _ _).mpr b⟩
  obtain ⟨d,r,m,l⟩ := orbit names h p pr s non (P := E) et tr tick
  choose w q using fun i => all _ (m i)
  have eq : c ∘ w = d := funext q
  exact stop w (eq.symm ▸ r) (fun {i j} b => (cmp _ _).mp (by rw [q,q]; exact l i j b))
end
end R5WGoodPart
