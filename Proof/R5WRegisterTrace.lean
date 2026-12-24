import R5WRegisterBottom

/-! Local membership tests on old sets. At a cut with a cofinal
old-ordinal coordinate every old window needs only one earlier merge. -/
set_option autoImplicit false
namespace R5WRegister
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin OmegaY.PTO.Gap.Reduct
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second Function
open BoundedDef HullTriangle HeadClock R4Forest R5WDescent R5WChoose
open _root_.OmegaY.PTO.Gap.Thin.Canonical
variable {U X E K S : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  {Γ : Set (X → U)} [LinearOrder E] {C : Events V E} [LinearOrder K]
  {T : E → Fibre H K S} {A : Raw (Tests V)} {n : ℕ}
open R5WLogic
variable (M : Thin.Model true (n+1) V) (P : Setup C M.toHeadData n K S) {g : U}

theorem prior_pick (v : P.run g) {u e : E} (le : u ≤ e) (x : Old V)
    (h : P.picked (view V g) e x) : P.picked (view V g) u x := by
  letI := numOrder M.toHeadData
  letI := numBot (H := M.toHeadData) P.h
  rcases le.eq_or_lt with rfl|l
  · exact h
  obtain ⟨d,ok,rfl⟩ := P.picked_bad v h
  exact (P.inter v e ⟨⟨u,l⟩⟩ _).mp (ok.2.1 ⊥).1 u l

set_option maxHeartbeats 800000 in
/-- Uniform stabilization of an antitone membership test, via a binary
column on a head enumeration of the given set. -/
theorem stabilize (v : P.run g) (e : E) (B : Events V (Set.Iio e))
    (same : B.code = fun u => C.code u.val) (F : Unbounded M.toHeadData B) (b : Old V) :
    ∃ u, u < e ∧ ∀ x, Mem (part V) x b →
      ((P.actual (view V g) e).member x ↔ P.picked (view V g) u x) := by
  classical
  let H := M.toHeadData
  let W := view V g
  obtain ⟨u,_⟩ := F.high (zero H)
  by_cases ne : ∃ z, Mem (part V) z b
  swap
  · exact ⟨_,u.property,fun x m => (ne ⟨_,m⟩).elim⟩
  obtain ⟨a,r,s⟩ := M.hc (NatPlus.wObj H) ((H.nameOmega _).mpr rfl) b ne
  choose f af single using fun i => r.2 _ (NatPlus.mem H i)
  have read : Eval V {nat} old f := by
    have t : Term {nat} (nat (V := V)) := .inl rfl
    exact (Def.entry (Term.const a.val) (t.fst old) (Term.snd _ _)).congr fun z =>
      (Image.entry_part H _ (OldInduction.old H z.1) z.2).symm.trans
        ⟨fun q => (single _ _ q).symm,fun eq => eq ▸ af z.1⟩
  let yes := obj H (zero H)
  let no := obj H (next H (zero H))
  let d := fun (u : Set.Iio e) i => if P.picked W u.val (f i) then yes else no
  have sm : Readable B d := by
    have t : Term {B.code} (fun x => C.code x.val) := .inl (by rw [same]; rfl)
    have w : Eval V (up {B.code} nat) old (fun z => f z.2) := by
      apply read.comp Prod.snd
      rintro _ rfl
      exact Term.snd _ _
    have test : Def V (up {B.code} nat) (fun z => P.picked W z.1.val (f z.2)) := by
      refine w.bind (olds H) (S := fun z => P.picked W z.1.1.val z.2) ?_
      exact P.picked_def (known_view (Term.const g)) (e := fun z : (Set.Iio e × Num V) × Old V => z.1.1.val) (x := Prod.snd)
        ((t.fst nat).fst old) (Term.snd _ _)
    have eq (y : Old V) := eq_old_def (Γ := up (up {B.code} (nat (V := V))) old) (x := fun _ => y)
      (y := Prod.snd) (Term.const _) (Term.snd _ _)
    apply (((test.fst old).and (eq yes)).or ((test.neg.fst old).and (eq no))).congr
    rintro ⟨⟨z,i⟩,y⟩
    by_cases h : P.picked W z.val (f i) <;> simp [d,h]
  have total (i) : ∃ y, Fusion.Graph d i y := by
    by_cases all : ∀ z : Set.Iio e, P.picked W z.val (f i)
    · exact ⟨yes,u,fun z _ => if_pos (all z)⟩
    push Not at all
    obtain ⟨z,r⟩ := all
    exact ⟨no,z,fun y l => if_neg (fun q => r (prior_pick M P v l _ q))⟩
  obtain ⟨z,fix⟩ := F.uniform M P.names sm total
  refine ⟨_,z.property,fun x mx => ?_⟩
  rw [P.inter v _ ⟨z⟩]
  refine ⟨fun m => m _ z.property,fun h y l => ?_⟩
  rcases le_total y z.val with t|t
  · exact prior_pick M P v t _ h
  obtain ⟨i,m⟩ := (s x).mp mx
  obtain ⟨j,rfl⟩ := NatPlus.numbers H i (r.domain m)
  obtain rfl := single _ _ m
  by_contra bad
  have a := congrFun (fix ⟨y,l⟩ t) j
  change (if P.picked W y (f j) then yes else no) = (if P.picked W z.val (f j) then yes else no) at a
  rw [if_neg bad,if_pos h] at a
  exact (lt_next H _).ne (obj_inj H a.symm)

def Window (b : Old V) (f : Old V → Prop) :=
  ∃ s : Old V, ∀ x, Mem (part V) x b → (Mem (part V) x s ↔ f x)

def Wide (H : HeadData V) (C : Events V E) (e : E) :=
  ∃ B : Events V (Set.Iio e), B.code = (fun u => C.code u.val) ∧ Nonempty (Unbounded H B)

/-- A separate intersection trace is needed only at a limit not handled by
the cofinal-coordinate argument. The preceding merge can depend on the window. -/
theorem window (v : P.run g) (e : E) (ne : e ≠ P.first) (b : Old V)
    (merges : ∀ u, u < e → Window b (P.picked (view V g) u))
    (limit : (∀ u, u < e → ∃ w, u < w ∧ w < e) → ¬ Wide M.toHeadData C e →
      Window b (fun x => ∀ u, u < e → P.picked (view V g) u x)) :
    Window b (P.actual (view V g) e).member := by
  have h : Nonempty (Set.Iio e) := ⟨⟨_,(P.bottom e).lt_of_ne ne.symm⟩⟩
  by_cases wide : Wide M.toHeadData C e
  · obtain ⟨B,q,⟨F⟩⟩ := wide
    obtain ⟨u,l,m⟩ := stabilize M P v e B q F b
    obtain ⟨s,t⟩ := merges u l
    exact ⟨s,fun x mx => (t x mx).trans (m x mx).symm⟩
  by_cases many : ∀ u, u < e → ∃ w, u < w ∧ w < e
  · obtain ⟨s,t⟩ := limit many wide
    exact ⟨s,fun x mx => (t x mx).trans (P.inter v e h x).symm⟩
  push Not at many
  obtain ⟨u,l,m⟩ := many
  obtain ⟨s,t⟩ := merges u l
  refine ⟨s,fun x mx => (t x mx).trans (Iff.trans ?_ (P.inter v e h x).symm)⟩
  exact ⟨fun pick f r => prior_pick M P v (le_of_not_gt fun gt => r.not_ge (m f gt)) x pick,
    fun pick => pick u l⟩

open OneY.PairPTO.ACA.Second.Formula

theorem restrictTarget (H : HeadData V) (k s : Old V) :
    ∃ f : Old V, ∀ x y, Graph.Entry (part V) f x y ↔ Graph.Entry (part V) k x y ∧ Mem (part V) y s := by
  let q := Formula.ex 8 (.ex 9 (.and (Graph.pair 0 8 9) (bel 9 7)))
  have m : Matrix false q := .exists' _ rfl (.exists' _ rfl (.both (Pure.pair_matrix _ _ _) (.mem _ _)))
  have fr : ¬ q.free false 2 := by
    have := Pure.pair_slots 0 8 9 2
    simp only [q,bel,free,forall_const]
    grind
  obtain ⟨f,h⟩ := H.model.separate q m fr (update (fun _ => k) 7 s) (fun _ _ => False)
  simp (disch := decide) only [q,bel,Graph.pair_real,Real,update_self,update_of_ne] at h
  refine ⟨f,fun x y => ?_⟩
  constructor
  · rintro ⟨z,a,p⟩
    obtain ⟨l,_,_,u,r⟩ := (h _).mp a
    obtain ⟨rfl,rfl⟩ := p.injective u
    exact ⟨⟨z,l,p⟩,r⟩
  rintro ⟨⟨z,l,p⟩,r⟩
  exact ⟨z,(h _).mpr ⟨l,x,y,p,r⟩,p⟩

/-- The trace of a fixed bottom fibre is the raw one, regardless of the
other flags. Later physical comparisons need only a unary survival filter. -/
theorem traces (v : P.run g)
    (priority : OnSquares M (fun x y => P.p.rank x ≤ P.p.rank y))
    (bottom : ∀ a, OnSquares M (Edge (P.raw P.first) a))
    (later : ∀ e, e ≠ P.first → ∀ a, OnSquares M (fun x y =>
      (P.raw e).name y = a ∧ (P.raw e).key y < (P.raw e).key x))
    (merges : ∀ u, (∃ e, u < e) → ∀ b, Window b (P.picked (view V g) u))
    (limit : ∀ e, e ≠ P.first → (∀ u, u < e → ∃ w, u < w ∧ w < e) → ¬ Wide M.toHeadData C e →
      ∀ b, Window b (fun x => ∀ u, u < e → P.picked (view V g) u x)) :
    Traces M (P.actual (view V g)) P.p := by
  letI := numOrder M.toHeadData
  refine ⟨priority,?_⟩
  rintro e a ⟨d,_,m,_⟩
  by_cases h : e = P.first
  · subst e
    obtain ⟨mem,eq⟩ := m P.A.zero
    have ok := ((P.bottom_mem _ _).mp mem).2
    have name : (P.raw P.first).name (d P.A.zero) = a := eq
    rw [name] at ok
    suffices same : Edge (P.actual (view V g) P.first) a = Edge (P.raw P.first) a by
      rw [same]
      exact bottom a
    funext x y
    apply propext
    unfold Edge
    refine and_congr_left' (and_congr_left fun t => ?_)
    rw [P.bottom_mem]
    have q : (P.raw P.first).name y = a := t
    rw [q]
    exact and_iff_left ok
  apply of_old
  intro b
  obtain ⟨s,sm⟩ := window M P v e h b (fun u l => merges u ⟨e,l⟩ b)
    (fun t r => limit e h t r b)
  obtain ⟨k,ke⟩ := (later e h a).restrict b
  obtain ⟨f,q⟩ := restrictTarget M.toHeadData k s
  refine ⟨f,fun x y mx my => ?_⟩
  rw [q,ke,sm y my]
  change _ ↔ ((_ ∧ (P.raw e).name y = a) ∧ (P.raw e).key y < (P.raw e).key x)
  tauto

end R5WRegister
