import R5WLimitsFixed

/-! Uniform stabilization only within the one name under examination. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace R5WLimits
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open BoundedDef HullTriangle HeadClock R4Forest Fusion R5WDescent R5WChoose R5WRegister R5WLogic R5WModelReview
open _root_.OmegaY.PTO.Gap.Thin.Canonical
open OneY.PairPTO.ACA.Second.Formula
variable {U E K S : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  [LinearOrder E] [LinearOrder K] {C : Events V E} {n : ℕ} {M : Thin.Model true (n+1) V}
  {P : Setup C M.toHeadData n K S} {g : U} {A : Raw (Tests V)}

theorem FixedRows.get (P : Setup C H n K S) (g : U) (e : E) (f : FixedRows P g e)
    (a : Label H) : ∃ s : Old V, ∀ y,
      Mem (part V) y s ↔ P.picked (view V g) e y ∧ (P.raw e).name y = a := by
  by_cases h : ∃ y, P.picked (view V g) e y ∧ (P.raw e).name y = a
  · obtain ⟨y,k,rfl⟩ := h
    exact f y k
  obtain ⟨z,m,zero⟩ := PacketTower.zero H
  exact ⟨⟨z,H.closed H.shared m⟩,fun y => iff_of_false (zero y.val) (fun t => h ⟨y,t⟩)⟩

/-- Uniformize an eventually correct bit on a fixed old set. -/
theorem uniform_bit (names : BareRun.Named M.toHeadData) (B : Events V E)
    (F : Unbounded M.toHeadData B) (b : Old V) (q : E → Old V → Prop) (r : Old V → Prop)
    (read : Def V (up {B.code} old) (fun z => q z.1 z.2))
    (converges : ∀ x, Mem (part V) x b → ∃ i : E, ∀ j : E, i ≤ j → (q j x ↔ r x)) :
    ∃ i, ∀ x, Mem (part V) x b → (q i x ↔ r x) := by
  classical
  let H := M.toHeadData
  obtain ⟨u,_⟩ := F.high (zero H)
  by_cases ne : ∃ z, Mem (part V) z b
  swap
  · exact ⟨u,fun x m => (ne ⟨_,m⟩).elim⟩
  obtain ⟨a,h,s⟩ := M.hc (NatPlus.wObj H) ((H.nameOmega _).mpr rfl) b ne
  choose f af single using fun i => h.2 _ (NatPlus.mem H i)
  have ev : Eval V {nat} old f := by
    have t : Term {nat} (nat (V := V)) := .inl rfl
    exact (Def.entry (Term.const a.val) (t.fst old) (Term.snd _ _)).congr fun z =>
      (Image.entry_part H _ (OldInduction.old H z.1) z.2).symm.trans
        ⟨fun a => (single _ _ a).symm,fun eq => eq ▸ af z.1⟩
  let yes := obj H (zero H)
  let no := obj H (next H (zero H))
  let d := fun (u : E) i => if q u (f i) then yes else no
  have sm : R5WDescent.Readable B d := by
    have w : Eval V (up {B.code} nat) old (fun z => f z.2) := by
      apply ev.comp Prod.snd
      rintro _ rfl
      exact Term.snd _ _
    have test : Def V (up {B.code} nat) (fun z => q z.1 (f z.2)) := by
      refine w.bind (olds H) (S := fun z => q z.1.1 z.2) ?_
      apply read.comp (fun z : (E × Num V) × Old V => (z.1.1,z.2))
      rintro _ (rfl|⟨⟨j,hj⟩,rfl⟩)
      · exact Term.snd _ _
      obtain rfl : j = B.code := hj
      exact ((show Term {B.code} B.code from .inl rfl).fst _).fst _
    have eq (y : Old V) := eq_old_def (Γ := up (up {B.code} (nat (V := V))) old) (x := fun _ => y)
      (y := Prod.snd) (Term.const _) (Term.snd _ _)
    apply (((test.fst old).and (eq yes)).or ((test.neg.fst old).and (eq no))).congr
    rintro ⟨⟨z,i⟩,y⟩
    by_cases h : q z (f i) <;> simp [d,h]
  have total (i) : ∃ y, Fusion.Graph d i y := by
    obtain ⟨j,k⟩ := converges (f i) ((s _).mpr ⟨_,af i⟩)
    refine ⟨if r (f i) then yes else no,j,fun l t => ?_⟩
    simp only [d,k l t]
  obtain ⟨z,fix⟩ := F.uniform M names sm total
  refine ⟨z,fun x mx => ?_⟩
  obtain ⟨i,m⟩ := (s x).mp mx
  obtain ⟨j,rfl⟩ := NatPlus.numbers H i (h.domain m)
  obtain rfl := single _ _ m
  obtain ⟨l,u⟩ := converges (f j) mx
  have a := congrFun (fix (max z l) (le_max_left ..)) j
  have diff : yes ≠ no := fun t => (lt_next H _).ne (obj_inj H t)
  simp only [d,u _ (le_max_right ..)] at a
  by_cases b : q z (f j) <;> by_cases c : r (f j) <;> simp [b,c,diff,Ne.symm diff] at a ⊢

theorem wide (run : P.run g) (cuts : Cursors M.toHeadData (P.actual (view V g)))
    (t : E) (ne : Nonempty (Set.Iio t)) (many : ∀ i, i < t → ∃ j, i < j ∧ j < t)
    (w : Wide M.toHeadData C t) (prev : ∀ u, u < t → FixedRows P g u)
    (a : Label M.toHeadData) (b : Old V) : Window b
      (fun y => (P.actual (view V g) t).member y ∧ (P.raw t).name y = a) := by
  let H := M.toHeadData
  let W := view V g
  let Q := fun (u : Set.Iio t) x => P.picked W u.val x ∧ (P.raw u.val).name x = a
  let R := fun y => (P.actual W t).member y ∧ (P.raw t).name y = a
  obtain ⟨B,eq,⟨F⟩⟩ := w
  have read : Def V (up {B.code} old) (fun z => Q z.1 z.2) := by
    have k : Term {B.code} (C.code ∘ Subtype.val (p := (· ∈ Set.Iio t))) := .inl (by rw [eq]; rfl)
    have p := (P.test (W := fun _ => view V g) (known_view (Term.const g)) (e := Subtype.val) k).label
    refine (P.picked_def (W := fun _ => view V g) (known_view (Term.const g)) (e := fun z : Set.Iio t × Old V => z.1.val) (x := Prod.snd)
      (k.fst old) (Term.snd _ _)).and ?_
    have r : Eval V (up {B.code} (old (V := V))) mark (fun _ => tag a) := Eval.of_term mark_inj (Term.const _)
    exact (r.bind (bounded H) p).congr fun _ => (strict_tag H).injective.eq_iff
  have conv (x) (_ : Mem (part V) x b) : ∃ u, ∀ j, u ≤ j → (Q j x ↔ R x) := by
    by_cases mx : (P.actual W t).member x
    · obtain ⟨i,h⟩ := settles run cuts t ne many x mx
      refine ⟨i,fun j l => ?_⟩
      have r : (P.raw j.val).name x = (P.raw t).name x := (h _ l).1
      exact and_congr (iff_of_true ((P.inter run t ne x).mp mx j.val j.property) mx)
        (congrArg (· = a) r).to_iff
    have fail := mt (P.inter run t ne x).mpr mx
    push Not at fail
    obtain ⟨u,l,z⟩ := fail
    exact ⟨⟨u,l⟩,fun j h => iff_of_false (fun q => z (prior_pick M P run h x q.1))
      (fun q => mx q.1)⟩
  obtain ⟨i,r⟩ := uniform_bit P.names B F b Q R read conv
  obtain ⟨s,h⟩ := FixedRows.get P g _ (prev i.val i.property) a
  exact ⟨s,fun x m => (h x).trans (r x m)⟩
end R5WLimits
