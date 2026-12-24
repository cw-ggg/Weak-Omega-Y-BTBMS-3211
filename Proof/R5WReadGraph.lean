import R5WDescent

/-! Old graphs for numerical searches and iteration. No outer real closure. -/
set_option autoImplicit false
namespace R5WRead
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin OmegaY.PTO.Gap.Reduct
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second Formula Function
open BoundedDef HeadClock R4Forest R5WDescent
open _root_.OmegaY.PTO.Gap.Thin.Canonical
variable {U : Type} {V : ℕ → U → U → Prop} {H : HeadData V} {A : Raw (Tests V)}

abbrev NumGraph (V : ℕ → U → U → Prop) (f : Num V → Num V) :=
  ∃ u : Old V, RowMatrix.Unary V u.val f

/-- Slot 0 is the source and slot 5 the target. Only old parameters are admitted. -/
structure Test (H : HeadData V) (P : Num V → Num V → Prop) where
  q : Formula
  m : Matrix false q
  fr : ∀ i, q.free false i → i = 0 ∨ i = 5 ∨ 6 ≤ i
  env : ℕ → Old V
  w : env 6 = NatPlus.wObj H
  read : ∀ σ : ℕ → Old V, (∀ i, 6 ≤ i → σ i = env i) → ∀ n j,
    σ 0 = OldInduction.old H n → σ 5 = OldInduction.old H j →
    (q.Real (part V) (fun _ => True) σ (fun _ _ => False) ↔ P n j)

variable {P : Num V → Num V → Prop}

theorem Test.sectionReal (T : Test H P) (n : Num V) : Reals V (P n) := by
  let q := Formula.ex 5 (.and (.eq 5 0) (.ex 0 (.and (.eq 0 4) T.q)))
  have m : Matrix false q := .exists' _ rfl (.both (.eq _ _) (.exists' _ rfl (.both (.eq _ _) T.m)))
  have fr : ¬ q.free false 2 := by
    have := T.fr 2
    simp only [q,free,forall_const]
    grind
  let σ := update (update T.env 1 (NatPlus.wObj H)) 4 (OldInduction.old H n)
  obtain ⟨s,t⟩ := H.model.separate q m fr σ (fun _ _ => False)
  have inside (u) (l : Mem V u s.val) : NatObj V u := by
    have e := ((t ⟨u,H.closed s.property l⟩).mp l).1
    simp only [σ,update_of_ne (by decide : (1:ℕ) ≠ 4),update_self] at e
    exact (H.numbers _).mpr e
  refine ⟨_,inside,funext fun j => propext ?_⟩
  change Mem (part V) (OldInduction.old H j) s ↔ _
  rw [t,and_iff_right (show Mem (part V) (OldInduction.old H j) (σ 1) by
    simpa [σ] using NatPlus.mem H j)]
  simp (disch := decide) only [q,Real,σ,update_of_ne,update_self,exists_eq_left]
  exact T.read _ (by intro i l; simp (disch := omega) only [update_of_ne]) _ _
    (by simp) (by simp)

/-- An old graph of the least witness at each internal input. -/
theorem Test.seek (T : Test H P) (total : ∀ n, ∃ j, P n j) :
    letI := numOrder H
    ∃ f, NumGraph V f ∧ ∀ n, P n (f n) ∧ ∀ j, j < f n → ¬ P n j := by
  letI := numOrder H
  have has (n) : ∃ i, P n i ∧ ∀ j, j < i → ¬ P n j := by
    obtain ⟨s,real,eq⟩ := T.sectionReal n
    have read (j : Num V) : Mem V j.val s ↔ P n j := Iff.of_eq (congrFun eq j)
    obtain ⟨j,p⟩ := total n
    obtain ⟨x,hx,lo⟩ := regular H s ⟨_,(read j).mpr p⟩
    exact ⟨⟨x,real x hx⟩,(read _).mp hx,fun k l a => lo _ l ((read k).mpr a)⟩
  choose f hit low using has
  let q := T.q.and (.neg (.ex 4 (.and (.eq 4 5) (bounded 5 4 T.q))))
  have m : Matrix false q := .both T.m (.neg (.exists' _ rfl
    (.both (.eq _ _) (.bd _ _ (by decide) T.m))))
  have fr (i) (a : q.free false i) : i = 0 ∨ i = 5 ∨ 6 ≤ i := by
    have := T.fr i
    simp only [q,bounded,bel,free,forall_const] at a
    grind
  refine ⟨f,RowMatrix.unary H _ q m fr T.env T.w ?_,fun n => ⟨hit n,low n⟩⟩
  intro n j
  simp (disch := decide) only [q,Real,bounded,bel,update_of_ne,update_self,exists_eq_left]
  rw [T.read (update (update T.env 0 (OldInduction.old H n)) 5 (OldInduction.old H j))
    (by intro i l; simp (disch := omega) only [update_of_ne]) n j (by simp) (by simp)]
  constructor
  · rintro ⟨a,b⟩
    refine le_antisymm (le_of_not_gt fun l => b ⟨OldInduction.old H (f n),l,?_⟩)
      (le_of_not_gt fun l => low n j l a)
    exact (T.read _ (by intro i h; simp (disch := omega) only [update_of_ne]) n (f n)
      (by simp) (by simp)).mpr (hit n)
  rintro rfl
  refine ⟨hit n,?_⟩
  rintro ⟨x,l,e⟩
  let k : Num V := ⟨x.val,OldInduction.down H _ _ l⟩
  exact low n k l ((T.read _ (by intro i h; simp (disch := omega) only [update_of_ne]) n k
    (by simp) (by simp [k,OldInduction.old])).mp e)

def jumpRule : NatPlus.Rule where
  init _ _ v := Index.zero v
  tick _ x u v := Graph.entry x u v
  initM _ _ _ := Val.empty_matrix _
  tickM _ _ _ _ := Pure.entry_matrix _ _ _
  initS _ _ _ _ l := .inr (.inr (NatPlus.zero_slots _ _ l))
  tickS _ _ _ _ _ l := .inr (Pure.entry_slots _ _ _ _ l)

def jumpOps (V : ℕ → U → U → Prop) : NatPlus.Ops U where
  start _ := Index.Zero V
  next := Graph.Entry V

theorem jumpReads (V : ℕ → U → U → Prop) (w : U) : NatPlus.Reads jumpRule V w (jumpOps V) :=
  ⟨fun _ _ _ _ => Index.zero_real _,fun _ _ _ _ _ => Graph.entry_real _ _ _⟩

def Reach (H : HeadData V) (g : Old V) (i v : Num V) :=
  NatPlus.Cert (part V) (jumpOps (part V)) (NatPlus.wObj H) g
    (OldInduction.old H i) (OldInduction.old H v)

theorem reachReal (H : HeadData V) (g : Old V) : Reals V (fun i => ∃! y, Reach H g i y) := by
  let c := NatPlus.cert jumpRule 6 7 5
  let q := bounded 8 6 (.and (c 8) (.neg (bounded 9 6 (.and (c 9) (.neg (.eq 9 8))))))
  have m : Matrix false q := .bd _ _ (by decide) (.both (NatPlus.cert_matrix _ _ _ _ _)
    (.neg (.bd _ _ (by decide) (.both (NatPlus.cert_matrix _ _ _ _ _) (.neg (.eq _ _))))))
  have fr : ∀ i, q.free false i → i = 0 ∨ i = 5 ∨ 6 ≤ i := by
    intro i a
    have := NatPlus.cert_slots jumpRule 6 7 5 8 i
    have l := NatPlus.cert_slots jumpRule 6 7 5 9 i
    simp only [q,c,bounded,bel,free,forall_const] at a
    grind only
  let P := fun (_ i : Num V) => ∃! y, Reach H g i y
  suffices t : Nonempty (Test H P) from t.some.sectionReal (BareNumbers.numbers H).zero
  refine ⟨q,m,fr,update (fun _ => NatPlus.wObj H) 7 g,by simp,?_⟩
  intro σ h _ i _ ei
  have e6 : σ 6 = NatPlus.wObj H := by simpa using h 6 (by decide)
  have e7 : σ 7 = g := by simpa using h 7 (by decide)
  simp (disch := decide) only [q,c,Real,bounded,bel,
    NatPlus.cert_real _ _ _ _ _ (jumpReads _ _),update_of_ne,update_self,e6,e7,ei]
  constructor
  · rintro ⟨y,my,p,no⟩
    obtain ⟨k,rfl⟩ := NatPlus.numbers H _ my
    exact ⟨k,p,fun j t => OldInduction.old_inj H (Classical.byContradiction fun ne => no ⟨_,NatPlus.mem H j,t,ne⟩)⟩
  rintro ⟨k,p,u⟩
  refine ⟨_,NatPlus.mem H k,p,?_⟩
  rintro ⟨y,my,r,ne⟩
  obtain ⟨j,rfl⟩ := NatPlus.numbers H _ my
  exact ne (congrArg _ (u j r))

/-- Iterate an arbitrary old numerical jump through all internal lengths. -/
theorem iterateGraph (names : BareRun.Named H)
    (h : letI := numOrder H; KeyDecode.Numbers A)
    {f : Num V → Num V} (read : NumGraph V f) :
    ∃ b, NumGraph V b ∧ b A.zero = A.zero ∧ ∀ i, b (A.S i) = f (b i) := by
  letI := numOrder H
  obtain ⟨g,r⟩ := read
  let o := OldInduction.old H
  have step (i v) : Graph.Entry (part V) g (o i) (o v) ↔ v = f i :=
    (Image.entry_part H _ _ _).trans (r i v)
  have base := OldInduction.ozero H names.frame A h.zero
  have succ := OldInduction.osucc H names.frame A h.succ
  have init : Reach H g A.zero A.zero := by
    obtain ⟨s,p⟩ := NatPlus.singleton H.model (o A.zero) (o A.zero)
    refine ⟨s,(p _ _).mpr ⟨rfl,rfl⟩,?_⟩
    rintro x y ⟨_,_,e⟩
    obtain ⟨rfl,rfl⟩ := (p x y).mp e
    exact .inl ⟨(base _).mpr rfl,(base _).mpr rfl⟩
  have add (i v) (a : Reach H g i v) : Reach H g (A.S i) (f v) := by
    obtain ⟨s,e,z⟩ := a
    obtain ⟨t,p⟩ := NatPlus.extend H.model s (o (A.S i)) (o (f v))
    refine ⟨t,(p _ _).mpr (.inr ⟨rfl,rfl⟩),?_⟩
    rintro x y ⟨mx,my,u⟩
    rcases (p x y).mp u with l|⟨rfl,rfl⟩
    · rcases z _ _ ⟨mx,my,l⟩ with b|⟨j,m,w,k,d,tj,b⟩
      · exact .inl b
      exact .inr ⟨j,m,w,k,d,(p _ _).mpr (.inl tj),b⟩
    exact .inr ⟨_,NatPlus.mem H i,_,NatPlus.mem H v,(succ _ _).mpr rfl,
      (p _ _).mpr (.inl e),(step _ _).mpr rfl⟩
  have uniq : ∀ i, ∃! v, Reach H g i v := by
    apply names.frame.induction _ (reachReal H g)
    intro i ih
    rcases h.pred i with rfl|⟨j,rfl⟩
    · refine ⟨_,init,?_⟩
      rintro v ⟨t,e,q⟩
      rcases q _ _ ⟨NatPlus.mem H _,NatPlus.mem H _,e⟩ with b|⟨u,m,_,_,s,_⟩
      · exact (base _).mp b.2
      obtain ⟨k,rfl⟩ := NatPlus.numbers H _ m
      exact (h.ne_zero k ((succ _ _).mp s).symm).elim
    obtain ⟨v,a,u⟩ := ih j ((h.agree _ _).mpr (h.step j))
    refine ⟨_,add j v a,?_⟩
    rintro w ⟨t,e,q⟩
    rcases q _ _ ⟨NatPlus.mem H _,NatPlus.mem H _,e⟩ with b|⟨k,m,y,d,s,p,l⟩
    · exact (h.ne_zero j ((base _).mp b.1)).elim
    obtain ⟨i,rfl⟩ := NatPlus.numbers H _ m
    obtain ⟨z,rfl⟩ := NatPlus.numbers H _ d
    obtain rfl := h.inj ((succ _ _).mp s)
    exact ((step _ _).mp l).trans (congrArg f (u z ⟨_,p,q⟩))
  choose b hb using fun i => (uniq i).exists
  refine ⟨b,?_,(uniq _).unique (hb _) init,fun i => (uniq _).unique (hb _) (add _ _ (hb i))⟩
  refine RowMatrix.unary H b (NatPlus.cert jumpRule 6 7 0 5) (NatPlus.cert_matrix _ _ _ _ _)
    (fun i l => by have := NatPlus.cert_slots _ _ _ _ _ _ l; omega)
    (update (fun _ => NatPlus.wObj H) 7 g) (by simp) ?_
  intro i y
  simp (disch := decide) only [NatPlus.cert_real _ _ _ _ _ (jumpReads _ _),update_of_ne,update_self]
  exact ⟨fun t => (uniq i).unique t (hb _),fun e => e.symm ▸ hb _⟩

#print axioms Test.seek
#print axioms iterateGraph
end R5WRead
