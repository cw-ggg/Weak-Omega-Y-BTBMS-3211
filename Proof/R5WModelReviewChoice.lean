import R5WChooseTransfer
import R5WLogicLimits

/-! Only one issued graph is needed at the terminal event. -/
set_option autoImplicit false
set_option maxHeartbeats 1700000
namespace R5WModelReview
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open BoundedDef HullTriangle HeadClock R4Forest R5WDescent R5WChoose
open _root_.OmegaY.PTO.Gap.Thin.Canonical
variable {U E K S L J : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  [LinearOrder E] [LinearOrder K] {C : Events V E} {T : E → Fibre H K S}
  {A : Raw (Tests V)} {k : ℕ} {M : Thin.Model true k V}

/-- The label part of each shift already follows from the table. -/
theorem name_low (w : TableData C T) (e : E) :
    Def V (up {old} (mark (H := H))) (fun z => (T e).name z.1 = ↑z.2) := by
  let Γ := up {old (V := V)} (mark (H := H))
  have t : Term {old} (old (V := V)) := .inl rfl
  have x : Eval V Γ mark (fun z => tag ((T e).name z.1)) := by
    apply w.label.comp (fun z : Old V × O H => (e,z.1))
    rintro _ (rfl|⟨⟨j,hj⟩,rfl⟩)
    · exact t.fst _
    obtain rfl : j = C.code := hj
    exact Term.const (C.code e)
  have y : Eval V Γ mark (fun z => tag (↑z.2 : Label H)) :=
    HullTriangle.next_def (x := fun z : (Old V × O H) × O H => z.1.2) (y := Prod.snd) ((Term.snd _ _).fst _) (Term.snd _ _)
  exact (y.bind (bounded H) x).congr fun z => (strict_tag H).injective.eq_iff (a := (T e).name z.1) (b := ↑z.2)

/- A normalized schedule has no free values at unsuccessful cells. -/
section
variable [LinearOrder (Num V)] [OrderBot (Num V)]

def Output (D : Tails (Num V) (Old V)) (p : Ranking H) (A : Raw (Tests V))
    (T : E → Fibre H K S) (b : E → Label H) (d : E → Num V → Old V) :=
  ∀ e n y, d e n = y ↔ ((greedy D p (T e) (b e)).Reach H A n y ∨
    (¬(∃ v, (T e).candidate D (b e) v) ∧ NatPlus.wObj H = y))
end

variable {F : E → Fibre M.toHeadData K S} {p : Ranking M.toHeadData}

theorem normalize (names : BareRun.Named M.toHeadData)
    (h : letI := numOrder M.toHeadData; KeyDecode.Numbers A)
    {b : E → Label M.toHeadData} (w : Sheet C F b) (s : Traces M F p) :
    letI := numOrder M.toHeadData
    letI := numBot (H := M.toHeadData) h
    ∀ D : Tails (Num V) (Old V), D.admissible = Admissible M.toHeadData →
    ∃ d, Readable C d ∧ Output D p A F b d ∧ ∀ e, (∃ v, (F e).candidate D (b e) v) →
      Best (F e) D p.rank (b e) (d e) ∧ ∀ n, Occurs D p A (F e) (b e) (d e n) := by
  classical
  let H := M.toHeadData
  letI := numOrder H
  letI := numBot (H := H) h
  intro D adm
  obtain ⟨u,r,q⟩ := R5WChoose.choose names h w s D adm
  let ok := fun e => ∃ v, (F e).candidate D (b e) v
  let d := fun e => if ok e then u e else fun _ => NatPlus.wObj H
  have law (e) (a : ok e) : d e = u e := if_pos a
  have bit := ((w.bit h D adm).fst (nat (V := V))).fst (old (V := V))
  refine ⟨d,?_,?_,?_⟩
  · exact ((bit.and r).or (bit.neg.and (eq_old_def (x := fun _ => NatPlus.wObj H)
      (y := Prod.snd) (Term.const _) (Term.snd _ _)))).congr fun z => by
        by_cases a : ok z.1.1 <;> simp [d,ok] at a ⊢ <;> simp [a]
  · intro e n y
    by_cases a : ok e
    · rw [law e a, (q e a).2, or_iff_left (fun t => t.1 a)]
    have no : ¬ (greedy D p (F e) (b e)).Reach H A n y := by
      intro f
      obtain ⟨v,c,_⟩ := hit_bad h p (F e) (b e) y D ⟨n,f⟩
      exact a ⟨v,c⟩
    rw [or_iff_right no,and_iff_right a,show d e = _ from if_neg a]
  intro e a
  rw [law e a]
  exact ⟨(q e a).1,fun n => ⟨n,((q e a).2 n _).mpr rfl⟩⟩

def Limits (M : Thin.Model true k V) (d : E → Num V → Old V) :=
  ∀ t, Nonempty (Set.Iio t) → (∀ g, g < t → ∃ u, g < u ∧ u < t) →
    (∀ g, g < t → Admissible M.toHeadData (d g)) →
    (∀ i, ∃ y, Fusion.Graph (fun g : Set.Iio t => d g.val) i y) →
    R5WLogic.LocalCase M (fun g : Set.Iio t => d g.val)

theorem Limits.closed (names : BareRun.Named M.toHeadData) {d : E → Num V → Old V}
    (l : Limits M d) : ClosedAtLimits M.toHeadData d := by
  intro t ne many rows v read
  rcases l t ne many rows (fun i => ⟨_,read i⟩) with s|⟨B,⟨f⟩,r⟩|⟨_,D,_,_,mj,sj,mx,r⟩
  · exact R5WLogic.close_sample M s v read
  · obtain ⟨e,a⟩ := f.uniform M names r (fun i => ⟨_,read i⟩)
    have eq : d e.val = v := funext fun i => Fusion.graph_unique
      (d := fun g : Set.Iio t => d g.val) ⟨e,fun g l => congrFun (a g l) i⟩ (read i)
    exact eq ▸ rows _ e.property
  exact R5WLogic.first_sequence M D mj sj mx v fun i y => (r i y).trans
    ⟨fun q => Fusion.graph_unique (read i) q,fun e => e ▸ read i⟩

section
variable [LinearOrder (Num V)] [OrderBot (Num V)]

def Pick (D : Tails (Num V) (Old V)) (p : Ranking H) (A : Raw (Tests V))
    (T : E → Fibre H K S) (kept : O H → E → Prop) (e : E) (y : Old V) :=
  (∃ b, (T e).leastBad D b ∧ Occurs D p A (T e) b y) ∨
    ∃ a, kept a e ∧ Occurs D p A (T e) ↑a y

end

omit [LinearOrder E] in
theorem pick_eq (h : letI := numOrder H; KeyDecode.Numbers A) (rank : Ranking H)
    (kept : O H → E → Prop) (b : E → Label H) :
    letI := numOrder H
    letI := numBot (H := H) h
    ∀ D, (∀ e, (∃ a v, (T e).candidate D a v) → (T e).leastBad D (b e)) →
      Pick D rank A T kept = Taken D rank A T b kept := by
  letI := numOrder H
  letI := numBot (H := H) h
  intro D low
  funext e x
  apply propext
  refine or_congr ?_ Iff.rfl
  constructor
  · rintro ⟨a,s,r⟩
    obtain ⟨y,v,c,z⟩ := s.1
    have f := low e ⟨a,v,c⟩
    obtain ⟨t,m⟩ := f.1
    have eq := le_antisymm (s.2 _ t m) (f.2 a y ⟨v,c,z⟩)
    exact eq ▸ r
  intro r
  obtain ⟨v,c,_⟩ := hit_bad h rank (T e) (b e) x D r
  exact ⟨_,low e ⟨_,v,c⟩,r⟩

variable [LinearOrder S]

/-- Only members with equal names can be competitors for a replacement. -/
theorem picked (names : BareRun.Named M.toHeadData)
    (h : letI := numOrder M.toHeadData; KeyDecode.Numbers A)
    (w : TableData C F) (s : Traces M F p)
    (size : ∀ e x y, (F e).member x → (F e).member y → (F e).name x = (F e).name y →
      p.rank x ≤ p.rank y → (F e).size x ≤ (F e).size y) :
    letI := numOrder M.toHeadData
    letI := numBot (H := M.toHeadData) h
    ∀ D : Tails (Num V) (Old V), D.admissible = Admissible M.toHeadData →
    ∀ kept e x, Pick D p A F kept e x → (F e).selected D x := by
  letI := numOrder M.toHeadData
  letI := numBot (H := M.toHeadData) h
  intro D adm kept e x hit
  have one (a) (b : Occurs D p A (F e) a x) : (F e).selected D x := by
    obtain ⟨v,c,_⟩ := hit_bad h p _ _ _ D b
    obtain ⟨d,_,opt⟩ := R5WChoose.choose names h (Sheet.fixed (w.pool a)) s D adm
    obtain ⟨best,r⟩ := opt e ⟨v,c⟩
    obtain ⟨n,f⟩ := b
    rw [← (r n x).mp f]
    obtain ⟨mem,label⟩ := best.valid.2.1 n
    refine ⟨_,n,by rw [label]; exact best.valid,rfl,?_⟩
    rw [label]
    rintro y ⟨u,ok,rfl⟩ before
    exact size e _ _ mem (ok.2.1 _).1 (label.trans (ok.2.1 _).2.symm)
      (best.min _ _ ⟨_,ok,rfl⟩ before)
  exact hit.elim (fun ⟨_,_,b⟩ => one _ b) fun ⟨_,_,b⟩ => one _ b
end R5WModelReview
