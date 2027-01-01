import R5ZHZYCoverPool
/-! 给实切上的贪心图与逐项极限图取旧迹即可。重用 R5WChoose、R5WModelReviewChoice。 -/
set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace R5ZHZYCover.Choice
open R5WModelReview
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open BoundedDef HullTriangle HeadClock R4Forest R5WDescent R5WChoose
open _root_.OmegaY.PTO.Gap.Thin.Canonical
variable {U E K S L J : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  [LinearOrder E] [LinearOrder K] {C : Events V E} {T : E → Fibre H K S}
  {A : Raw (Tests V)}


variable {F : E → Fibre H K S} {p : Ranking H}

def Trace (F : E → Fibre H K S) (p : Ranking H) (A : Raw (Tests V))
    (h : letI := numOrder H; KeyDecode.Numbers A) :=
  letI := numOrder H
  letI := numBot (H := H) h
  ∀ D : Tails (Num V) (Old V), D.admissible = Admissible H →
    ∀ e a (d : Num V → Old V), (∀ i y, (greedy D p (F e) a).Reach H A i y ↔ d i = y) →
      Admissible H d

theorem choose (names : BareRun.Named H)
    (h : letI := numOrder H; KeyDecode.Numbers A)
    {β : E → Label H} (w : Sheet C F β) (s : Trace F p A h) :
    letI := numOrder H
    letI := numBot (H := H) h
    ∀ (D : Tails (Num V) (Old V)), D.admissible = Admissible H →
    ∃ d, Readable C d ∧ ∀ e, (∃ v, (F e).candidate D (β e) v) →
      Best (F e) D p.rank (β e) (d e) ∧
      (∀ n y, (greedy D p (F e) (β e)).Reach H A n y ↔ d e n = y) := by
  letI := numOrder H
  letI := numBot (H := H) h
  intro D adm
  obtain ⟨d,read,q⟩ := w.schedule names h p D adm
  refine ⟨d,read,fun e b => ?_⟩
  obtain ⟨f,_,_,k⟩ := q e b
  exact ⟨k (s D adm e (β e) _ f),f⟩

theorem normalize (names : BareRun.Named H)
    (h : letI := numOrder H; KeyDecode.Numbers A)
    {b : E → Label H} (w : Sheet C F b) (s : Trace F p A h) :
    letI := numOrder H
    letI := numBot (H := H) h
    ∀ D : Tails (Num V) (Old V), D.admissible = Admissible H →
    ∃ d, Readable C d ∧ Output D p A F b d ∧ ∀ e, (∃ v, (F e).candidate D (b e) v) →
      Best (F e) D p.rank (b e) (d e) ∧ ∀ n, Occurs D p A (F e) (b e) (d e n) := by
  classical
  let H := H
  letI := numOrder H
  letI := numBot (H := H) h
  intro D adm
  obtain ⟨u,r,q⟩ := Choice.choose names h w s D adm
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

variable [LinearOrder S]

/-- Only members with equal names can be competitors for a replacement. -/
theorem picked (names : BareRun.Named H)
    (h : letI := numOrder H; KeyDecode.Numbers A)
    (w : TableData C F) (s : Trace F p A h)
    (size : ∀ e x y, (F e).member x → (F e).member y → (F e).name x = (F e).name y →
      p.rank x ≤ p.rank y → (F e).size x ≤ (F e).size y) :
    letI := numOrder H
    letI := numBot (H := H) h
    ∀ D : Tails (Num V) (Old V), D.admissible = Admissible H →
    ∀ kept e x, Pick D p A F kept e x → (F e).selected D x := by
  letI := numOrder H
  letI := numBot (H := H) h
  intro D adm kept e x hit
  have one (a) (b : Occurs D p A (F e) a x) : (F e).selected D x := by
    obtain ⟨v,c,_⟩ := hit_bad h p _ _ _ D b
    obtain ⟨d,_,opt⟩ := Choice.choose names h (Sheet.fixed (w.pool a)) s D adm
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
end R5ZHZYCover.Choice
