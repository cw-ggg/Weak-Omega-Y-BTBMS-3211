import R5HighPayWindows

/-! 沿用 `R5HighFuseTransfer` 的融合论证，以 `Clock` 的字典序归纳和 `Events.order`
    上的严格前段替代全部 `Stamped` 调用。 -/
set_option autoImplicit false
namespace R5HighPay
open R5HighFuse (Base)
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin OmegaY.PTO.Gap.Reduct
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second Function
open BoundedDef HullTriangle HeadClock R4Forest Fusion R5WDescent
open _root_.OmegaY.PTO.Gap.Thin.Canonical
variable {n : ℕ} {U E K S : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  [LinearOrder E] {C : Events V E} {A : Raw (Tests V)} {d : E → Num V → Old V}

theorem propagate (B : Base H)
    (p : Ranking H)
    {A : Raw (Tests V)} (h : letI := numOrder H; KeyDecode.Numbers A)
    (m : Clock H C n) {L K S : Type} [LinearOrder K] :
    letI := numOrder H
    letI := numBot (H := H) h
    ∀ (s : Schedule E (Num V) (Old V) L K S (Lex (O H × O H))),
    s.rank = p.rank → s.D.admissible = Admissible H → Readable C s.output →
    Limits H s.output (fun g => Best (s.table g) s.D s.rank s.label (s.output g)) →
    Def V {C.code} (fun t => ∃ v, (s.table t).candidate s.D s.label v) →
    (∀ t, (∀ g, ¬g < t) → ∃ v, (s.table t).candidate s.D s.label v) →
    (∀ g t, g < t → (∀ u, u < t → u ≤ g) →
      Best (s.table g) s.D s.rank s.label (s.output g) →
      (s.table t).candidate s.D s.label (s.output g)) →
    (∀ t, Nonempty (Set.Iio t) → (∀ g, g < t → ∃ u, g < u ∧ u < t) →
      (∀ g, g < t → Best (s.table g) s.D s.rank s.label (s.output g)) →
      Nonempty (Limit (fun g : Set.Iio t => s.table g.val) (s.table t) (s.earlier t))) →
    ∀ t, s.Good t := by
  letI := numOrder H
  letI := numBot (H := H) h
  intro s rank adm w trace bit start move limit
  have small : Def V {C.code} s.Good := by
    have prior := w.improves_def p
    rw [← rank] at prior
    exact (bit.and prior).congr fun t => and_congr
      ⟨s.choose t,fun b => ⟨_,b.valid⟩⟩ Iff.rfl
  apply m.induction small
  intro t ih
  refine s.progress t ?_ ih
  by_cases e : ∀ g, ¬g < t
  · exact .first e (start t e)
  by_cases last : ∃ g, g < t ∧ ∀ u, u < t → u ≤ g
  · obtain ⟨g,gt,endAt⟩ := last
    exact .succ g gt endAt (move g t gt endAt)
  have many : ∀ g, g < t → ∃ u, g < u ∧ u < t := by
    intro g gt
    by_contra no
    exact last ⟨g,gt,fun u ut => le_of_not_gt fun l => no ⟨u,l,ut⟩⟩
  obtain ⟨g,gt⟩ := not_forall.mp e
  letI : Nonempty (Set.Iio t) := ⟨⟨g,not_not.mp gt⟩⟩
  obtain ⟨lim⟩ := limit t inferInstance many (fun u ut => (ih u ut).1)
  obtain ⟨before,r⟩ := before H w t
  refine .limit A.S ⟨?_,lim,?_⟩
  · rw [rank]
    exact r.history B.names p h
  intro total
  rw [adm]
  choose v read using fun i => (total i).exists
  exact ⟨v,trace.close B w t inferInstance many (fun g l => (ih g l).1) v read,read⟩

variable [LinearOrder K]

theorem initial (B : Base H)
    (h : letI := numOrder H; KeyDecode.Numbers A)
    {T : E → Fibre H K S} (c : Carrier T) (cuts : Cursors H T)
    {β : E → Label H} (m : Clock H C n) (b : FirstNames H C β)
    (p : Ranking H) :
    letI := numOrder H
    letI := numBot (H := H) h
    ∀ (D : Tails (Num V) (Old V)), D.admissible = Admissible H →
    Initial C c β D p d →
    Limits H d (fun g => Best (T g) D p.rank (β g) (d g)) →
    (∀ t, (∀ u, ¬u < t) → ∃ a v, (T t).candidate D a v) →
    (∀ u t, u < t → (∀ g, g < t → g ≤ u) → Shift (T u) (T t) (β u)) →
    ∀ t, (T t).leastBad D (β t) ∧ Best (T t) D p.rank (β t) (d t) ∧
      (∀ n, c.chosen t (d t n)) ∧ ∀ g, g < t → Ahead p.rank β d t g := by
  letI := numOrder H
  letI := numBot (H := H) h
  intro D adm q tr start move
  have pr := priority p h D (by rw [adm]; exact fun _ x => x)
  have small : Def V {C.code} (fun t => (T t).leastBad D (β t) ∧
      Best (T t) D p.rank (β t) (d t) ∧ (∀ n, c.chosen t (d t n)) ∧
      ∀ g, g < t → Ahead p.rank β d t g) := by
    apply (q.bit.and (recorded b q.read p)).congr
    intro t
    constructor
    · rintro ⟨ok,prior⟩
      obtain ⟨low,best,sel⟩ := q.choose t ok
      exact ⟨low,best,sel,prior⟩
    exact fun ⟨_,best,_,prior⟩ => ⟨⟨_,_,best.valid⟩,prior⟩
  apply m.induction small
  intro t ih
  by_cases first : ∀ g, ¬g < t
  · obtain ⟨least,best,sel⟩ := q.choose t (start t first)
    exact ⟨least,best,sel,fun g l => (first g l).elim⟩
  by_cases last : ∃ u, u < t ∧ ∀ g, g < t → g ≤ u
  · obtain ⟨u,ut,prior⟩ := last
    obtain ⟨_,best,sel,prev⟩ := ih u ut
    have mem (n) : (T t).member (d u n) := by
      apply c.full _ ⟨⟨u,ut⟩⟩
      intro g gt
      rcases (prior g gt).eq_or_lt with rfl|l
      · exact sel n
      exact c.earlier _ _ (best.valid.2.1 n).1 _ l
    have moved := (move _ _ ut prior).moved h adm best.valid mem
    obtain ⟨j,_,v,cand,_⟩ := moved.tail
    obtain ⟨least,new,picked⟩ := q.choose t ⟨_,v,cand⟩
    obtain ⟨le,keep⟩ := moved.initial least
    refine ⟨least,new,picked,fun g gt => ?_⟩
    rcases (prior g gt).eq_or_lt with rfl|l
    · exact ⟨le,fun rev => new.improves (keep (le_antisymm le rev))⟩
    obtain ⟨before,imp⟩ := prev _ l
    refine ⟨le.trans before,fun rev => ?_⟩
    exact pr.compose new.valid.1 best.valid.1
      (new.improves (keep (le_antisymm le (before.trans rev)))) (imp (rev.trans le))
  have many : ∀ g, g < t → ∃ u, g < u ∧ u < t := by
    intro g gt
    by_contra no
    exact last ⟨g,gt,fun u ut => le_of_not_gt fun l => no ⟨u,l,ut⟩⟩
  obtain ⟨g,ng⟩ := not_forall.mp first
  have gt : g < t := not_not.mp ng
  letI : Nonempty (Set.Iio t) := ⟨⟨g,gt⟩⟩
  have prior : Def V {C.code} (fun u => u < t) :=
    R5HighPay.prior C t
  obtain ⟨u,ut,mn⟩ := leastValue (C := C) prior ⟨g,gt⟩ b.small
  have low (z) (zt : z < t) : β u ≤ β z :=
    le_of_not_gt fun l => (mn z zt).not_gt ((b.strict _ _).mpr l)
  let j : Set.Iio t := ⟨u,ut⟩
  let J := Set.Ici j
  have same (z : J) : β z.val.val = β u := by
    refine le_antisymm ?_ (low _ z.val.property)
    rcases (show u ≤ z.val.val from z.property).eq_or_lt with e|l
    · exact (congrArg β e.symm).le
    exact ((ih _ z.val.property).2.2.2 u l).1
  have improve (x y : J) (le : x ≤ y) : Improves p.rank (d y.val.val) (d x.val.val) := by
    rcases le.eq_or_lt with rfl|l
    · exact fun _ _ => le_rfl
    exact ((ih _ y.val.property).2.2.2 _ l).2 ((same x).trans (same y).symm).le
  obtain ⟨before,read⟩ := before H q.read t
  obtain ⟨F,readF⟩ := read.tail H j
  obtain ⟨lim⟩ := cuts.limit h c t inferInstance many d (fun z l => (ih z l).2.2.1)
  letI : Nonempty J := ⟨⟨j,le_rfl⟩⟩
  have old (z : J) : (T z.val.val).candidate D (β u) (d z.val.val) := by
    rw [← same z]
    exact (ih _ z.val.property).2.1.valid
  have hist := readF.history B.names p h improve
  choose v readV using fun n => (hist.total n).exists
  have ad : Admissible H v := by
    apply tr.close B q.read t inferInstance many (fun z l => (ih z l).2.1)
    intro n
    obtain ⟨k,eq⟩ := readV n
    exact ⟨k.val,fun z l => eq ⟨z,k.property.trans l⟩ l⟩
  have cand := hist.candidate (tailLimit lim j) old readV (show D.admissible v by rw [adm]; exact ad)
  have imp := hist.improves readV
  obtain ⟨least,new,picked⟩ := q.choose t ⟨_,v,cand⟩
  have le : β t ≤ β u := least.2 _ _ ⟨v,cand,rfl⟩
  refine ⟨least,new,picked,fun z zt => ⟨le.trans (low _ zt),fun rev => ?_⟩⟩
  have e := le_antisymm le ((low z zt).trans rev)
  have nv := new.improves (v := v) (by rw [e]; exact cand)
  rcases le_or_gt u z with l|l
  · exact pr.compose new.valid.1 cand.1 nv (imp ⟨⟨z,zt⟩,l⟩)
  have vu := pr.compose new.valid.1 cand.1 nv (imp ⟨j,le_rfl⟩)
  exact pr.compose new.valid.1 (ih u ut).2.1.valid.1 vu
    (((ih u ut).2.2.2 z l).2 (rev.trans le))

variable [LinearOrder S]

/-- 对固定的正名在相邻切用发送者，在极限切用终值迹。 -/
theorem special (B : Base H) (h : letI := numOrder H; KeyDecode.Numbers A)
    {T : E → Fibre H K S} (c : Carrier T) (cuts : Cursors H T)
    {β : E → Label H} (m : Clock H C n) (p : Ranking H) (a : O H) :
    letI := numOrder H
    letI := numBot (H := H) h
    ∀ (D : Tails (Num V) (Old V)), D.admissible = Admissible H →
    (∀ e, (T e).leastBad D (β e)) →
    ∀ q : Local C c β D p a, Limits H q.out (fun g => Best (T g) D p.rank ↑a (q.out g)) →
    (∀ f, (∀ u, ¬u < f) → ∃ v, (T f).candidate D ↑a v) →
    ∀ e, Best (T e) D p.rank (↑a) (q.out e) := by
  letI := numOrder H
  letI := numBot (H := H) h
  intro D adm firstBad q win start e
  let s : Schedule E (Num V) (Old V) (Label H) K S (Lex (O H × O H)) :=
    ⟨T,D,p.rank,priority p h D (by rw [adm]; exact fun _ x => x),↑a,q.out,q.choose⟩
  refine (propagate B p h m s rfl adm q.read win (q.pool.bit H h D adm) start ?_ ?_ e).1
  · intro u t l prev best
    have mem : ∀ n, (T t).member (q.out u n) := by
      intro n
      apply c.full _ ⟨⟨u,l⟩⟩
      intro z le
      rcases (prev z le).eq_or_lt with rfl|lt
      · exact q.chosen _ best n
      exact c.earlier _ _ (best.valid.2.1 n).1 _ lt
    have moved := (q.change u t l prev).moved h adm best.valid mem
    exact moved.special (firstBad t) (fun n => q.sender _ _ l prev _
      (q.chosen _ best n) (best.valid.2.1 n).2)
  intro t ne many ih
  exact cuts.limit h c t ne many q.out (fun u l => q.chosen _ (ih u l))

#print axioms initial
#print axioms special
end R5HighPay
