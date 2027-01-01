import R5ZHZYCoverClosed
/-! 将 R5WDescentNames、Events、Terminal、Initial 的两次选列移至 Bare.Ground。
保留实际切的戳、可定义性和极限旧图条件。 -/
set_option autoImplicit false
set_option maxHeartbeats 2800000
namespace R5ZHZYCover.Ground
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin OmegaY.PTO.Gap.Reduct
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second Function
open BoundedDef HullClosure HullTriangle HeadClock
open _root_.OmegaY.PTO.Gap.Thin.Canonical
open R5WDescent
variable {U E K S : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  [LinearOrder E] {C : Events V E} {A : Raw (Tests V)} {d : E → Num V → Old V}
theorem boundSlots (M : Bare.Ground V) (names : BareRun.Named M.toHeadData)
    (s : Slots M.toHeadData) {d : Num V → Old V} (adm : Admissible M.toHeadData d) :
    ∃ z : O M.toHeadData, ∀ n j a, s.atSlot (d n) j a → a < z := by
  let H := M.toHeadData
  letI := numOrder H
  obtain ⟨g,rep⟩ := adm
  obtain ⟨A,h,law,mix,_⟩ := names.arithmetic
  obtain ⟨proj⟩ := EdgeCode.projections names.frame A h.zero h.succ law mix
  obtain ⟨ls⟩ := HullCatalog.listings H M.hc M.vl
  let C : Resources H A := ⟨ls,proj,M.no⟩
  have projL : Calc H {nat} A.left :=
    (Def.entry (Term.const proj.l) ((show Term {nat} (nat (V := V)) from .inl rfl).fst nat)
      (Term.snd _ _)).congr fun _ => (proj.left _ _).trans ((A.fst_graph _ _).trans eq_comm)
  have projR : Calc H {nat} A.right :=
    (Def.entry (Term.const proj.r) ((show Term {nat} (nat (V := V)) from .inl rfl).fst nat)
      (Term.snd _ _)).congr fun _ => (proj.right _ _).trans ((A.snd_graph _ _).trans eq_comm)
  let get := fun (k : Num V) (a : O H) => s.atSlot (d (A.left k)) (A.right k) a
  have small : Def V (up {nat} mark) (fun z => get z.1 z.2) := by
    refine Eval.useNum (H := H) (projL.fst mark) (S := fun z =>
      s.atSlot (d z.2) (A.right z.1.1) z.1.2) ?_
    refine Eval.useNum (H := H) ((projR.fst mark).fst nat) (S := fun z =>
      s.atSlot (d z.1.2) z.2 z.1.1.2) ?_
    let Γ := up {nat (V := V)} (mark (H := H))
    refine Eval.bind (rep.eval (n := fun z : ((Num V × O H) × Num V) × Num V => z.1.2) ((Term.snd Γ nat).fst nat)) (olds H)
      (S := fun z => s.atSlot z.2 z.1.2 z.1.1.1.2) ?_
    exact s.read (Term.snd _ _) ((Term.snd _ _).fst old)
      ((((Term.snd {nat} mark).fst nat).fst nat).fst old)
  let Q := fun (k : Num V) (z : Cut H) => ∀ a : O H, get k a → a.val < z.val
  have defn : Def V (up {nat} label) (fun z => Q z.1 z.2) := by
    let Γ := up {nat (V := V)} (label (H := H))
    have t : Def V (up Γ mark) (fun z => get z.1.1 z.2) := by
      apply small.comp (fun z : (Num V × Cut H) × O H => (z.1.1,z.2))
      rintro _ (rfl|⟨⟨j,hj⟩,rfl⟩)
      · exact Term.snd _ _
      obtain rfl : j = nat := hj
      exact ((show Term {nat} (nat (V := V)) from .inl rfl).fst label).fst mark
    exact (t.imp (Def.mem (Term.snd Γ mark) ((Term.snd _ _).fst mark))).all (bounded H)
  have total (k : Num V) : ∃ z, Q k z := by
    by_cases e : ∃ a, get k a
    · obtain ⟨a,ha⟩ := e
      obtain ⟨x,xlo,hx⟩ := (chart H).lim _ (max_lt (gamma_lt H) a.property)
      obtain ⟨lo,lt⟩ := max_lt_iff.mp hx
      exact ⟨⟨x,lo,xlo⟩,fun b hb => (s.single _ _ _ _ ha hb) ▸ lt⟩
    obtain ⟨x,xlo,hx⟩ := (chart H).lim _ (gamma_lt H)
    exact ⟨⟨x,hx,xlo⟩,fun a ha => (e ⟨a,ha⟩).elim⟩
  obtain ⟨z,hz⟩ := C.bound Q defn total (fun _ _ _ le q a ha => lt_of_lt_of_le (q a ha) le)
  refine ⟨⟨z.val,z.property.2⟩, fun n j a ha => hz (A.pair n j) a ?_⟩
  simpa only [get,A.left_pair,A.right_pair] using ha

theorem issueAbove (M : Bare.Ground V) (names : BareRun.Named M.toHeadData)
    (s : Slots M.toHeadData) {d : Num V → Old V} {g : Old V}
    (rep : Represents M.toHeadData g d) (b : O M.toHeadData) :
    ∃ a, Issued M.toHeadData a g ∧ b < a ∧
      ∀ n j t, s.atSlot (d n) j t → t < a := by
  obtain ⟨z,hz⟩ := Ground.boundSlots M names s ⟨g,rep⟩
  obtain ⟨c,hc⟩ := HullCatalog.all_covered _ M.vl g
  have step := (combine_lo c (max b z)).2
  exact ⟨_,⟨_,_,hc,rfl⟩,(le_max_left _ _).trans_lt step,
    fun n j t l => (hz n j t l).trans ((le_max_right _ _).trans_lt step)⟩


open R4Forest Fusion
theorem propagate (M : Bare.Ground V) (names : BareRun.Named M.toHeadData)
    (p : Ranking M.toHeadData)
    {A : Raw (Tests V)} (h : letI := numOrder M.toHeadData; KeyDecode.Numbers A)
    (m : Stamped C) {L K S : Type} [LinearOrder K] :
    letI := numOrder M.toHeadData
    letI := numBot (H := M.toHeadData) h
    ∀ (s : Schedule E (Num V) (Old V) L K S (Lex (O M.toHeadData × O M.toHeadData))),
    s.rank = p.rank → s.D.admissible = Admissible M.toHeadData → Readable C s.output →
    ClosedAtLimits M.toHeadData s.output →
    Def V {C.code} (fun t => ∃ v, (s.table t).candidate s.D s.label v) →
    (∀ t, (∀ g, ¬g < t) → ∃ v, (s.table t).candidate s.D s.label v) →
    (∀ g t, g < t → (∀ u, u < t → u ≤ g) →
      Best (s.table g) s.D s.rank s.label (s.output g) →
      (s.table t).candidate s.D s.label (s.output g)) →
    (∀ t, Nonempty (Set.Iio t) → (∀ g, g < t → ∃ u, g < u ∧ u < t) →
      (∀ g, g < t → Best (s.table g) s.D s.rank s.label (s.output g)) →
      Nonempty (Limit (fun g : Set.Iio t => s.table g.val) (s.table t) (s.earlier t))) →
    ∀ t, s.Good t := by
  let H := M.toHeadData
  letI := numOrder H
  letI := numBot (H := H) h
  intro s rank adm w closed bit start move limit
  have small : Def V {C.code} s.Good := by
    have prior := w.improves_def p
    rw [← rank] at prior
    exact (bit.and prior).congr fun t => and_congr
      ⟨s.choose t,fun b => ⟨_,b.valid⟩⟩ Iff.rfl
  apply m.induction H small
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
  obtain ⟨B,r⟩ := w.before H m t
  refine .limit A.S ⟨?_,lim,?_⟩
  · rw [rank]
    exact r.history names p h
  intro total
  rw [adm]
  choose v read using fun i => (total i).exists
  exact ⟨v,closed t inferInstance many (fun g l => by
    rw [← adm]; exact (ih _ l).1.valid.1) v read,read⟩

theorem retained (M : Bare.Ground V) (names : BareRun.Named M.toHeadData)
    {T : E → Fibre M.toHeadData K S} {c : Carrier T} {slots : Slots M.toHeadData}
    {β : E → Label M.toHeadData} (m : Stamped C) (R : Register C c slots β)
    (last : E) (top : ∀ e, e ≤ last) {d : Num V → Old V}
    (ad : Admissible M.toHeadData d) (sel : ∀ n, c.chosen last (d n)) :
    ∃ a g, Issued M.toHeadData a g ∧ Represents M.toHeadData g d ∧ zero M.toHeadData < a ∧
      (∀ n j t, slots.atSlot (d n) j t → t < a) ∧ (∀ e, R.kept a e) ∧
      ∀ e n, c.chosen e (d n) ∧ (T e).name (d n) < ↑a := by
  obtain ⟨g,rep⟩ := ad
  obtain ⟨a,ticket,positive,high⟩ := Ground.issueAbove M names slots rep (zero M.toHeadData)
  have active (e : E) (n) : c.chosen e (d n) ∧ (T e).name (d n) < ↑a := by
    have pick : c.chosen e (d n) := by
      rcases (top e).lt_or_eq with l|rfl
      · exact c.earlier _ _ (c.subset _ _ (sel n)) _ l
      exact sel n
    refine ⟨pick,?_⟩
    rcases R.frozen e _ pick with b|⟨j,t,u,v⟩
    · rw [b]; exact WithBot.bot_lt_coe _
    rw [v]; exact WithBot.coe_lt_coe.mpr (high _ _ _ u)
  refine ⟨a,g,ticket,rep,positive,high,?_,active⟩
  apply m.induction M.toHeadData (R.small a)
  intro e ih
  obtain ⟨q,l⟩ := active e (BareNumbers.numbers M.toHeadData).zero
  exact R.check _ _ _ ticket positive rep high e ih ((R.floor _ _ q).trans_lt l) (active e)


variable [LinearOrder K] [LinearOrder S]
theorem terminal (M : Bare.Ground V) (names : BareRun.Named M.toHeadData)
    (h : letI := numOrder M.toHeadData; KeyDecode.Numbers A)
    {T : E → Fibre M.toHeadData K S} {c : Carrier T} {slots : Slots M.toHeadData}
    {β : E → Label M.toHeadData} (m : Stamped C) (R : Register C c slots β)
    (cuts : Cursors M.toHeadData T) (p : Ranking M.toHeadData)
    (last : E) (top : ∀ e, e ≤ last)
    (spent : ∀ r, (T last).member r → (T last).name r = ⊥) :
    letI := numOrder M.toHeadData
    letI := numBot (H := M.toHeadData) h
    ∀ (D : Tails (Num V) (Old V)), D.admissible = Admissible M.toHeadData →
    (∀ e, (T e).leastBad D (β e)) →
    (∀ a, (∀ e, R.kept a e) → ∃ q : Local C c β D p a, ClosedAtLimits M.toHeadData q.out) →
    (∀ d : Num V → Old V, Admissible M.toHeadData d → StrictAnti ((T last).key ∘ d) →
      ∀ a g, Issued M.toHeadData a g → Represents M.toHeadData g d → zero M.toHeadData < a →
      (∀ n j t, slots.atSlot (d n) j t → t < a) → (∀ e, R.kept a e) →
      (∀ e n, c.chosen e (d n) ∧ (T e).name (d n) < ↑a) →
      ∀ f, (∀ u, ¬u < f) → ∃ v, (T f).candidate D ↑a v) →
    ¬ ∃ d, Admissible M.toHeadData d ∧ (∀ n, c.chosen last (d n)) ∧
      StrictAnti ((T last).key ∘ d) := by
  let H := M.toHeadData
  letI := numOrder H
  letI := numBot (H := H) h
  rintro D adm firstBad data readback ⟨d,ad,sel,desc⟩
  obtain ⟨a,g,ticket,rep,pos,high,all,active⟩ := Ground.retained M names m R last top ad sel
  obtain ⟨q,closed⟩ := data a all
  let s : Schedule E (Num V) (Old V) (Label H) K S (Lex (O H × O H)) :=
    ⟨T,D,p.rank,priority p h D (by rw [adm]; exact fun _ x => x),↑a,q.out,q.choose⟩
  have good : s.Good last := by
    refine Ground.propagate M names p h m s rfl adm q.read closed (q.pool.bit H h D adm)
      (readback d ad desc a g ticket rep pos high all active) ?_ ?_ last
    · intro u e l prev best
      have mem : ∀ n, (T e).member (q.out u n) := by
        intro n
        apply c.full _ ⟨⟨u,l⟩⟩
        intro t le
        rcases (prev t le).eq_or_lt with rfl|lt
        · exact q.chosen _ best n
        exact c.earlier _ _ (best.valid.2.1 n).1 _ lt
      have moved := (q.change u e l prev).moved h adm best.valid mem
      exact moved.special (firstBad e) (fun n => q.sender _ _ l prev _
        (q.chosen _ best n) (best.valid.2.1 n).2)
    intro e ne many ih
    exact cuts.limit h c e ne many q.out (fun u l => q.chosen _ (ih u l))
  obtain ⟨mem,eq⟩ := good.1.valid.2.1 ⊥
  exact WithBot.coe_ne_bot (eq.symm.trans (spent _ mem))

omit [LinearOrder S] in
theorem initial (M : Bare.Ground V) (names : BareRun.Named M.toHeadData)
    (closed : ClosedAtLimits M.toHeadData d) (h : letI := numOrder M.toHeadData; KeyDecode.Numbers A)
    {T : E → Fibre M.toHeadData K S} (c : Carrier T) (cuts : Cursors M.toHeadData T)
    {β : E → Label M.toHeadData} (m : Stamped C) (b : FirstNames M.toHeadData C β)
    (p : Ranking M.toHeadData) :
    letI := numOrder M.toHeadData
    letI := numBot (H := M.toHeadData) h
    ∀ (D : Tails (Num V) (Old V)), D.admissible = Admissible M.toHeadData →
    Initial C c β D p d →
    (∀ t, (∀ u, ¬u < t) → ∃ a v, (T t).candidate D a v) →
    (∀ u t, u < t → (∀ g, g < t → g ≤ u) → Shift (T u) (T t) (β u)) →
    ∀ t, (T t).leastBad D (β t) ∧ Best (T t) D p.rank (β t) (d t) ∧
      (∀ n, c.chosen t (d t n)) ∧ ∀ g, g < t → Ahead p.rank β d t g := by
  let H := M.toHeadData
  letI := numOrder H
  letI := numBot (H := H) h
  intro D adm q start move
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
  apply m.induction H small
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
    (Def.mem (.inl rfl : Term {C.code} C.code) (Term.const (C.code t))).congr fun u => m u t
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
  obtain ⟨B,read⟩ := q.read.before H m t
  obtain ⟨F,readF⟩ := read.tail H j
  obtain ⟨lim⟩ := cuts.limit h c t inferInstance many d (fun z l => (ih z l).2.2.1)
  letI : Nonempty J := ⟨⟨j,le_rfl⟩⟩
  have old (z : J) : (T z.val.val).candidate D (β u) (d z.val.val) := by
    rw [← same z]
    exact (ih _ z.val.property).2.1.valid
  have hist := readF.history names p h improve
  choose v readV using fun n => (hist.total n).exists
  have ad : Admissible H v := by
    apply closed t inferInstance many (fun z l => by rw [← adm]; exact (ih z l).2.1.valid.1)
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

end R5ZHZYCover.Ground
