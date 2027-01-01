import R5ZHZYScanCollect
set_option autoImplicit false
set_option maxHeartbeats 4600000
namespace R5ZHZYScan
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open BoundedDef HullTriangle HeadClock R4Forest R5WDescent R5WChoose R5WModelReview
open _root_.OmegaY.PTO.Gap.Thin.Canonical
noncomputable section
variable {U E K S : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  [LinearOrder E] [LinearOrder K] {A : Raw (Tests V)}
open OneY.PairPTO.ACA.Second.Formula
variable {n : ℕ} {C : Events V E} {P : Old V → Old V → Prop}
theorem collectOld (M : Bare.Ground V) (levels : Bare.Global M.toHeadData n) (large : 1 < n) (names : BareRun.Named M.toHeadData)
    {P : Old V → Old V → Prop} (p : Def V (up {old} old) (fun z => P z.1 z.2)) (b : Old V) :
    ∃ u : Old V, ∀ y, Mem (part V) y b → (∃ z, P y z) → ∃ z, Mem (part V) z u ∧ P y z := by
  let R := fun x y => ∃ v w : Old V, v.val = x ∧ w.val = y ∧ P v w
  have sm : R5WLogic.Small V R := by
    intro X Γ x y a d
    refine exOld M.toHeadData ?_
    intro Y Δ π m v e
    refine exOld M.toHeadData ?_
    intro Z Θ ρ n w f
    refine (Def.eq (n.term e) ((m.trans n).term a)).and ((Def.eq f ((m.trans n).term d)).and ?_)
    apply p.comp (fun z => (v (ρ z),w z))
    rintro _ (rfl|⟨⟨j,hj⟩,rfl⟩)
    · exact f
    obtain rfl : j = old := hj
    exact n.term e
  obtain ⟨u,q⟩ := collect_set M levels large names b R sm
  refine ⟨u,?_⟩
  rintro y m ⟨z,hz⟩
  obtain ⟨_,k,v,w,e,rfl,r⟩ := q y.val m ⟨_,(M.old _).mp z.property,y,z,rfl,rfl,hz⟩
  exact ⟨w,k,(Subtype.ext e : v = y) ▸ r⟩

def Edge (B : Fibre H K S) (a : Label H) (x y : Old V) :=
  (B.member y ∧ B.name y = a) ∧ B.key y < B.key x

theorem witness_bound (M : Bare.Ground V) (levels : Bare.Global M.toHeadData n) (large : 1 < n) (names : BareRun.Named M.toHeadData)
    (h : letI := numOrder M.toHeadData; KeyDecode.Numbers A)
    {T : E → Fibre M.toHeadData K S} {β : E → Label M.toHeadData} (w : Sheet C T β)
    (e : E) (b : Old V) :
    letI := numOrder M.toHeadData
    letI := numBot (H := M.toHeadData) h
    ∀ (D : Tails (Num V) (Old V)), D.admissible = Admissible M.toHeadData →
    ∃ u : Old V, (∀ x, Mem (part V) x b → Mem (part V) x u) ∧
      ∀ y, Mem (part V) y b → (T e).bad D (β e) y →
        ∃ d, (T e).candidate D (β e) d ∧ d ⊥ = y ∧ ∀ n, Mem (part V) (d n) u := by
  let H := M.toHeadData
  letI := numOrder H
  letI := numBot (H := H) h
  intro D adm
  have inside : Def V (up {old} old) (fun z : Old V × Old V => (T e).member z.2 ∧
      (T e).name z.2 = β e) := by
    apply w.member.comp (fun z : Old V × Old V => (e,z.2))
    rintro _ (rfl|⟨⟨j,hj⟩,rfl⟩)
    · exact Term.snd _ _
    obtain rfl : j = C.code := hj
    exact Term.const (C.code e)
  have cert := Sheet.certAt (Γ := {old}) (T := T) (C := C) h (e := fun _ => e) (x := id) (a := fun _ => β e)
    (Term.const _) (.inl rfl) inside w.less D adm
  let P := fun y g => ∃ d, Represents H g d ∧ (T e).candidate D (β e) d ∧ d ⊥ = y
  obtain ⟨W,get⟩ := collectOld M levels large names (P := P) cert b
  obtain ⟨a,ma⟩ := PairLex.unionSet H.model W
  obtain ⟨c,mc⟩ := PairLex.unionSet H.model a
  obtain ⟨f,mf⟩ := PairLex.unionSet H.model c
  obtain ⟨v,p⟩ := Image.double H.model b f
  obtain ⟨u,l⟩ := PairLex.unionSet H.model v
  refine ⟨u,fun x m => (l _).mpr ⟨b,(p _).mpr (.inl rfl),m⟩,?_⟩
  rintro y my ⟨z,hz,ey⟩
  have ad := hz.1
  rw [adm] at ad
  obtain ⟨g,rg⟩ := ad
  obtain ⟨t,m,d,rep,k,r⟩ := get y my ⟨g,z,rg,hz,ey⟩
  refine ⟨d,k,r,fun n => ?_⟩
  obtain ⟨j,mj,q⟩ := (rep.2 n _).mpr rfl
  obtain ⟨o,mo,mn⟩ := q.coords.mpr (.inr (rfl : d n = d n))
  exact (l _).mpr ⟨f,(p _).mpr (.inr rfl),(mf _).mpr ⟨o,(mc _).mpr
    ⟨j,(ma _).mpr ⟨t,m,mj⟩,mo⟩,mn⟩⟩

def Square (V : ℕ → U → U → Prop) (P : Old V → Old V → Prop) :=
  ∀ b : Old V, ∃ g : Old V, ∀ y z, Mem (part V) y b → Mem (part V) z b →
    (Graph.Entry (part V) g y z ↔ P y z)

theorem Square.restrict (H : HeadData V) (s : Square V P) (b : Old V) :
    ∃ g : Old V, ∀ y z, Graph.Entry (part V) g y z ↔
    Mem (part V) y b ∧ Mem (part V) z b ∧ P y z := by
  obtain ⟨k,e⟩ := s b
  let q := Formula.ex 8 (.ex 9 (.and (Graph.pair 0 8 9) (.and (bel 8 6) (bel 9 6))))
  have m : Matrix false q := .exists' _ rfl (.exists' _ rfl (.both (Pure.pair_matrix _ _ _) (.both (.mem _ _) (.mem _ _))))
  have fr : ¬ q.free false 2 := by
    have := Pure.pair_slots 0 8 9 2
    simp only [q,bel,free,forall_const]
    grind
  obtain ⟨f,h⟩ := H.model.separate q m fr (update (fun _ => k) 6 b) (fun _ _ => False)
  simp (disch := decide) only [q,bel,Graph.pair_real,Real,update_self,update_of_ne] at h
  refine ⟨f,fun x y => ?_⟩
  constructor
  · rintro ⟨z,v,p⟩
    obtain ⟨t,_,_,u,r,l⟩ := (h _).mp v
    obtain ⟨rfl,rfl⟩ := p.injective u
    exact ⟨r,l,(e x y r l).mp ⟨z,t,p⟩⟩
  rintro ⟨r,l,a⟩
  obtain ⟨z,t,p⟩ := (e x y r l).mpr a
  exact ⟨z,(h _).mpr ⟨t,x,y,p,r,l⟩,p⟩

theorem bad_edges (M : Bare.Ground V) (levels : Bare.Global M.toHeadData n) (large : 1 < n) (names : BareRun.Named M.toHeadData)
    (h : letI := numOrder M.toHeadData; KeyDecode.Numbers A)
    {T : E → Fibre M.toHeadData K S} {β : E → Label M.toHeadData} (w : Sheet C T β)
    (e : E) (s : Square V (Edge (T e) (β e))) :
    letI := numOrder M.toHeadData
    letI := numBot (H := M.toHeadData) h
    ∀ (D : Tails (Num V) (Old V)), D.admissible = Admissible M.toHeadData →
      Square V (BelowBad D (T e) (β e)) := by
  let H := M.toHeadData
  letI := numOrder H
  letI := numBot (H := H) h
  intro D adm b
  obtain ⟨u,inc,get⟩ := witness_bound M levels large names h w e b D adm
  obtain ⟨k,lt⟩ := s.restrict H u
  obtain ⟨f,q⟩ := old_paths H k ⊥
  refine ⟨f,fun x y mx my => ?_⟩
  rw [q]
  constructor
  · rintro ⟨l,g,onD,root,desc⟩
    choose d atD uniq using fun n => onD.2 _ (NatPlus.mem H n)
    have rep : Represents H g d := ⟨onD,fun n z =>
      ⟨fun a => (uniq n z a).symm,fun e => e ▸ atD n⟩⟩
    have eq := (rep.2 _ _).mp root
    have step (j m : Num V) (r : j < m) : Edge (T e) (β e) (d j) (d m) :=
      ((lt _ _).mp (desc (OldInduction.old H j) (OldInduction.old H m) _ _ r (atD j) (atD m))).2.2
    have first := ((lt _ _).mp l).2.2
    refine ⟨⟨d,⟨by rw [adm]; exact ⟨g,rep⟩,?_,fun {_ _} a => (step _ _ a).2⟩,eq⟩,first.2⟩
    intro n
    rcases (bot_le : ⊥ ≤ n).eq_or_lt with rfl|a
    · rw [eq]; exact first.1
    exact (step _ _ a).1
  rintro ⟨bad,l⟩
  obtain ⟨d,ok,rfl,bd⟩ := get _ my bad
  have ad := ok.1
  rw [adm] at ad
  obtain ⟨g,onD,r⟩ := ad
  refine ⟨(lt _ _).mpr ⟨inc _ mx,bd _,ok.2.1 _,l⟩,g,onD,(r _ _).mpr rfl,?_⟩
  intro j m y z a v t
  obtain ⟨o,rfl⟩ := NatPlus.numbers H j (onD.domain v)
  obtain ⟨n,rfl⟩ := NatPlus.numbers H m (onD.domain t)
  rw [← (r _ _).mp v,← (r _ _).mp t]
  exact (lt _ _).mpr ⟨bd _,bd _,ok.2.1 _,ok.2.2 (show o < n from a)⟩

theorem compress (M : Bare.Ground V) (levels : Bare.Global M.toHeadData n) (large : 1 < n) (names : BareRun.Named M.toHeadData)
    (h : letI := numOrder M.toHeadData; KeyDecode.Numbers A)
    (p : Ranking M.toHeadData) (s : Square V P) (l : Square V (fun x y => p.rank x ≤ p.rank y))
    {d : Num V → Old V} (w : Eval V {nat} old d)
    (step : ∀ n, P (d n) (d (A.S n)) ∧ ∀ z, P (d n) z → p.rank (d (A.S n)) ≤ p.rank z) :
    Admissible M.toHeadData d := by
  obtain ⟨b,k⟩ := collect M levels large names (fun n y => d n = y) w (fun _ => ⟨_,rfl⟩)
  have inside (n) : Mem (part V) (d n) b := by
    obtain ⟨y,m,e⟩ := k n
    exact e.symm ▸ m
  obtain ⟨u,q⟩ := s.restrict M.toHeadData b
  obtain ⟨v,r⟩ := l.restrict M.toHeadData b
  obtain ⟨g,t⟩ := filter_min M.toHeadData u v
  apply of_edges names h w g
  intro n y
  have edge := (q _ _).mpr ⟨inside n,inside _,(step n).1⟩
  rw [t]
  constructor
  · rintro ⟨a,m⟩
    exact p.injective (le_antisymm ((step n).2 _ ((q _ _).mp a).2.2) ((r _ _).mp (m _ edge)).2.2)
  rintro rfl
  refine ⟨edge,fun z a => ?_⟩
  obtain ⟨_,b,c⟩ := (q _ _).mp a
  exact (r _ _).mpr ⟨inside _,b,(step n).2 _ c⟩

theorem trace (M : Bare.Ground V) (levels : Bare.Global M.toHeadData n) (large : 1 < n)
    (names : BareRun.Named M.toHeadData) (h : letI := numOrder M.toHeadData; KeyDecode.Numbers A)
    {T : E → Fibre M.toHeadData K S} (w : TableData C T) (p : Ranking M.toHeadData)
    (priority : Square V (fun x y => p.rank x ≤ p.rank y))
    (edges : ∀ e a, (∃ x, (T e).member x ∧ (T e).name x = a) → Square V (Edge (T e) a)) :
    R5ZHZYCover.Choice.Trace T p A h := by
  letI := numOrder M.toHeadData
  letI := numBot (H := M.toHeadData) h
  intro D adm e a d read
  obtain ⟨v,c,_⟩ := hit_bad h p _ _ _ D (show Occurs D p A (T e) a (d ⊥) from ⟨_,(read _ _).mpr rfl⟩)
  have sheet := Sheet.fixed (w.pool a)
  obtain ⟨u,r,eq,_,_,step,_⟩ := sheet.column names h p e D adm ⟨v,c⟩
  obtain rfl : d = u := funext fun i => (read i _).mp ((eq i _).mpr rfl)
  exact compress M levels large names h p (bad_edges M levels large names h sheet e
    (edges _ _ ⟨_,c.2.1 ⊥⟩) D adm) priority r step
end
end R5ZHZYScan
