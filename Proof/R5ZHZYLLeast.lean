import R5ZHZYLBoxes
/-! 旧部目录、方块及旧轨道。改写 R5WFreezePriority、R5WChooseOld 和 R5WGoodPartLeast。 -/
set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace R5ZHZYL
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open _root_.OmegaY.PTO.Gap.Thin.Canonical
open HeadClock R5WDescent R5WRegister R5WChoose R5WArrivals R5WGoodPart
open R4Forest
variable {U : Type} {V : ℕ → U → U → Prop} {H : HeadData V} {M : Bare.Ground V}
  {Q : Raw (Tests V)}
section
open BoundedDef (up)
open HullTriangle (mark)
open Bare.Endpoint.Local R5WFreeze.Safe
theorem cutSet {P : Old V → Prop} (d : Def H {old} P) (b : Old V) :
    ∃ s, ∀ x, Mem (part V) x s ↔ Mem (part V) x b ∧ P x := by
  obtain ⟨q,m,e,t,v⟩ := d
  have k : Bare.Endpoint.Inside.Def (part V) {id} P := by
    refine (Bare.Endpoint.Inside.matrix (H := H) (Γ := {id}) m
      (σ := fun x i => e i x) ?_).congr fun z => v z
    intro i
    rcases t i with h|⟨x,l,t⟩
    · rw [show e i = old from h]
      exact .inl ⟨id,.inl rfl,rfl⟩
    simp only [t]
    exact Bare.Endpoint.Inside.Known.const _ l
  obtain ⟨c,u⟩ := k.separate H.model b
  exact ⟨c,u⟩

theorem squareLocal {P : Old V → Old V → Prop}
    (d : Def H (up {old} old) (fun z => P z.1 z.2)) :
    ∀ b : Old V, ∃ g, ∀ x y, Graph.Entry (part V) g x y ↔
      Mem (part V) x b ∧ Mem (part V) y b ∧ P x y := by
  intro b
  obtain ⟨s,r⟩ := TestGraphs.product H.model b b
  have f : Def H {old} (fun z => ∃ x y, Graph.Pair (part V) z x y ∧ P x y) := by
    refine exOld _ ?_
    intro Y Δ π t x u
    refine exOld _ ?_
    intro Z Θ ρ w y l
    refine (pair_old_def (z := π ∘ ρ) ((t.trans w).term (.inl rfl)) (w.term u) l).and ?_
    apply d.comp (fun z => (x (ρ z),y z))
    rintro _ (rfl|⟨⟨j,hj⟩,rfl⟩)
    · exact l
    obtain rfl : j = old := hj
    exact w.term u
  obtain ⟨g,read⟩ := cutSet f s
  refine ⟨g,fun x y => ⟨?_,?_⟩⟩
  · rintro ⟨z,m,p⟩
    obtain ⟨w,u,v,q,h⟩ := (read z).mp m
    obtain ⟨rfl,rfl⟩ := p.injective q
    obtain ⟨a,i,c,j,l⟩ := (r _).mp w
    obtain ⟨rfl,rfl⟩ := p.injective l
    exact ⟨i,j,h⟩
  rintro ⟨hx,hy,h⟩
  obtain ⟨z,p⟩ := Image.pair H.model x y
  exact ⟨z,(read z).mpr ⟨(r z).mpr ⟨_,hx,_,hy,p⟩,x,y,p,h⟩,p⟩

theorem square {P : Old V → Old V → Prop}
    (d : Test H (up {old} old) (fun z => P z.1 z.2)) (b : Old V) :
    ∃ g, ∀ x y, Graph.Entry (part V) g x y ↔ Mem (part V) x b ∧ Mem (part V) y b ∧ P x y := by
  obtain ⟨w,t,q⟩ := d.approx b
  obtain ⟨g,h⟩ := squareLocal (P := fun x y => w (x,y)) t b
  refine ⟨g,fun x y => (h x y).trans (and_congr_right fun u => and_congr_right fun v => ?_)⟩
  apply q
  rintro _ (rfl|⟨⟨j,l⟩,rfl⟩)
  · exact v
  obtain rfl : j = old := l
  exact u

theorem catalogue (M : Bare.Ground V) :
    ∃ p : Ranking M.toHeadData, Eval M.toHeadData {old} mark p.code := by
  let H := M.toHeadData
  have catalog (r : Old V) : Def H {mark} (fun a => HullCatalog.Value H a r) :=
    value_def (i := id) (z := fun _ => r) (.inl rfl) (Term.const H (.old r.property))
  choose c good low using fun r => HullTriangle.least_ord (catalog r).forget (HullCatalog.all_covered H M.vl r)
  have inj : Injective c := by
    intro x y e
    exact HullCatalog.value_unique (good x) (e.symm ▸ good y)
  let Γ := up {old (V := V)} (mark (H := H))
  have t : Term H {old} (old (V := V)) := .inl rfl
  have u : Def H Γ (fun z => HullCatalog.Value H z.2 z.1) :=
    value_def (Term.snd H _ _) (t.fst _)
  have q : Def H Γ (fun z => ∀ a, a < z.2 → ¬ HullCatalog.Value H a z.1) := by
    refine allOrd ?_
    intro Y Δ π m a w
    exact (lt_mark (x := a) (y := fun y => (π y).2) w (m.term (Term.snd H _ _))).imp
      (value_def (i := a) (z := fun y => (π y).1) w (m.term (t.fst _))).neg
  have d : Def H Γ (fun z => c z.1 = z.2) := by
    refine (u.and q).congr ?_
    rintro ⟨r,a⟩
    dsimp only
    exact ⟨fun ⟨v,l⟩ => le_antisymm (le_of_not_gt fun lt => low r a lt v)
      (le_of_not_gt fun lt => l _ lt (good r)),by rintro rfl; exact ⟨good r,low r⟩⟩
  exact ⟨⟨c,c,d.forget,d.forget,inj⟩,d⟩

theorem priority (M : Bare.Ground V) :
    ∃ p : Ranking M.toHeadData,
      Test M.toHeadData (up {old} old) (fun z => p.rank z.1 ≤ p.rank z.2) := by
  obtain ⟨q,s⟩ := catalogue M
  let p : Ranking M.toHeadData := ⟨q.code,q.code,s.forget,s.forget,q.inj⟩
  refine ⟨p,.ofDef ?_⟩
  have d := compare s
  have a := converse (P := fun x y => p.size x < p.size y) d
  have b := converse (P := fun x y => p.code x < p.code y) (compare s)
  refine (d.or ((d.neg.and a.neg).and b.neg)).congr ?_
  intro z
  rw [Ranking.rank,Ranking.rank,Prod.Lex.le_iff,ofLex_toLex,ofLex_toLex]
  change _ ↔ _ ∨ _ ∧ p.code z.1 ≤ p.code z.2
  simp only [not_lt]
  exact or_congr Iff.rfl (and_congr ⟨fun v => le_antisymm v.2 v.1,fun v => ⟨v.ge,v.le⟩⟩ Iff.rfl)
end
section
open BoundedDef HullTriangle
variable {P : Old V → Old V → Prop}

theorem orbit (names : BareRun.Named H) (h : letI := numOrder H; KeyDecode.Numbers Q)
    (p : Ranking H) (pr : Test H (up {old} old) (fun z => p.rank z.1 ≤ p.rank z.2))
    (s : Old V) (non : ∃ x, Mem (part V) x s)
    (test : Test H (up {old} old) (fun z => P z.1 z.2))
    (trans : ∀ {x y z}, P x y → P y z → P x z) (move : ∀ x, Mem (part V) x s → ∃ y, Mem (part V) y s ∧ P x y) :
    letI := numOrder H
    ∃ d, Admissible H d ∧ (∀ i, Mem (part V) (d i) s) ∧ ∀ i j, i < j → P (d i) (d j) := by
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
  obtain ⟨edges,ee⟩ := square (P := E) et s
  obtain ⟨rank,rk⟩ := square (P := fun x y => p.rank x ≤ p.rank y) pr s
  obtain ⟨g,filter⟩ := filter_min H edges rank
  have here (i) := inside i _ ((w _ _).mpr rfl)
  have good : Admissible H d := by
    apply of_edges names h v g
    intro i y
    have edge := (ee _ _).mpr ⟨here i,here _,(step i).1⟩
    rw [filter]
    constructor
    · rintro ⟨a,b⟩
      exact p.injective (le_antisymm ((step i).2 _ ((ee _ _).mp a).2.2)
        ((rk _ _).mp (b _ edge)).2.2)
    rintro rfl
    refine ⟨edge,fun z a => ?_⟩
    obtain ⟨_,b,c⟩ := (ee _ _).mp a
    exact (rk _ _).mpr ⟨here _,b,(step i).2 _ c⟩
  refine ⟨d,good,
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

theorem minimum_of_no_path (names : BareRun.Named H)
    (h : letI := numOrder H; KeyDecode.Numbers Q)
    (p : Ranking H) (pr : Test H (up {old} old) (fun z => p.rank z.1 ≤ p.rank z.2))
    (inj : Injective c)
    (test : Test H (up {old} old) (fun z => Relation c z.1 z.2))
    (stop : letI := numOrder H
      ∀ w : Num V → G, Admissible H (c ∘ w) → StrictAnti w → False)
    (s : Old V) (all : ∀ z, Mem (part V) z s → ∃ x, c x = z) (non : ∃ z, Mem (part V) z s) :
    ∃ x, Mem (part V) (c x) s ∧ ∀ y, Mem (part V) (c y) s → ¬y < x := by
  letI := numOrder H
  let E := fun x y => Relation c y x ∧ y ≠ x
  have t : Var {old} (old (V := V)) := rfl
  have et : Test H (up {old} old) (fun z => E z.1 z.2) :=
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
end R5ZHZYL
