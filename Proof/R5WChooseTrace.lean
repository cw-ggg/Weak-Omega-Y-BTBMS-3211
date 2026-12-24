import R5WChooseFirst

/-! Collection of one witness per bad start on an old set, and old separation
on a larger square. No local level is postulated for the badness test. -/
set_option autoImplicit false
namespace R5WChoose
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin OmegaY.PTO.Gap.Reduct
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second Function
open BoundedDef HullTriangle HeadClock R4Forest R5WDescent
open _root_.OmegaY.PTO.Gap.Thin.Canonical
variable {U X E K S : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  {Γ : Set (X → U)} [LinearOrder E] {C : Events V E} [LinearOrder K]
  {T : E → Fibre H K S} {β : E → Label H} {A : Raw (Tests V)}
open OneY.PairPTO.ACA.Second.Formula
variable {ex : Bool} {i : ℕ} {M : Thin.Model ex i V}

theorem collectOld (M : Thin.Model ex i V) (names : BareRun.Named M.toHeadData)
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
  obtain ⟨u,q⟩ := R5WLogic.collect_set M names b R sm
  refine ⟨u,?_⟩
  rintro y m ⟨z,hz⟩
  obtain ⟨_,k,v,w,e,rfl,r⟩ := q y.val m ⟨_,(M.old _).mp z.property,y,z,rfl,rfl,hz⟩
  exact ⟨w,k,(Subtype.ext e : v = y) ▸ r⟩

def Edge (B : Fibre H K S) (a : Label H) (x y : Old V) :=
  (B.member y ∧ B.name y = a) ∧ B.key y < B.key x

theorem witness_bound (M : Thin.Model ex i V) (names : BareRun.Named M.toHeadData)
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
  obtain ⟨W,get⟩ := collectOld M names (P := P) cert b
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

/-- A graph that is old on each old square is eligible for local compression. -/
theorem of_old {P : Old V → Old V → Prop}
    (w : ∀ b : Old V, ∃ g : Old V, ∀ y z, Mem (part V) y b → Mem (part V) z b →
      (Graph.Entry (part V) g y z ↔ P y z)) : OnSquares M P := by
  intro b
  obtain ⟨g,r⟩ := w b
  obtain ⟨N,D,j,mj,sj,_⟩ := R5WLogic.first_layer M
  have low : Mem V g.val (D.L M.height) := D.head.symm ▸ (M.old _).mp g.property
  exact ⟨N,D,j,g.val,mj,sj,D.nested _ _ sj.1 mj _ low,
    fun y z u v => (Image.entry_part M.toHeadData g y z).symm.trans (r _ _ u v)⟩

def OldPath (H : HeadData V) (k : Old V) (o : Num V) (x y : Old V) :=
  Graph.Entry (part V) k x y ∧ ∃ g, Graph.OnDomain (part V) g (NatPlus.wObj H) ∧ At H g o y ∧
    ∀ i j r s, Mem (part V) i j → Graph.Entry (part V) g i r → Graph.Entry (part V) g j s →
      Graph.Entry (part V) k r s

set_option maxHeartbeats 800000 in
theorem old_paths (H : HeadData V) (k : Old V) (o : Num V) :
    ∃ f : Old V, ∀ x y, Graph.Entry (part V) f x y ↔ OldPath H k o x y := by
  let a := Formula.ex 9 (.ex 10 (.and (Graph.pair 0 9 10)
    (.ex 11 (.and (Graph.onDomain 11 6) (.and (Graph.entry 11 7 10)
      (.all 12 (.all 13 (.all 14 (.all 15 (.imp (bel 12 13) (.imp (Graph.entry 11 12 14)
        (.imp (Graph.entry 11 13 15) (Graph.entry 8 14 15)))))))))))))
  have m : Matrix false a := .exists' _ rfl (.exists' _ rfl (.both (Pure.pair_matrix _ _ _)
    (.exists' _ rfl (.both (Pure.on_matrix _ _) (.both (Pure.entry_matrix _ _ _)
      (Val.all_matrix _ (Val.all_matrix _ (Val.all_matrix _ (Val.all_matrix _
        (Val.imp_matrix (.mem _ _) (Val.imp_matrix (Pure.entry_matrix _ _ _)
          (Val.imp_matrix (Pure.entry_matrix _ _ _) (Pure.entry_matrix _ _ _)))))))))))))
  have fr : ¬ a.free false 2 := by
    have := Pure.pair_slots 0 9 10 2
    have i1 := Pure.entry_slots 11 7 10 2
    have i2 := Pure.entry_slots 11 12 14 2
    have i3 := Pure.entry_slots 11 13 15 2
    have i4 := Pure.entry_slots 8 14 15 2
    have i5 := Pure.on_slots 11 6 2
    simp only [a,Formula.all,Formula.imp,bel,free,forall_const]
    grind
  let σ := update (update (fun _ => k) 6 (NatPlus.wObj H)) 7 (OldInduction.old H o)
  obtain ⟨f,w⟩ := H.model.separate a m fr σ (fun _ _ => False)
  simp (disch := decide) only [a,σ,real_all,real_imp,Graph.pair_real,Graph.entry_real,
    Graph.onDomain_real,bel,Real,update_self,update_of_ne] at w
  refine ⟨f,fun x y => ?_⟩
  constructor
  · rintro ⟨z,mz,p⟩
    obtain ⟨u,_,_,q,v⟩ := (w _).mp mz
    obtain ⟨rfl,rfl⟩ := p.injective q
    exact ⟨⟨z,u,p⟩,v⟩
  rintro ⟨⟨z,u,p⟩,v⟩
  exact ⟨z,(w _).mpr ⟨u,x,y,p,v⟩,p⟩

/-- Even for a fibre with no old bound, local traces of raw edges suffice
for all tests of whether a lower record can start an old infinite tail. -/
theorem bad_edges (M : Thin.Model ex i V) (names : BareRun.Named M.toHeadData)
    (h : letI := numOrder M.toHeadData; KeyDecode.Numbers A)
    {T : E → Fibre M.toHeadData K S} {β : E → Label M.toHeadData} (w : Sheet C T β)
    (e : E) (s : OnSquares M (Edge (T e) (β e))) :
    letI := numOrder M.toHeadData
    letI := numBot (H := M.toHeadData) h
    ∀ (D : Tails (Num V) (Old V)), D.admissible = Admissible M.toHeadData →
      OnSquares M (BelowBad D (T e) (β e)) := by
  let H := M.toHeadData
  letI := numOrder H
  letI := numBot (H := H) h
  intro D adm
  apply of_old
  intro b
  obtain ⟨u,inc,get⟩ := witness_bound M names h w e b D adm
  obtain ⟨k,lt⟩ := s.restrict u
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

#print axioms witness_bound
#print axioms old_paths
#print axioms bad_edges
end R5WChoose
