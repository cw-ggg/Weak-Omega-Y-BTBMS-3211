import R5WTerminalPay
import R5WFreezeSquares
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace R5WTerminal
open OmegaY.PTO.Gap Thin Reduct BoundedDef HullTriangle HeadClock R4Forest
open OneY.PairPTO.ACA Second Function R5WDescent R5WRegister R5WLogic R5WModelReview
open _root_.OmegaY.PTO.Gap.Thin.Canonical
open R5WInternal R5WPool R5WBranches R5WFreeze
open R5WChanges (Live present shortest same_step earlier_head)
noncomputable section
variable {U X Y K : Type} {V : Nat → U → U → Prop} {H : HeadData V}
  [LinearOrder (Num V)] [Zero (Num V)] {R : RawModel (Tests V)}
  [LinearOrder K] {n : Nat} {P : R5WChart.Source H n X} {D : Five H (n+2)}
  {B : R5WChart.Scan P D} {C : Events V (R5WChart.Event P)} {F : Setup C H n K (O H)}
  {names : BareRun.Named H} {u : Num V → Old V} {ad : Admissible H u} {keys : Keys V K}
  {g : U} {x y r t f : Old V} {z w i j : Num V} {a b : O H}
variable {k : Nat} {A : R5WCode.Decoder k} {d : Num V → Num V}
  (m : Matches R names ad B keys F) (first : R5WFreeze.Physical R B) (run : F.run g)
  (src : Source R A d) (pool : ∀ i, R5WBlocks.member H R d (u i))
open Classical
section
variable {Γ : Set (Y → Old V)} {r s : Y → Old V}
include names in
theorem high_form (t : Term Γ r) : Form V Γ (fun z => High R H (r z)) := by
  refine Form.ex H ?_
  intro W Δ π n y e
  refine (place_form H (n.term t) e).and ?_
  have h := test_form R names (R5WMixed.bare_pr (loc_pr.comp Raw.PR.id.left)).neg e e
  simpa only [R.left_pair] using h

def Beats (R : RawModel (Tests V)) (A : R5WCode.Decoder k) (H : HeadData V) (x y : Old V) :=
  ∃ z, Place H x z ∧ ∃ w, Place H y w ∧ Test H (fun a b => CleanLT R A (loc R a) (loc R b)) z w

include names in
theorem beats_form (t : Term Γ r) (v : Term Γ s) : Form V Γ (fun z => Beats R A H (r z) (s z)) := by
  refine Form.ex H ?_
  intro W Δ π n y e
  refine (place_form H (n.term t) e).and (Form.ex H ?_)
  intro T Θ ρ l z a
  refine (place_form H ((n.trans l).term v) a).and ?_
  have h := test_form R names (clean_pr A (loc_pr.comp Raw.PR.id.left) (loc_pr.comp Raw.PR.id.right)) (l.term e) a
  simpa only [R.left_pair,R.right_pair,comp_apply] using h
end

omit [LinearOrder (Num V)] [Zero (Num V)] in
theorem local_form {P : Old V → Old V → Prop}
    (h : Bare.Endpoint.Local.Def H (up {old} old) (fun z => P z.1 z.2)) :
    Form V {Prod.fst,Prod.snd} (fun z : Old V × Old V => P z.1 z.2) := by
  obtain ⟨q,m,e,t,v⟩ := h
  refine (Bare.Endpoint.Inside.matrix (H := H) (Γ := {Prod.fst,Prod.snd}) m
    (σ := fun x i => e i x) ?_).congr fun z => v z
  intro i
  rcases t i with (h|⟨⟨j,hj⟩,h⟩)|⟨x,l,u⟩
  · rw [h];exact .inl ⟨Prod.snd,.inl (.inr rfl),rfl⟩
  · obtain rfl : j = old := hj
    rw [← h]; exact .inl ⟨Prod.fst,.inl (.inl rfl),rfl⟩
  simp only [u];exact Bare.Endpoint.Inside.Known.const _ l

section
include m in
theorem firstTest (key : R5WFreeze.Safe.LocalKey H keys) (cut : Bare.Endpoint.Local.Calc H {old} (B.cut F.first)) :
    let T := F.raw F.first
    Bare.Endpoint.Local.Def H (up {old} old) (fun z => T.name z.1 = T.name z.2 ∧
      (T.name z.1 = ⊥ ∨ T.key z.1 = T.key z.2)) := by
  rw [m.table]
  let c := B.cut F.first
  let N := fun x => R5WFreeze.label R H x (c x)
  have t : Bare.Endpoint.Local.Term H {old} (old (V := V)) := .inl rfl
  have n : Bare.Endpoint.Local.Def H (up {old} old) (fun z => N z.1 = N z.2) := by
    have d : Bare.Endpoint.Local.Def H (up {old} old) (fun z => ∃ b : O H, N z.1 = ↑b ∧ N z.2 = ↑b) := by
      refine R5WFreeze.Safe.exOrd ?_
      intro W Δ π u a l
      have test (v : W → Old V) (h : Bare.Endpoint.Local.Term H Δ (old ∘ v)) : Bare.Endpoint.Local.Def H Δ (fun z => N (v z) = ↑(a z)) := by
        have q := cut.comp (Θ := Δ) v (by rintro _ rfl;exact h)
        refine q.bind (Bare.Endpoint.Local.numbers H) (S := fun t => R5WFreeze.label R H (v t.1) t.2 = ↑(a t.1)) ?_
        exact (R5WFreeze.Safe.consult_def R names (u := v ∘ Prod.fst) (t := Prod.snd) (d := a ∘ Prod.fst)
          (h.fst _) (Bare.Endpoint.Local.Term.snd H _ _) (l.fst _)).congr fun _ => (label_iff R).symm
      exact (test (Prod.fst ∘ π) (u.term (t.fst _))).and (test (Prod.snd ∘ π) (u.term (Bare.Endpoint.Local.Term.snd H _ _)))
    have bot := R5WFreeze.Safe.name R names cut ⊥
    refine (d.or ((bot.fst old).and (bot.comp Prod.snd (by rintro _ rfl;exact Bare.Endpoint.Local.Term.snd H _ _)))).congr ?_
    rintro ⟨x,y⟩
    change (∃ b : O H, N x = ↑b ∧ N y = ↑b) ∨ N x = ⊥ ∧ N y = ⊥ ↔ N x = N y
    cases N x using WithBot.recBotCoe <;> cases N y using WithBot.recBotCoe <;> simp [eq_comm]
  have b := R5WFreeze.Safe.key key cut
  have a := b.comp (fun z : Old V × Old V => (z.2,z.1)) (Δ := up {old (V := V)} old) (by
    rintro _ (rfl|⟨⟨j,hj⟩,rfl⟩)
    · exact t.fst _
    obtain rfl : j = old := hj;exact Bare.Endpoint.Local.Term.snd H _ _)
  exact n.and (((R5WFreeze.Safe.name R names cut ⊥).fst old).or ((b.neg.and a.neg).congr fun _ =>
    ⟨fun v => le_antisymm (not_lt.mp v.1) (not_lt.mp v.2),fun v => ⟨v.symm.not_lt,v.not_lt⟩⟩))
end

def MatchKey (R : RawModel (Tests V)) (A : R5WCode.Decoder k) (T : Fibre H K (O H)) (x y : Old V) :=
  ((T.name x = T.name y ∧ (T.name x = ⊥ ∨ T.key x = T.key y)) ∧ (High R H x ↔ High R H y)) ∧
    (T.name x = ⊥ → ¬Beats R A H x y ∧ ¬Beats R A H y x)

include m in
theorem equal_rule (A : R5WCode.Decoder k) (key : R5WFreeze.Safe.LocalKey H keys)
    (cut : Bare.Endpoint.Local.Calc H {old} (B.cut F.first)) :
    Nonempty (R5WRead.Rule V (MatchKey R A (F.raw F.first))) := by
  apply Form.rule H
  let Δ := ({Prod.fst,Prod.snd} : Set (Old V × Old V → Old V))
  have t : Term Δ Prod.fst := .inl (.inl rfl)
  have s : Term Δ Prod.snd := .inl (.inr rfl)
  have bot : Form V Δ (fun z => (F.raw F.first).name z.1 = ⊥) := by
    apply local_form (H := H) (P := fun x _ => (F.raw F.first).name x = ⊥)
    rw [m.table];exact (R5WFreeze.Safe.name R names cut ⊥).fst old
  have test := local_form (H := H) (P := fun x y => (F.raw F.first).name x = (F.raw F.first).name y ∧
    ((F.raw F.first).name x = ⊥ ∨ (F.raw F.first).key x = (F.raw F.first).key y)) (firstTest m key cut)
  exact (test.and ((high_form (R := R) (names := names) t).iff (high_form (names := names) s))).and
    (bot.imp ((beats_form (R := R) (A := A) (names := names) t s).neg.and (beats_form (names := names) s t).neg))

variable {L : Type} [LinearOrder L] {key : Old V → L} {p : Ranking H}

omit [LinearOrder K] in
theorem equal_key (cmp : Compares H R A d key) (T : Fibre H K (O H))
    (a : T.name x = ⊥ → ∃ z, x = numeral H z ∧ InPool R d z)
    (b : T.name y = ⊥ → ∃ z, y = numeral H z ∧ InPool R d z) :
    let c := R5WBlocks.pool R d H key p
    MatchKey R A T x y ↔ R5WRead.letter T c T.name (markHigh R H) x = R5WRead.letter T c T.name (markHigh R H) y := by
  intro c
  have fl : (High R H x ↔ High R H y) ↔ markHigh R H x = markHigh R H y := by simp [markHigh]
  simp only [MatchKey,fl,R5WRead.letter,toLex.injective.eq_iff,Prod.mk.injEq]
  by_cases same : T.name x = T.name y
  case neg => simp [same]
  rw [← same]
  by_cases non : T.name x = ⊥
  case neg => simp [non,and_comm]
  have paid : ¬Beats R A H x y ∧ ¬Beats R A H y x ↔ c.key x = c.key y := by
    obtain ⟨z,rfl,u⟩ := a non
    obtain ⟨w,rfl,v⟩ := b (same.symm.trans non)
    simp only [Beats,place_num,exists_eq_left,test_num,← cmp z w u v,← cmp w z v u]
    exact ⟨fun t => le_antisymm (not_lt.mp t.2) (not_lt.mp t.1),fun e => ⟨e.not_lt,e.symm.not_lt⟩⟩
  simp [non,paid]
end
end R5WTerminal
