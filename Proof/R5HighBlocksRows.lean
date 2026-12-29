import R5HighBlocksBase
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace R5HighBlocks.Rows
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open BoundedDef (up)
open Bare.Endpoint.Local HeadClock R5WRegister R5WDescent R5WLogic R4Forest R5WChoose
open R5WInternal R5WFreeze R5WGoodPart R5WArrivals R5WLetterRows
open Classical
open _root_.OmegaY.PTO.Gap.Thin.Canonical
noncomputable section
variable {n : ℕ} {D : R5WCode.Decoder n} {Q : R5WHistory.Extra n}
  {U Y : Type} {V : ℕ → U → U → Prop} [LinearOrder (Num V)] [Zero (Num V)]
  {R : RawModel (Tests V)} {H : HeadData V} {A₀ : Raw (Tests V)}
  (X : Request H R D Q A₀) (i : Fin (n+1))

structure Data where
  row : X.C → Old V
  len : X.C → Num V
  kid : X.C → Num V → Old V
  tag : Old V → Label H
  low : BoundedDef.Def V (up {old} (HullTriangle.mark (H := H))) (fun z => tag z.1 = ↑z.2)
  read : R5WArrivals.Test H (up {old} old)
    (fun z => ∃ c, Used X.audit i c ∧ X.letters.code c = z.1 ∧ row c = z.2)
  dom : ∀ c, Used X.audit i c → Graph.OnDomain (part V) (row c) (OldInduction.old H (len c))
  atKid : ∀ c, Used X.audit i c → ∀ j, smallLt H j (len c) → R5WDescent.At H (row c) j (kid c j)
  tag_eq : tag = (X.first).name

section
variable {X i}
abbrev Data.key (B : Data X i) := R5WRead.letter (X.first)
    (R5WBlocks.pool R X.d H X.root.key X.root.r) B.tag (fun _ => false)
end
abbrev finger (r : Old V) (k j : Num V) := R5WPrices.index R D H r (R.S k) (place X.audit i r k j)
abbrev dataAt (r : Old V) (k j v : Num V) :=
  input R (mother H R r) (finger X i r k j) v (num H (n-i.val))

def Candidate (a s : Old V) := ∃ z : X.rows.Occ, ∃ j v,
    R5WPrices.Letter X.letters (X.audit.tails z i j) a ∧
    Frame R (mother H R z.val.1) (finger X i z.val.1 z.val.2 j) v ∧
    ticket H z.val.1 (dataAt X i z.val.1 z.val.2 j v) = s

theorem picked (z : X.rows.Occ) : X.pick z.val.1 := X.picked z

theorem slots (z : X.rows.Occ) : Slots R H z.val.1 :=
  fun p w => R5HighReadback.exactSlot X.root X.k p w (picked X z)

theorem physical (z : X.rows.Occ) {j : Num V} {c : X.C} (a : X.audit.tails z i j = ↑c) :
    let t := finger X i z.val.1 z.val.2 j
    t < R5WKeys.lengthAt R H z.val.1 ∧
    R5WPrices.keep R D (R5WPrices.col R H z.val.1) (R.S z.val.2) t ∧
    X.P.height z.val.1 t ∈ Set.Ico (X.trim.alpha.cap (n-i.val)) (X.trim.alpha.cap (n-i.val+1)) ∧
    X.trim.alpha.strip (n-i.val) (X.P.height z.val.1 t) = c := by
  have hi := upper X.audit i z j
  have lo := (live_iff X.audit i z j).mp (by rw [a];exact WithBot.coe_ne_bot)
  change X.trim.alpha.extract (n-i.val) (rawAt X.audit i z.val.1 z.val.2 j) = ↑c at a
  rw [R5WPrices.Alphabet.extract,if_pos lo] at a
  simp only [R5WGoodPart.rawAt,R5WPrices.form] at lo hi a
  split at lo <;> rename_i l
  · rw [if_pos l] at hi a
    unfold R5WPrices.size at l
    have t := (R5WPrices.pos R D l).choose_spec
    have bound := X.within z
    refine ⟨?_,?_,⟨WithBot.coe_le_coe.mp lo,WithBot.coe_lt_coe.mp hi⟩,WithBot.coe_eq_coe.mp a⟩
    · rw [finger,R5WPrices.index,dif_pos l]
      exact t.1.trans_le ((R5WBlocks.next R).mpr bound)
    rw [finger,R5WPrices.index,dif_pos l];exact t.2.1
  exact (WithBot.not_coe_le_bot _ lo).elim

theorem source (z : X.rows.Occ) :
    let p := mother H R z.val.1
    (∃ f, Load R H z.val.1 p f) ∧ (∃ m, R.left p = X.d m) ∧ len R (R.left p) ≤ R.left p ∧
    ∀ t, t < R5WKeys.lengthAt R H z.val.1 → ∃ v, Frame R p t v := by
  obtain ⟨p,f,l⟩ := (R5HighReadback.stock X.root X.k).loaded (picked X z)
  obtain ⟨v,m,_,eq,_⟩ := R5HighReadback.layer_of X.root X.k (picked X z) l
  simp only [R5WLetterRows.mother,R5WKeys.lengthAt,R5WFreeze.address_eq R l]
  refine ⟨⟨_,l⟩,⟨_,eq⟩,v.1,?_⟩
  intro i hi
  obtain ⟨b,w,pre,line,lev⟩ := R5WCrossStep.Valid.walk R v
  refine R5WLetterRows.frame_of_walk R w ?_ line.symm lev.symm v.2.1 hi
  intro j a
  rw [← pre j a,R5WCrossStep.tick,R5WCrossStep.trail]
  split
  · rename_i h; change j < R5WCrossStep.depth R p at a; rw [R5WCrossStep.depth,if_pos h] at a
    exact ((R5WBlocks.zero_le R _).not_gt a).elim
  rfl

theorem exists_candidate {c : X.C} (h : Used X.audit i c) : ∃ s, Candidate X i (X.letters.code c) s := by
  obtain ⟨z,j,f⟩ := h
  obtain ⟨v,a⟩ := (source X z).2.2.2 _ (physical X i z f).1
  exact ⟨_,z,j,v,⟨c,f,rfl⟩,a,rfl⟩

def Located (B : Data X i) := ∀ c, Used X.audit i c → ∃ z : X.rows.Occ, ∃ j v,
    X.audit.tails z i j = ↑c ∧ Frame R (mother H R z.val.1) (finger X i z.val.1 z.val.2 j) v ∧
    let q := dataAt X i z.val.1 z.val.2 j v
    B.len c = count R q ∧ ∀ k, k < count R q →
      Store R H z.val.1 (R5WBranches.numeral H (child R q k)) (B.kid c k)

variable {Γ : Set (Y → U)} {r a s : Y → Old V} {k j v : Y → Num V}

theorem finger_def (a : Term H Γ (old ∘ r)) (b : Calc H Γ k) (t : Calc H Γ j) :
    Calc H Γ (fun z => finger X i (r z) (k z) (j z)) := by
  have x := R5WKeys.apply_test R X.audit.names Raw.PR.id.succ b
  exact R5WPrices.index_def R D X.audit.names a x (R5WKeys.sum_test R X.audit.names
    (R5WPrices.offset_def R D X.audit.names X.audit.test (n-i.val) a x) t)

theorem position_def (h : Term H Γ (old ∘ r)) (b : Calc H Γ k) (t : Calc H Γ j)
    (u : Term H Γ (nat ∘ v)) (w : Term H Γ (old ∘ s)) :
    Def H Γ (fun z => Frame R (mother H R (r z)) (finger X i (r z) (k z) (j z)) (v z) ∧
      ticket H (r z) (dataAt X i (r z) (k z) (j z) (v z)) = s z) := by
  have p := R5WKeys.pair_test R X.root.names (R5WKeys.addr_test R X.root.names h) (finger_def X i h b t)
  refine Def.and (p.bind (numbers H) (S := fun z => Frame R (R.left z.2) (R.right z.2) (v z.1)) ?_ |>.congr ?_) ?_
  · have e := Safe.test_def R X.root.names frame_pr (z := Prod.snd) (y := v ∘ Prod.fst)
      (Term.snd H _ _) (u.fst _)
    simp only [R.left_pair,R.right_pair] at e; exact e
  · intro z; simp only [R5WLetterRows.mother,R.left_pair,R.right_pair]
  have q := R5WKeys.pair_test R X.root.names p (R5WKeys.pair_test R X.root.names (Eval.number H (a := v) u)
    (Eval.constant H (num H (n-i.val))))
  refine q.useNum (S := fun z => ticket H (r z.1) z.2 = s z.1) ?_
  exact (Safe.pair_old_def (H := H) (x := r ∘ Prod.fst) (y := OldInduction.old H ∘ Prod.snd)
    (z := s ∘ Prod.fst) (w.fst _) (h.fst _) (Term.snd H _ _)).congr fun _ => NameCode.pair_eq.symm

theorem candidate_test (active : ActiveTest X.rows) :
    Test H (up {old} old) (fun z => Candidate X i z.1 z.2) := by
  let F := fun a s r k j v => X.rows.active r k ∧
    R5WPrices.Letter X.letters (R5WPrices.partAt X.audit (n-i.val) r k j) a ∧
    Frame R (mother H R r) (finger X i r k j) v ∧ ticket H r (dataAt X i r k j v) = s
  suffices f : Test H (up {old} old) (fun z => ∃ r k j v, F z.1 z.2 r k j v) by
    refine f.congr ?_
    intro z
    constructor
    · rintro ⟨r,k,j,v,u,h⟩;exact ⟨⟨(r,k),u⟩,j,v,h⟩
    rintro ⟨x,j,v,h⟩;exact ⟨_,_,j,v,x.property,h⟩
  have a : Var {old} (old (V := V)) := rfl
  refine exObj X.base (R5HighCover.extend X.base (R5HighCover.gather X.base (objects H)) (objects H)) ?_
  intro Y Γ c π m r h
  refine exNum X.base c ?_
  intro Z Δ f ρ l k b
  refine exNum X.base f ?_
  intro T Ψ g σ w j t
  refine exNum X.base g ?_
  intro L Θ _ τ u v d
  have e := w.trans u
  have p := l.trans e
  have q := m.trans p
  have x := p.var h
  have y := e.var b
  have co := Eval.number H (a := k ∘ σ ∘ τ) (y.term H)
  have jj := Eval.number H (a := j ∘ τ) ((u.var t).term H)
  refine (lift₂ (x := r ∘ ρ ∘ σ ∘ τ) (y := k ∘ σ ∘ τ) active x y).and ?_
  exact .ofDef ((R5WPrices.part_def X.audit X.letters (n-i.val) (x := r ∘ ρ ∘ σ ∘ τ)
    (y := Prod.fst ∘ π ∘ ρ ∘ σ ∘ τ) (x.term H) co jj ((q.var (a.fst _)).term H)).and
      (position_def X i (r := r ∘ ρ ∘ σ ∘ τ) (s := Prod.snd ∘ π ∘ ρ ∘ σ ∘ τ) (v := v)
        (x.term H) co jj (d.term H) ((q.var (Var.snd _ _)).term H)))

def Canonical (a s : Old V) := Opt X.root.inputs.p (Candidate X i a) s

theorem canonical_test (active : ActiveTest X.rows) :
    Test H (up {old} old) (fun z => Canonical X i z.1 z.2) := by
  have a : Var {old} (old (V := V)) := rfl
  have f := candidate_test X i active
  refine f.and (allObj X.base (R5HighCover.extend X.base (R5HighCover.gather X.base (objects H)) (objects H)) ?_)
  intro T Θ _ π m y t
  exact (lift₂ (x := Prod.fst ∘ π) (y := y) f (m.var (a.fst _)) t).imp
    (lift₂ (x := Prod.snd ∘ π) (y := y) X.priority (m.var (Var.snd _ _)) t)

theorem canonical_unique (active : ActiveTest X.rows) {c : X.C} (h : Used X.audit i c) :
    ∃! s, Canonical X i (X.letters.code c) s := by
  refine opt_unique X.root.inputs.p ?_ (exists_candidate X i h)
  apply (candidate_test X i active).read.comp (fun z => (X.letters.code c,z))
  rintro _ (rfl|⟨⟨j,hj⟩,rfl⟩)
  · exact .inl rfl
  obtain rfl : j = old := hj
  exact BoundedDef.Term.const (X.letters.code c).val

def Reads (G : Grid R H) (a g : Old V) :=
  ∃ s, Canonical X i a s ∧ R5WBodies.Written (Write R G) s g

theorem reads_test (active : ActiveTest X.rows) (G : Grid R H) :
    Test H (up {old} old) (fun z => Reads X i G z.1 z.2) := by
  have a : Var {old} (old (V := V)) := rfl
  refine exObj X.base (R5HighCover.extend X.base (R5HighCover.gather X.base (objects H)) (objects H)) ?_
  intro T Θ _ π m s t
  exact (lift₂ (x := Prod.fst ∘ π) (y := s) (canonical_test X i active) (m.var (a.fst _)) t).and
    (lift₂ (x := s) (y := Prod.snd ∘ π) (Test.ofDef (write_def R X.root.names G)) t (m.var (Var.snd _ _)))

theorem unique {a g g' : Old V} {G : Grid R H}
    (h : Reads X i G a g) (l : Reads X i G a g') : g = g' := by
  obtain ⟨s,p,f⟩ := h
  obtain ⟨t,q,b⟩ := l
  obtain rfl := X.root.inputs.p.injective (le_antisymm (p.2 t q.1) (q.2 s p.1))
  exact R5WBodies.written_unique H f b

open R5WBranches (numeral)

/-- 单个余高的来源票据、实址行图和逐项读法。 -/
theorem make (active : ActiveTest X.rows) (G : Grid R H) (c : X.C) :
    ∃ (g : Old V) (m : Num V) (kid : Num V → Old V), Used X.audit i c →
      Reads X i G (X.letters.code c) g ∧ Graph.OnDomain (part V) g (numeral H m) ∧
      (∀ j, smallLt H j m → R5WDescent.At H g j (kid j)) ∧
      ∃ z : X.rows.Occ, ∃ j v, X.audit.tails z i j = ↑c ∧
        Frame R (mother H R z.val.1) (finger X i z.val.1 z.val.2 j) v ∧
        let q := dataAt X i z.val.1 z.val.2 j v
        Canonical X i (X.letters.code c) (ticket H z.val.1 q) ∧ m = count R q ∧
        ∀ k, k < count R q → Store R H z.val.1 (numeral H (child R q k)) (kid k) := by
  by_cases h : Used X.audit i c
  case neg => exact ⟨X.letters.code c,R.zero,fun _ => X.letters.code c,fun a => (h a).elim⟩
  obtain ⟨s,can,_⟩ := canonical_unique X i active h
  obtain ⟨z,j,v,⟨d,t,eq⟩,f,rfl⟩ := can.1
  obtain rfl := X.letters.inj eq
  let q := dataAt X i z.val.1 z.val.2 j v
  obtain ⟨g,b,dom,a⟩ := build R X.root.names G (slots X z) q
  have get (k) : ∃ y, k < count R q → R5WDescent.At H g k y ∧
      Store R H z.val.1 (numeral H (child R q k)) y := by
    by_cases l : k < count R q
    · obtain ⟨y,u⟩ := a _ l; exact ⟨_,fun _ => u⟩
    exact ⟨g,fun e => (l e).elim⟩
  choose kid ok using get
  exact ⟨g,_,kid,fun _ => ⟨⟨_,can,b⟩,dom,fun k l => (ok k ((R5WKeys.num_order X.root.names _ _ R.less).mp l)).1,
    z,j,v,t,f,can,rfl,fun k l => (ok k l).2⟩⟩

/-- 在实际候选中选唯一的优先票据。保留所有同码来源，只有该票据参与旧图读取。 -/
theorem actual (active : ActiveTest X.rows) : ∃ B : Data X i, Located X i B ∧
    ∃ G : Grid R H, ∀ c, Used X.audit i c → Reads X i G (X.letters.code c) (B.row c) := by
  obtain ⟨G⟩ := R5WBlocks.Scan.grid (H := H) scan width R X.root.names width_pr
  choose row len kid p using make X i active G
  have r : Test H (up {old} old)
      (fun z => ∃ c, Used X.audit i c ∧ X.letters.code c = z.1 ∧ row c = z.2) := by
    apply (reads_test X i active G).congr
    rintro ⟨a,g⟩
    constructor
    · intro l
      obtain ⟨s,q,_⟩ := id l
      obtain ⟨z,j,_,⟨c,t,rfl⟩,_⟩ := q.1
      have u : Used X.audit i c := ⟨z,j,t⟩
      exact ⟨c,u,rfl,unique X i (p c u).1 l⟩
    rintro ⟨c,u,rfl,rfl⟩;exact (p c u).1
  refine ⟨⟨row,len,kid,_,(R5WArrivals.named R X.root.names X.root.cut_read).forget,r,fun c u => (p c u).2.1,
    fun c u => (p c u).2.2.1,rfl⟩,?_,G,fun c u => (p c u).1⟩
  intro c u
  obtain ⟨z,j,v,t,f,_,b⟩ := (p c u).2.2.2
  exact ⟨z,j,v,t,f,b⟩

end
end R5HighBlocks.Rows
