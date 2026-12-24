import R5WLetterRowsScan
/-! 数字实址保留高度路径。旧出口在原签发链上按同一个物理号复制日志。 -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace R5WLetterRows
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open BoundedDef HeadClock R5WDescent R5WBranches R5WFreeze R5WInternal
open R5WTerminal R5WBodies
open _root_.OmegaY.PTO.Gap.Thin.Canonical
noncomputable section
variable {U X : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  {Γ : Set (X → Old V)} {r x y t : X → Old V}
  [LinearOrder (Num V)] [Zero (Num V)] (R : RawModel (Tests V))
  (names : BareRun.Named H)

def Reuse (H : HeadData V) (r y x : Old V) :=
  ∃ p, Respond R H y p ∧ Inherit R H r p y x

def Store (H : HeadData V) (r y x : Old V) :=
  Reuse R H r y x ∨ ((¬ ∃ a, Reuse R H r y a) ∧ x = y)

abbrev Target (H : HeadData V) := R5WTerminal.Test H
  (fun b y => address R (R.left b) (R.right b) = y)

abbrev Grid (H : HeadData V) := R5WBlocks.Scan.Grid H R scan width

def Write (G : Grid R H) (s j x : Old V) := ∃ r q, Graph.Pair (part V) s r q ∧
  ∃ g, G.rel q g ∧ ∃ b, Graph.Entry (part V) g j b ∧ ∃ y, Target R H b y ∧ Store R H r y x

include names

theorem reuse_form (a : Term Γ r) (b : Term Γ y) (c : Term Γ x) :
    Form V Γ (fun z => Reuse R H (r z) (y z) (x z)) := by
  refine Form.ex H ?_
  intro Y Δ π m p v
  exact (respond_form R names (m.term b) v).and (inherit_form R names (m.term a) v (m.term b) (m.term c))

theorem store_form (a : Term Γ r) (b : Term Γ y) (c : Term Γ x) :
    Form V Γ (fun z => Store R H (r z) (y z) (x z)) := by
  refine (reuse_form R names a b c).or ((Form.ex H ?_).neg.and (Form.eq c b))
  intro Y Δ π m w h
  exact reuse_form R names (m.term a) (m.term b) h

theorem target_form (a : Term Γ t) (b : Term Γ y) : Form V Γ (fun z => Target R H (t z) (y z)) := by
  have f := test_form R names ((address_pr.comp Raw.PR.id.left).eq Raw.PR.id.right) a b
  simpa only [R.left_pair,R.right_pair] using f

theorem cell (G : Grid R H) : Nonempty (Cell V (Write R G)) := by
  apply Form.cell H
  let Δ := ({fun z => z.1.1,fun z => z.1.2,Prod.snd} : Set ((Old V × Old V) × Old V → Old V))
  have s : Term Δ (fun v => v.1.1) := .inl (.inl rfl)
  have i : Term Δ (fun v => v.1.2) := .inl (.inr (.inl rfl))
  have x : Term Δ Prod.snd := .inl (.inr (.inr rfl))
  refine Form.ex H ?_
  intro Y Ψ π m r a
  refine Form.ex H ?_
  intro Z Θ ρ n q b
  refine (Form.pair ((m.trans n).term s) (n.term a) b).and (Form.ex H ?_)
  intro T Ω σ k g c
  refine (Form.ofRule G.rule (k.term b) c).and (Form.ex H ?_)
  intro J Γ τ l v d
  have w := n.trans (k.trans l)
  refine (Form.entry (l.term c) ((m.trans w).term i) d).and (Form.ex H ?_)
  intro L Φ υ u y e
  exact (target_form R names (u.term d) e).and (store_form R names ((w.trans u).term a) e
    ((m.trans (w.trans u)).term x))

omit names

def ticket (H : HeadData V) (r : Old V) (q : Num V) := NameCode.pair H r (numeral H q)

theorem spell (G : Grid R H) (r : Old V) (q : Num V) (i x : Old V) :
    Write R G (ticket H r q) i x ↔ ∃ j, j < count R q ∧ i = numeral H j ∧
      Store R H r (numeral H (child R q j)) x := by
  have t (j y) : Target R H (numeral H (scan.record R width q j)) y ↔ y = numeral H (child R q j) := by
    constructor
    · rintro ⟨b,w,e,rfl,l⟩
      obtain rfl := OldInduction.old_inj H e
      simp only [R5WBlocks.Scan.record,R.left_pair,R.right_pair] at l
      rw [← l];rfl
    rintro rfl
    apply test_num.mpr
    simp only [R5WBlocks.Scan.record,R.left_pair,R.right_pair];rfl
  constructor
  · rintro ⟨u,v,p,g,h,b,l,y,z,a⟩
    obtain ⟨rfl,rfl⟩ := (NameCode.pair_spec H r (numeral H q)).injective p
    obtain rfl := (G.read _ _).mp h
    have d := (G.dom q).domain l
    let j : Num V := ⟨i.val,OldInduction.down H _ _ d⟩
    obtain ⟨m,rfl⟩ := (G.exactAt q j b).mp l
    obtain rfl := (t j y).mp z
    exact ⟨_,m,rfl,a⟩
  rintro ⟨j,l,rfl,a⟩
  exact ⟨_,_,NameCode.pair_spec H _ _,_,(G.read _ _).mpr rfl,_,(G.exactAt _ _ _).mpr ⟨l,rfl⟩,
    _,(t j _).mpr rfl,a⟩

variable {s a : Old V} {w p : Num V}

theorem reuse_iff (h : Reply R (head R w) p) :
    Reuse R H s (numeral H w) a ↔ Inherit R H s (numeral H p) (numeral H w) a := by
  refine ⟨?_,fun f => ⟨_,test_num.mpr h,f⟩⟩
  rintro ⟨_,⟨i,j,e,rfl,v⟩,g⟩
  obtain rfl := OldInduction.old_inj H e
  rwa [reply_unique R h v]

theorem store_closed (no : ∀ p, ¬ Reply R (head R w) p) :
    Store R H s (numeral H w) a ↔ a = numeral H w := by
  have f (y : Old V) : ¬Reuse R H s (numeral H w) y := by
    rintro ⟨_,⟨i,j,e,_,v⟩,_⟩
    obtain rfl := OldInduction.old_inj H e
    exact no j v
  simp [Store,f]

def Slots (H : HeadData V) (s : Old V) := ∀ p w, let A := Inherit R H s (numeral H p) (numeral H w)
  ((∃ y, A y) → Has R H s p) ∧ (Has R H s p → ∃! y, A y)

theorem store_open (slot : Slots R H s) (h : Reply R (head R w) p) (mem : Has R H s p) :
    Store R H s (numeral H w) a ↔ Inherit R H s (numeral H p) (numeral H w) a := by
  have e := ((slot p w).2 mem).exists
  simp only [Store,reuse_iff R h,e,not_true_eq_false,false_and,or_false]

theorem store_unique (slot : Slots R H s) (w : Num V) : ∃! a, Store R H s (numeral H w) a := by
  by_cases e : ∃ a, Reuse R H s (numeral H w) a
  · obtain ⟨a,q,⟨j,p,h,rfl,r⟩,u⟩ := e
    obtain rfl := OldInduction.old_inj H h
    have f := (slot p w).1 ⟨a,u⟩
    simp only [store_open R slot r f]
    exact (slot p w).2 f
  exact ⟨_,.inr ⟨e,rfl⟩,fun a t => (t.resolve_left fun l => e ⟨a,l⟩).2⟩

include names in
theorem build (G : Grid R H) (slot : Slots R H s) (q : Num V) :
    ∃ g, Written (Write R G) (ticket H s q) g ∧ Graph.OnDomain (part V) g (numeral H (count R q)) ∧
      ∀ j, j < count R q → ∃ y, R5WDescent.At H g j y ∧ Store R H s (numeral H (child R q j)) y := by
  obtain ⟨c⟩ := cell R names G
  choose kid spec using fun j => (store_unique R slot (child R q j)).exists
  have ord (i j : Num V) : i < j ↔ Mem (part V) (numeral H i) (numeral H j) := by
    rw [← congrFun (congrFun R.less i) j];exact num_lt names _ _
  obtain ⟨g,b,l,t⟩ := c.build (H := H) (r := ticket H s q) (n := count R q) (kid := kid) (by
    intro i x
    rw [spell]
    exact exists_congr fun j => and_congr (ord _ _) (and_congr Iff.rfl
      ⟨fun p => (store_unique R slot _).unique p (spec j),by rintro rfl;exact spec j⟩))
  exact ⟨_,b,l,fun j h => ⟨_,t j ((ord _ _).mp h),spec j⟩⟩

include names in
theorem write_def (G : Grid R H) : Bare.Endpoint.Local.Def H (up {old} old)
    (fun z => Written (Write R G) z.1 z.2) := by
  obtain ⟨c⟩ := cell R names G
  have f := Form.ofRule (Γ := {Prod.fst,Prod.snd}) c.form.some (x := Prod.fst) (y := Prod.snd)
    (.inl (.inl rfl)) (.inl (.inr rfl))
  obtain ⟨φ,m,e,h,t⟩ := f
  refine (Bare.Endpoint.Local.Def.head H m e ?_).congr t
  intro i
  rcases h i with (p|p)|⟨u,p⟩
  · rw [p];exact (show Bare.Endpoint.Local.Term H {old} (old (V := V)) from .inl rfl).fst _
  · rw [p];exact Bare.Endpoint.Local.Term.snd _ _ _
  rw [show e i = fun _ => u from funext p]
  exact .const _ (.old u.property)
end
end R5WLetterRows
