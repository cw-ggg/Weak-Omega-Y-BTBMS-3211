import R5WTerminalChain
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace R5WTerminal
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open BoundedDef HeadClock R5WDescent R5WBranches R5WFreeze R5WInternal
open _root_.OmegaY.PTO.Gap.Thin.Canonical
noncomputable section
variable {U X : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  {Γ : Set (X → Old V)} {x y z g a : X → Old V}
  [LinearOrder (Num V)] [Zero (Num V)] (R : RawModel (Tests V))
  (names : BareRun.Named H)

def Test (H : HeadData V) (P : Num V → Num V → Prop) (u v : Old V) :=
  ∃ i j, u = numeral H i ∧ v = numeral H j ∧ P i j

omit [LinearOrder (Num V)] [Zero (Num V)] in
theorem test_num {P : Num V → Num V → Prop} {i j : Num V} :
    Test H P (numeral H i) (numeral H j) ↔ P i j := by
  refine ⟨?_,fun p => ⟨_,_,rfl,rfl,p⟩⟩
  rintro ⟨_,_,l,t,p⟩
  obtain rfl := OldInduction.old_inj H l
  obtain rfl := OldInduction.old_inj H t
  exact p

include names in
theorem test_form {P : Raw.Pred} (h : Raw.PRPred P) (w : Term Γ x) (d : Term Γ y) :
    Form V Γ (fun t => Test H (fun i j => P R (R.pair i j)) (x t) (y t)) := by
  obtain ⟨_,⟨f⟩,r⟩ := R5WBlocks.rule R names h
  refine ((Form.mem w (Term.const (NatPlus.wObj H))).and
    ((Form.mem d (Term.const (NatPlus.wObj H))).and (Form.ofRule f w d))).congr ?_
  intro v
  constructor
  · rintro ⟨a,b,l⟩
    obtain ⟨i,e⟩ := NatPlus.numbers H _ a
    obtain ⟨j,m⟩ := NatPlus.numbers H _ b
    rw [← e,← m] at l
    exact ⟨_,_,e.symm,m.symm,(r i j).mp l⟩
  rintro ⟨i,j,l,k,p⟩
  rw [l,k]; exact ⟨NatPlus.mem H _,NatPlus.mem H _,(r i j).mpr p⟩

abbrev Respond (H : HeadData V) := Test H (fun i j => Reply R (head R i) j)
abbrev Number (H : HeadData V) := Test H (fun i j => phys R i = j)

include names in
theorem respond_form (w : Term Γ x) (d : Term Γ y) :
    Form V Γ (fun t => Respond R H (x t) (y t)) := by
  have h := test_form R names (reply_pr Raw.PR.id.left Raw.PR.id.right) w d
  simpa only [R.left_pair,R.right_pair] using h

include names in
theorem number_form (w : Term Γ x) (d : Term Γ y) :
    Form V Γ (fun t => Number R H (x t) (y t)) := by
  have h := test_form R names ((phys_pr.comp Raw.PR.id.left).eq Raw.PR.id.right) w d
  simpa only [R.left_pair,R.right_pair] using h

def Add (_H : HeadData V) (g p b f : Old V) := ∀ w, Mem (part V) w f ↔
  Mem (part V) w g ∨ Graph.Pair (part V) w p b

omit [LinearOrder (Num V)] [Zero (Num V)] in
theorem add_num {i : Num V} {b : O H} {f t : Old V} :
    Add H t (numeral H i) (obj H b) f ↔ f = put H t i b := by
  have h (w) : Mem (part V) w (put H t i b) ↔ _ :=
    (NameCode.adjoin H t (NameCode.pair H (numeral H i) (obj H b))).choose_spec w
  simp only [Add,← NameCode.pair_eq (H := H),eq_comm (a := NameCode.pair H _ _),← h]
  exact ⟨fun e => Image.ext H.model e,by intro e;rw [e];simp⟩

omit [LinearOrder (Num V)] [Zero (Num V)] in
theorem add_form (H : HeadData V) (u : Term Γ g) (l : Term Γ z) (k : Term Γ a) (b : Term Γ x) :
    Form V Γ (fun v => Add H (g v) (z v) (a v) (x v)) := by
  refine Form.all H ?_
  intro Y Δ π m w t
  exact (Form.mem t (m.term b)).iff ((Form.mem t (m.term u)).or (Form.pair t (m.term l) (m.term k)))

def Log (H : HeadData V) (r z f : Old V) :=
  (Mem (part V) r (NatPlus.wObj H) ∧ ∃ p, Respond R H z p ∧ Add H (emptyLog H) p (obj H (zero H)) f) ∨
  ∃ b s, Packed H r b s z f

def Fresh (H : HeadData V) (a : O H) (r z p y x : Old V) :=
  Number R H z p ∧ ∃ f g, Log R H r z f ∧ Add H f p (obj H a) g ∧ Packed H x (obj H a) r y g

def Inherit (H : HeadData V) (r p y x : Old V) := ∃ t,
  Chain H r t ∧ ∃ w, Place H t w ∧ Respond R H w p ∧ CopyAt H t y x

def Make (H : HeadData V) (a : O H) (r z y x : Old V) :=
  ((¬∃ p, Respond R H y p) ∧ x = y) ∨ ∃ p, Respond R H y p ∧
    (Fresh R H a r z p y x ∨ (¬Number R H z p ∧ Inherit R H r p y x))

section
variable {r f t p u : Old V} {b : O H} {i j k : Num V}

theorem log_num (l : Load R H r i f) : Log R H r (numeral H i) t ↔ t = f := by
  rcases l.2 with ⟨rfl,j,q,rfl⟩|⟨b,s,rfl⟩
  · refine ⟨fun h => ?_,by rintro rfl;exact .inl ⟨NatPlus.mem H i,_,test_num.mpr q,add_num.mpr rfl⟩⟩
    obtain ⟨_,_,⟨_,_,v,rfl,a⟩,g⟩ := h.resolve_right (by rintro ⟨_,_,w⟩;exact w.1 (NatPlus.mem H _))
    obtain rfl := OldInduction.old_inj H v
    rw [reply_unique R q a];exact add_num.mp g
  have v := packed H b s i f
  refine ⟨fun h => ?_,by rintro rfl;exact .inr ⟨_,_,v⟩⟩
  obtain ⟨_,_,h⟩ := h.resolve_left fun w => v.1 w.1
  exact (h.unique v).2.2.2

theorem fresh_num (l : Load R H r i f) :
    Fresh R H b r (numeral H i) (numeral H k) (numeral H j) u ↔
      phys R i = k ∧ u = pack H b r j (put H f k b) := by
  refine ⟨?_,fun e => ⟨test_num.mpr e.1,_,_,(log_num R l).mpr rfl,add_num.mpr rfl,e.2 ▸ packed ..⟩⟩
  rintro ⟨p,_,_,h,a,t⟩
  obtain rfl := (log_num R l).mp h
  obtain rfl := add_num.mp a
  exact ⟨(test_num (P := fun i j => phys R i = j)).mp p,t.eq (packed ..)⟩

theorem inherit_num (l : Load R H (numeral H i) i f) :
    Inherit R H (numeral H i) (numeral H k) (numeral H j) u ↔
      Reply R (head R i) k ∧ u = numeral H j := by
  simp only [Inherit,chain_num,exists_eq_left,place l,Respond,test_num,copy_num]

theorem inherit_pack (l : Load R H (pack H b r i f) i f) :
    Inherit R H (pack H b r i f) (numeral H k) (numeral H j) u ↔
      (Reply R (head R i) k ∧ u = pack H b r j f) ∨ Inherit R H r (numeral H k) (numeral H j) u := by
  simp only [Inherit,chain_pack,or_and_right,exists_or,exists_eq_left,place l,Respond,test_num,copy_pack]

theorem make_none (a : O H) (no : ∀ p, ¬ Reply R (head R j) p) :
    Make R H a r (numeral H i) (numeral H j) u ↔ u = numeral H j := by
  have n : ∀ p, ¬Respond R H (numeral H j) p := by
    rintro _ ⟨_,_,h,_,e⟩
    obtain rfl := OldInduction.old_inj H h
    exact no _ e
  simp [Make,n]

theorem make_reply (a : O H) (l : Load R H r i f) (rep : Reply R (head R j) k) :
    Make R H a r (numeral H i) (numeral H j) u ↔
      ((phys R i = k ∧ u = pack H a r j (put H f k a)) ∨
        (phys R i ≠ k ∧ Inherit R H r (numeral H k) (numeral H j) u)) := by
  have h (p) : Respond R H (numeral H j) p ↔ p = numeral H k := by
    refine ⟨?_,by rintro rfl;exact test_num.mpr rep⟩
    rintro ⟨_,_,e,rfl,v⟩
    obtain rfl := OldInduction.old_inj H e
    rw [reply_unique R v rep]
  simp only [Make,h,exists_eq,not_true_eq_false,false_and,false_or,exists_eq_left,
    fresh_num R l,Number,test_num]
end
end
end R5WTerminal
