import R5WReadHead
import R5WReadPool

/-! Local data at a single retained issue. The rules inspect one mother or
one pair of children at a time. They do not quantify over bad sequences. -/
set_option autoImplicit false
namespace R5WRead
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin OmegaY.PTO.Gap.Reduct
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second Function
open BoundedDef HullTriangle HeadClock R4Forest R5WDescent
open _root_.OmegaY.PTO.Gap.Thin.Canonical
variable {U E K S L J : Type} {V : ℕ → U → U → Prop} {H : HeadData V} {A : Raw (Tests V)}
  [LinearOrder K] [LinearOrder S] [LinearOrder L] [LinearOrder J]

abbrev Letter (H : HeadData V) (K L : Type) := Lex (Label H × Lex (Bool × Lex (L ⊕ K)))

noncomputable def letter (F : Fibre H K S) (C : Table (Old V) Unit L J)
    (tag : Old V → Label H) (flag : Old V → Bool) (x : Old V) : Letter H K L := by
  classical
  exact toLex (tag x,toLex (flag x,toLex (if tag x = ⊥ then Sum.inl (C.key x) else Sum.inr (F.key x))))

variable {F Z : Fibre H K S} {C : Table (Old V) Unit L J} {slots : Slots H}
  {a : O H} {g : Old V} {ok : Old V → Prop}

omit [LinearOrder S] [LinearOrder J] in
theorem letter_lt {tag : Old V → Label H} {flag : Old V → Bool} {x y : Old V}
    (lt : letter F C tag flag x < letter F C tag flag y) :
    tag x < tag y ∨ tag x = tag y ∧ (flag x < flag y ∨ flag x = flag y ∧
      (tag x = ⊥ → C.key x < C.key y) ∧ (tag x ≠ ⊥ → F.key x < F.key y)) := by
  simp only [letter,Prod.Lex.lt_iff,ofLex_toLex] at lt
  rcases lt with l|⟨e,f|⟨b,k⟩⟩
  · exact .inl l
  · exact .inr ⟨e,.inl f⟩
  refine .inr ⟨e,.inr ⟨b,?_,?_⟩⟩ <;> intro p <;> simpa [← e,p] using k

/-- `ok` specifies which mothers may occur. `direct r x` marks a new child
whose one-empty-query parent is r. `enroll` only tests that one entry in
the registered request. `cover` gives the two alternative payment witnesses. -/
structure Body [LinearOrder (Num V)] [OrderBot (Num V)]
    (D : Tails (Num V) (Old V)) (F Z : Fibre H K S) (C : Table (Old V) Unit L J)
    (slots : Slots H) (a : O H) (ok : Old V → Prop) where
  row : Old V → Old V
  len : Old V → Num V
  kid : Old V → Num V → Old V
  tag : Old V → Label H
  flag : Old V → Bool
  direct : Old V → Old V → Prop
  low : Def V (up {old} (mark (H := H))) (fun z => tag z.1 = ↑z.2)
  dom : ∀ r, ok r → Graph.OnDomain (part V) (row r) (OldInduction.old H (len r))
  cell : ∀ r, ok r → ∀ j, j < len r → At H (row r) j (kid r j)
  table : Old V → Old V → Prop
  form : Rule V table
  read : ∀ r, ok r → ∀ y, table r y ↔ row r = y
  same : Old V → Old V → Prop
  test : Rule V same
  eq : ∀ r s, ok r → ok s → ∀ j, j < len r → j < len s →
    (same (kid r j) (kid s j) ↔ letter F C tag flag (kid r j) = letter F C tag flag (kid s j))
  weak : ∀ r, ok r → ∀ i j, i ≤ j → j < len r →
    letter F C tag flag (kid r j) ≤ letter F C tag flag (kid r i)
  firstDiff : ∀ r s, ok r → ok s → Z.key s < Z.key r →
    ∃ i, i < len r ∧ (∀ j, j < i → j < len r ∧ j < len s ∧
      letter F C tag flag (kid r j) = letter F C tag flag (kid s j)) ∧
      (i < len s → letter F C tag flag (kid s i) < letter F C tag flag (kid r i))
  cover : ∀ r, ok r → ∀ j, j < len r → let x := kid r j
    (tag x = ⊥ ∧ C.member x ∧ ∃ z, C.selected D z ∧ C.key x < C.key z ∧ C.size x < C.size z) ∨
    (∃ i b z, slots.atSlot r i b ∧ tag x = ↑b ∧ F.member x ∧ F.name x = ↑b ∧
      F.selected D z ∧ F.name z = ↑b ∧ F.key x < F.key z ∧ F.size x < F.size z) ∨
    (tag x = ↑a ∧ direct r x)
  enroll : ∀ g, Issued H a g → Graph.OnDomain (part V) g (NatPlus.wObj H) →
    ∀ n r, At H g n r → ok r → ∀ x, direct r x → F.member x ∧ F.name x = ↑a

/-- No descent or graph-existence condition on the bottom pool occurs in
`Body`. The output also specifies the actual source entry for each child. -/
theorem readback (names : BareRun.Named H) (h : letI := numOrder H; KeyDecode.Numbers A)
    {d : Num V → Old V} (ticket : Issued H a g) (rep : Represents H g d)
    (valid : ∀ n, ok (d n)) (high : ∀ n i b, slots.atSlot (d n) i b → b < a) :
    letI := numOrder H
    letI := numBot (H := H) h
    ∀ D : Tails (Num V) (Old V), D.admissible = Admissible H →
    ∀ P : Body D F Z C slots a ok, StrictAnti (Z.key ∘ d) →
    ∃ v, F.candidate D ↑a v ∧ ∀ k, ∃ n j, At H g n (d n) ∧
      At H (P.row (d n)) j (v k) ∧ P.direct (d n) (v k) := by
  letI := numOrder H
  letI := numBot (H := H) h
  intro D adm P desc
  obtain ⟨R,_,len,kid,key⟩ := makeRows (r := P.row ∘ d) ⟨g,rep⟩ P.form
    (fun n => P.read _ (valid n)) (P.len ∘ d) (P.kid ∘ d) (letter F C P.tag P.flag)
    (fun n => P.dom _ (valid n)) (fun n => P.cell _ (valid n)) P.test
    (fun n m => P.eq _ _ (valid n) (valid m))
  have weak : R.Weak := by
    unfold Rows.Weak Rows.val
    rw [len,kid,key]
    exact fun n => P.weak _ (valid n)
  have earlier (n m) (l : n < m) : R.Earlier m n := by
    unfold Rows.Earlier Rows.Match Rows.val
    rw [len,kid,key]
    exact P.firstDiff _ _ (valid n) (valid m) (desc l)
  have order (x y) (_ : R.used x) (_ : R.used y) (u : R.key x < R.key y) :
      P.tag x < P.tag y ∨ P.tag x = P.tag y ∧ P.flag x ≤ P.flag y := by
    rw [key] at u
    rcases letter_lt u with v|⟨v,t|⟨t,_⟩⟩
    · exact .inl v
    · exact .inr ⟨v,t.le⟩
    exact .inr ⟨v,t.le⟩
  let W : Split R := ⟨P.tag,P.flag,P.low,order⟩
  have law : Charges D F C slots d a W := by
    constructor
    · intro x y _ _ lt eq f
      rw [key] at lt
      exact (((letter_lt lt).resolve_left eq.not_lt).2.resolve_left f.not_lt).2
    intro n j l
    rw [len] at l
    simp only [W,kid,comp_apply]
    rcases P.cover _ (valid n) j l with p|⟨i,b,z,slot,t,mem,exit,sel,lab,u,v⟩|⟨t,e⟩
    · exact .inl p
    · exact .inr ⟨mem,exit.trans t.symm,.inr ⟨i,b,z,slot,t,sel,lab,u,v⟩⟩
    obtain ⟨mem,exit⟩ := P.enroll g ticket rep.1 n _ ((rep.2 n _).mpr rfl) (valid n) _ e
    exact .inr ⟨mem,exit.trans t.symm,.inl t⟩
  obtain ⟨v,run,use⟩ := candidate names h weak W D adm law earlier
  refine ⟨v,run,?_⟩
  intro k
  obtain ⟨⟨n,j,l,e⟩,t⟩ := use k
  rw [len] at l
  rw [kid,comp_apply] at e
  change P.tag (v k) = ↑a at t
  rw [← e] at t ⊢
  refine ⟨n,j,(rep.2 n _).mpr rfl,P.cell _ (valid n) _ l,?_⟩
  rcases P.cover _ (valid n) j l with ⟨b,_⟩|⟨i,b,_,slot,u,_⟩|⟨_,z⟩
  · exact (WithBot.coe_ne_bot (t.symm.trans b)).elim
  · exact ((high n i b slot).ne (WithBot.coe_eq_coe.mp (u.symm.trans t))).elim
  exact z

#print axioms readback
end R5WRead
