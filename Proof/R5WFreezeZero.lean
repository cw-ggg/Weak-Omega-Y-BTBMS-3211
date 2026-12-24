import R5WFreezeRows
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace R5WFreeze
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open BoundedDef HullTriangle HeadClock R4Forest R5WDescent R5WChoose R5WRegister R5WLogic
open R5WInternal R5WBranches R5WPool
open _root_.OmegaY.PTO.Gap.Thin.Canonical
noncomputable section
variable {U X : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  {Γ : Set (X → U)} [LinearOrder (Num V)] [Zero (Num V)] (R : RawModel (Tests V))
open R5WCode Formula Classical
variable {m : ℕ} {D : Decoder m} {d : Num V → Num V} {u : Num V → Old V}
  {K S : Type} [LinearOrder K] {k : Old V → K}

def FitsOld (H : HeadData V) (d : Num V → Num V) (x : Old V) :=
  ∃ z, R5WMixed.Fits R d z ∧ numeral H z = x

theorem fit_dom (names : BareRun.Named H) (ad : Admissible H (numeral H ∘ d)) :
    ∃ b : Old V, ∀ x, Mem (part V) x b ↔ FitsOld R H d x := by
  obtain ⟨g,t⟩ := ad
  have l := loc_pr.comp Raw.PR.id.right
  have test := (Raw.PR.id.left.lt l.left.left).neg.and
    ((Raw.PR.id.left.lt l.left.right).neg.and (l.right.lt (len_pr l.left.left)))
  obtain ⟨_,⟨f⟩,spec⟩ := R5WBlocks.rule R names test
  obtain ⟨r,read⟩ := f.square H (NatPlus.wObj H)
  have a (z y) : Graph.Entry (part V) r (numeral H z) (numeral H y) ↔
      word R y ≤ z ∧ base R y ≤ z ∧ col R y < len R (word R y) := by
    refine (read _ _ (NatPlus.mem H _) (NatPlus.mem H _)).trans ((spec z y).trans ?_)
    simp only [R.left_pair,R.right_pair,not_lt]
  let q := bounded 8 5 (bounded 9 5 (.and (Graph.entry 6 8 9) (Graph.entry 7 9 0)))
  have m : Matrix false q := .bd _ _ (by decide) (.bd _ _ (by decide)
    (.both (Pure.entry_matrix _ _ _) (Pure.entry_matrix _ _ _)))
  have fr : ¬q.free false 2 := by
    have l := Pure.entry_slots 6 8 9 2
    have h := Pure.entry_slots 7 9 0 2
    simp only [q,Thin.bounded,bel,free];grind
  let σ := update (update (fun _ => NatPlus.wObj H) 6 g) 7 r
  obtain ⟨b,e⟩ := H.model.separate q m fr σ (fun _ _ => False)
  refine ⟨b,fun x => ?_⟩
  rw [e]
  simp (disch := decide) only [q,σ,Thin.bounded,bel,Real,Graph.entry_real,update_self,update_of_ne]
  constructor
  · rintro ⟨mx,i,mi,z,mz,eq,h⟩
    obtain ⟨n,rfl⟩ := NatPlus.numbers H _ mi
    obtain ⟨v,rfl⟩ := NatPlus.numbers H _ mz
    obtain ⟨y,rfl⟩ := NatPlus.numbers H _ mx
    have e := OldInduction.old_inj H ((t.2 n _).mp eq)
    subst v
    exact ⟨_,⟨n,(a _ _).mp h⟩,rfl⟩
  rintro ⟨z,⟨i,f⟩,rfl⟩
  exact ⟨NatPlus.mem H z,_,NatPlus.mem H i,_,NatPlus.mem H (d i),(t.2 i _).mpr rfl,(a _ _).mpr f⟩

/-- Normalize keys on unused inputs to make the full edge test independent
of what the mixed comparator happens to do outside its certified domain. -/
structure Front (H : HeadData V) (D : Decoder m) (d : Num V → Num V) (k : Old V → K) : Prop where
  orders : R5WMixed.Orders R H D d k
  outside : ∀ x y, ¬FitsOld R H d x → FitsOld R H d y →
    (k y < k x ↔ ¬Mem (part V) x (NatPlus.wObj H))

def front (H : HeadData V) (d : Num V → Num V) (k : Old V → K) (x : Old V) : WithTop (WithBot K) :=
  if FitsOld R H d x then ↑(↑(k x) : WithBot K) else
    if Mem (part V) x (NatPlus.wObj H) then ↑(⊥ : WithBot K) else ⊤

theorem front_spec (a : R5WMixed.Orders R H D d k) : Front R H D d (front R H d k) := by
  constructor
  · intro x y l r
    simp only [front,if_pos (show FitsOld R H d (numeral H x) from ⟨_,l,rfl⟩),
      if_pos (show FitsOld R H d (numeral H y) from ⟨_,r,rfl⟩),WithTop.coe_lt_coe,
      WithBot.coe_lt_coe,a x y l r]
  intro x y l r
  by_cases h : Mem (part V) x (NatPlus.wObj H) <;> simp [front,l,r,h]

/-- The left argument of Edge is unrestricted. It can be a positive record,
an unused numeral, or a numerical child with no ticket in this particular run. -/
theorem front_rule (names : BareRun.Named H) (old : Admissible H (numeral H ∘ d))
    (ad : Admissible H u) (s : Source R D d) (w : ∀ i, R5WBlocks.member H R d (u i))
    (a : Front R H D d k) : Nonempty (R5WRead.Rule V (fun x y => Ticket R H u y ∧ k y < k x)) := by
  obtain ⟨b,domain⟩ := R5WMixed.domain R names ad
  obtain ⟨f,ok⟩ := fit_dom R names old
  obtain ⟨_,⟨r⟩,spec⟩ := R5WBlocks.rule R names
    (R5WMixed.before_pr D (loc_pr.comp Raw.PR.id.right) (loc_pr.comp Raw.PR.id.left))
  obtain ⟨t,h⟩ := r.square H (NatPlus.wObj H)
  let q := Formula.and (bel 5 7) (.imp (bel 0 8) (.and (bel 0 9) (Graph.entry 10 0 5)))
  have m : Matrix false q := .both (.mem _ _) (Val.imp_matrix (.mem _ _)
    (.both (.mem _ _) (Pure.entry_matrix _ _ _)))
  have fr (i) (g : q.free false i) : i = 0 ∨ i = 5 ∨ 7 ≤ i := by
    have p := Pure.entry_slots 10 0 5 i
    simp only [q,Formula.imp,bel,free] at g;grind only
  let σ := update (update (update (fun _ => b) 8 (NatPlus.wObj H)) 9 f) 10 t
  refine ⟨q,m,fr,σ,?_⟩
  intro ζ e
  simp (disch := decide) only [q,real_imp,bel,Real,Graph.entry_real,
    e 7 (by decide),e 8 (by decide),e 9 (by decide),e 10 (by decide),σ,update_self,update_of_ne]
  change (Mem (part V) (ζ 5) b ∧ (Mem (part V) (ζ 0) (NatPlus.wObj H) →
    Mem (part V) (ζ 0) f ∧ Graph.Entry (part V) t (ζ 0) (ζ 5))) ↔ _
  rw [domain,ok]
  refine and_congr_right fun p => ?_
  obtain ⟨y,ey,ly⟩ := R5WMixed.ticket R s w p
  by_cases c : FitsOld R H d (ζ 0)
  · obtain ⟨x,lx,ex⟩ := c
    rw [and_iff_right (show FitsOld R H d (ζ 0) from ⟨x,lx,ex⟩),← ex,ey,
      imp_iff_right (NatPlus.mem H x),h _ _ (NatPlus.mem H x) (NatPlus.mem H y)]
    exact (spec x y).trans (by rw [R.left_pair,R.right_pair];exact (a.orders y x ly lx).symm)
  rw [a.outside _ _ c ⟨_,ly,ey.symm⟩]
  simp [c]

variable {n : ℕ} {M : Thin.Model true (n+1) V}

theorem zero_squares (names : BareRun.Named M.toHeadData) (old : Admissible M.toHeadData (numeral M.toHeadData ∘ d))
    (ad : Admissible M.toHeadData u) (s : Source R D d) (w : ∀ i, R5WBlocks.member M.toHeadData R d (u i))
    (F : Fibre M.toHeadData K S) (a : Front R M.toHeadData D d F.key)
    (tickets : ∀ x, F.member x ∧ F.name x = ↑(zero M.toHeadData) ↔ Ticket R M.toHeadData u x) :
    OnSquares M (Edge F ↑(zero M.toHeadData)) := by
  obtain ⟨f⟩ := front_rule R names old ad s w a
  apply of_old
  intro b
  obtain ⟨g,e⟩ := f.square M.toHeadData b
  exact ⟨g,fun x y l r => (e _ _ l r).trans (and_congr (tickets y).symm Iff.rfl)⟩
end
end R5WFreeze
