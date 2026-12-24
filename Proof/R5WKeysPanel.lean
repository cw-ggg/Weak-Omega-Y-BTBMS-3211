import R5WKeysBody
import R5WChangesCut
import R5WFreezeSquares
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace R5WKeys
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open BoundedDef (up)
open HullTriangle (mark)
open Bare.Endpoint.Local
open HeadClock R4Forest R5WDescent R5WChoose R5WRegister R5WLogic
open R5WInternal R5WBranches R5WPool R5WFreeze R5WChanges Classical
open _root_.OmegaY.PTO.Gap.Thin.Canonical
noncomputable section
variable {U X A B : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  {Γ : Set (X → U)} [LinearOrder (Num V)] [Zero (Num V)] (R : RawModel (Tests V))
  [LinearOrder A] [LinearOrder B]
open R5WChart (Event Scan)
variable {K : Type} [LinearOrder K] {n : ℕ} {P : R5WChart.Source H n X}
  {D : Five H (n+2)} {L : Scan P D} {C : Events V (Event P)} {S : Setup C H n K (O H)}
  {names : BareRun.Named H} {u : Num V → Old V} {adm : Admissible H u}
  {k : Keys V K} {p : Parts H A B} {x y : Old V} {i j : Num V}

omit [LinearOrder A] in
theorem live (f : Old V → Num V → A) (x : Old V) (i : Num V) :
    cell R H f x i ≠ ⊥ ↔ i < lengthAt R H x := by
  unfold cell;split <;> simp_all

omit [LinearOrder A] in
theorem second (f : Old V → Num V → A) {v : O H ×ₗ A} (h : cell R H f x i = ↑v) :
    (ofLex v).2 = f x i := by
  unfold cell at h
  split at h
  · rw [← WithBot.coe_eq_coe.mp h];rfl
  exact (WithBot.bot_ne_coe h).elim

omit [LinearOrder A] in
theorem label_at (f : Old V → Num V → A) (h : i < lengthAt R H x → ∃ a, consult R H x i a) :
    R5WFreeze.label R H x i = R5WChanges.label (cell R H f x i) := by
  unfold cell
  split
  · rename_i l
    obtain ⟨a,b⟩ := h l
    rw [parent,(label_iff R).mpr b];rfl
  rename_i no
  rcases R5WFreeze.support R x i (H := H) with a|⟨_,_,_,a⟩
  · exact a
  obtain ⟨z,g,q,_,b,_⟩ := (label_iff R).mp a
  exact (no (by rw [lengthAt,address_eq R q];exact b.1)).elim

variable {R}

theorem localKey (names : BareRun.Named H) (a : Reads R p k) : Safe.LocalKey H k := by
  have x : Term H {old} (old (V := V)) := .inl rfl
  let Z := ((Old V × Num V) × Old V) × Num V
  refine (before_test R names p (x := fun z : Z => z.1.1.1) (y := fun z => z.1.2)
    (i := fun z => z.1.1.2) (j := Prod.snd) (((x.fst nat).fst old).fst nat) ((Term.snd H _ _).fst _)
    (Eval.number H (((Term.snd H _ _).fst _).fst _)) (Eval.number H (Term.snd H _ _))).congr ?_
  exact fun _ => (a.compare ..).symm

variable (m : Matches R names adm L k S) (a : Reads R p k) (W : Bits V)

structure Valid (R : RawModel (Tests V)) (L : Scan P D) (p : Parts H A B) (T : Event P → Fibre H K (O H)) : Prop where
  len : ∀ t x, (T t).member x → L.len x ≤ lengthAt R H x
  read : ∀ t x, (T t).member x → L.cut t x < lengthAt R H x → ∃ b, consult R H x (L.cut t x) b
  decrease : ∀ t x, (T t).member x → ∀ i, L.cut (R5WChart.first P) x ≤ i → R.S i < lengthAt R H x →
    toLex (parent R H x (R.S i), p.height x (R.S i)) ≤ toLex (parent R H x i,p.height x i)

variable (v : Valid R L p (S.actual W))

def panel (m : Matches R names adm L k S) (a : Reads R p k) (v : Valid R L p (S.actual W)) :
    Panel R L (S.actual W) A B where
  names := names
  cell := cell R H p.height
  body := p.body
  live t x h i l := (live ..).mpr (l.trans_le (v.len t x h))
  order t x h i l hi := by
    unfold cell
    rw [if_pos (hi.trans_le (v.len t x h))]
    split
    · rename_i r; exact WithBot.coe_le_coe.mpr (v.decrease _ _ h _ l r)
    exact bot_le
  name t x h := by
    change (S.raw t).name x = _
    rw [m.table]; exact label_at R _ (v.read t x h)
  key t x y _ _ := by
    change (S.raw t).key x < (S.raw t).key y ↔ _
    rw [m.table]; exact a.compare ..

include m a in
theorem physicalRow {g : U} (v : Valid R L p (S.actual (view V g))) :
    PhysicalRow (panel (view V g) m a v) := by
  intro t x _ z f l lt
  apply (live ..).mpr
  rw [lengthAt,address_eq R l];exact lt

theorem full (R : RawModel (Tests V)) (names : BareRun.Named H) :
    ∃ (A B K : Type) (_ : LinearOrder A) (_ : LinearOrder B) (_ : LinearOrder K)
      (d : TextOrder R H A) (p : Parts H A B) (k : Keys V K),
      Complete R d p ∧ Reads R p k ∧ Safe.LocalKey H k := by
  obtain ⟨A,o,⟨d⟩⟩ := order R names
  obtain ⟨B,b,p,f⟩ := parts R names d
  obtain ⟨K,c,k,e⟩ := build R names p
  exact ⟨A,B,K,o,b,c,d,p,k,f,e,localKey names e⟩

variable {M : Thin.Model true (n+1) V} {names' : BareRun.Named M.toHeadData}
  {P' : R5WChart.Source M.toHeadData n X} {D' : Five M.toHeadData (n+2)}
  {L' : Scan P' D'} {C' : Events V (Event P')} {S' : Setup C' M.toHeadData n K (O M.toHeadData)}
  {adm' : Admissible M.toHeadData u} {p' : Parts M.toHeadData A B}

theorem squares (R : RawModel (Tests V)) (names' : BareRun.Named M.toHeadData)
    (e : Reads R p' k) : ∃ q : Ranking M.toHeadData,
    ∀ {S' : Setup C' M.toHeadData n K (O M.toHeadData)}, Matches R names' adm' L' k S' →
      S'.p = rank R names' q → (∀ t, Calc M.toHeadData {old} (L'.cut t)) → R5WLimits.Physical M S' := by
  obtain ⟨q,h⟩ := Safe.priority R M names'
  refine ⟨q,fun m c cuts => Safe.physical R m ?_ (localKey names' e) cuts⟩
  rw [c];exact h
end
end R5WKeys
