import R5WKeysRead
import R5WPricesScan
import R5WFreezeCuts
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
open R5WHistory (Parent)
variable {m : ℕ} {D₀ : R5WCode.Decoder m} {g : U} {z : Num V}

abbrev stored (z i : Num V) := R.left (get R (head R z) i)

structure Row (D₀ : R5WCode.Decoder m) (H : HeadData V) (x : Old V) (z : Num V) : Prop where
  logged : ∀ i, start R z ≤ i → i < len R (head R z) → ∃ u a, Parent R (head R z) i u ∧ Slot R H x u a
  weak : ∀ i, start R z ≤ i → R.S i < len R (head R z) → stored R z (R.S i) ≤ stored R z i
  equal : ∀ i, start R z ≤ i → R.S i < len R (head R z) → stored R z (R.S i) = stored R z i →
    ¬Tests V (indexOf D₀.compare.program) (R5WPrices.val R (head R z) i) (R5WPrices.val R (head R z) (R.S i))

variable {R} {f : Old V} (h : Load R H x z f) (r : Row R D₀ H x z)
include h r

theorem logged (l : start R z ≤ i) (t : i < len R (head R z)) :
    ∃ a, consult R H x i a ∧ parent R H x i = a ∧ used R H x (stored R z i) ∧
      lookup R H x (stored R z i) = ↑a := by
  obtain ⟨u,a,q,s⟩ := r.logged _ l t
  have e : consult R H x i a := ⟨_,_,h,u,q,(Load.slot R h).mp s⟩
  rw [show stored R z i = R.S u from q.2]
  exact ⟨a,e,by rw [parent,(label_iff R).mpr e];rfl,.inr ⟨a,_,rfl,s⟩,here R s⟩

theorem row_order (strict : StrictMonoOn (lookup R H x) (used R H x))
    (test : R5WPrices.Reads R D₀ (head R z) (p.height x) (len R (head R z)))
    (l : start R z ≤ i) (t : R.S i < len R (head R z)) :
    toLex (parent R H x (R.S i), p.height x (R.S i)) ≤ toLex (parent R H x i,p.height x i) := by
  have step : i < R.S i := (R5WBlocks.lt_next R).mpr le_rfl
  obtain ⟨a,_,e,xs,ax⟩ := logged h r l (step.trans t)
  obtain ⟨b,_,d,ys,by'⟩ := logged h r (l.trans step.le) t
  rw [d,e,Prod.Lex.le_iff,ofLex_toLex,ofLex_toLex]
  rcases (r.weak i l t).eq_or_lt with eq|lt
  · rw [eq,ax] at by'
    exact .inr ⟨(WithBot.coe_eq_coe.mp by').symm,le_of_not_gt (mt (test _ (step.trans t) _ t).mpr (r.equal i l t eq))⟩
  have q := strict ys xs lt
  rw [by',ax] at q
  exact .inl (WithBot.coe_lt_coe.mp q)

omit h r

theorem valid (matchF : Matches R names adm L k S) (h : R5WFreeze.Physical R L) (v : S.run g)
    (bound : ∀ x, L.len x ≤ lengthAt R H x)
    (check : ∀ x, Live S g x → ∀ z f, Load R H x z f → Row R D₀ H x z ∧
      R5WPrices.Reads R D₀ (head R z) (p.height x) (len R (head R z))) : Valid R L p (S.actual (view V g)) := by
  have getRow (x) (a : Live S g x) : ∃ z f, Load R H x z f ∧ L.cut (R5WChart.first P) x = start R z := by
    have mem := ((S.bottom_mem _ x).mp a).1
    rw [matchF.table] at mem
    obtain ⟨_,_,_,c⟩ := mem
    obtain ⟨_,_,_,st,ld,_⟩ := Child.read R c
    exact ⟨_,_,ld,h.first _ _ _ ld _ st.2.2.2.2⟩
  refine ⟨fun _ _ _ => bound _,?_,?_⟩
  · intro t x mem l
    have a := earlier S v mem
    obtain ⟨z,f,ld,eq⟩ := getRow x a
    rw [lengthAt,address_eq R ld] at l
    have e : L.cut (R5WChart.first P) x ≤ L.cut t x := le_of_not_gt fun b => by
      have w := (num_order names _ _ R.less).mpr b
      letI := numOrder H
      exact (L.mono x (R5WChart.bottom _ t)).not_gt w
    obtain ⟨c,q,_⟩ := logged ld (check _ a _ _ ld).1 (eq ▸ e) l
    exact ⟨c,q⟩
  intro t x mem i e l
  have a := earlier S v mem
  obtain ⟨z,f,ld,eq⟩ := getRow x a
  rw [lengthAt,address_eq R ld] at l
  have q := check _ a _ _ ld
  exact row_order ld q.1 (book matchF h v a ld).strict q.2 (eq ▸ e) l
end
end R5WKeys
