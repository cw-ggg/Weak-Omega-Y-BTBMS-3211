import R5WKeysPanel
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
variable {x y : Old V} {i j : Num V} {a b : O H} {K : Type} [LinearOrder K]
  {k : Keys V K} {p : Parts H A B}

section
variable {I : Type} [LinearOrder I] [Zero I] {W : ℕ → I → I → Prop} (M : RawModel W)
  {f g : I → A} {c d : B}

theorem cons (same : f M.zero = g M.zero) (h : Before (f ∘ M.S) (g ∘ M.S) c d) :
    Before f g c d := by
  rcases h with ⟨i,q,l⟩|⟨e,l⟩
  · refine .inl ⟨M.S i,fun j b => ?_,l⟩
    rcases M.cases_num j with rfl|⟨t,rfl⟩
    · exact same
    exact q _ ((R5WBlocks.next M).mp ((R5WBlocks.lt_next M).mp b))
  refine .inr ⟨funext fun j => ?_,l⟩
  rcases M.cases_num j with rfl|⟨t,rfl⟩
  · exact same
  exact congrFun e t
end

omit [LinearOrder A] in
theorem now (f : Old V → Num V → A) (x : Old V) (i : Num V) :
    suffix R H f x i R.zero = cell R H f x i := by
  rw [suffix,R5WInternal.add,PA.Arithmetic.add_zero]

omit [LinearOrder A] in
theorem next (f : Old V → Num V → A) (x : Old V) (i : Num V) :
    suffix R H f x (R.S i) = suffix R H f x i ∘ R.S := by
  funext t; rw [comp_apply,suffix,suffix,add_left]

omit [LinearOrder A] in
theorem active (f : Old V → Num V → A) (h : consult R H x i a) :
    suffix R H f x i R.zero = ↑(toLex (a,f x i)) := by
  rw [now,cell,parent,(label_iff R).mpr h]
  obtain ⟨z,g,l,_,u,_⟩ := h
  rw [lengthAt,address_eq R l,if_pos u.1];rfl

variable {R} (r : Reads R p k)
include r

theorem drop (h : cell R H p.height x i = cell R H p.height y j) :
    k.value x i < k.value y j ↔ k.value x (R.S i) < k.value y (R.S j) := by
  rw [r.compare,r.compare,next,next]
  have e := (now R (H := H) p.height x i).trans (h.trans (now R p.height y j).symm)
  exact ⟨fun v => strip R v e,cons R e⟩

theorem renamed (u : consult R H x i a) (v : consult R H y j b) (l : a < b) :
    k.value x i < k.value y j := by
  apply (r.compare ..).mpr
  apply head_lt R
  rw [active R _ u,active R _ v]
  exact WithBot.coe_lt_coe.mpr (Prod.Lex.lt_iff.mpr (.inl l))

theorem same (u : consult R H x i a) (v : consult R H y j a) :
    k.value x i < k.value y j ↔ p.height x i < p.height y j ∨
    p.height x i = p.height y j ∧ k.value x (R.S i) < k.value y (R.S j) := by
  have e (h : p.height x i = p.height y j) : cell R H p.height x i = cell R H p.height y j := by
    rw [← now R,← now R,active R _ u,active R _ v,h]
  constructor
  · intro l
    have q := head_le R ((r.compare ..).mp l)
    rw [active R _ u,active R _ v,WithBot.coe_le_coe,Prod.Lex.le_iff,ofLex_toLex,ofLex_toLex] at q
    rcases (q.resolve_left (lt_irrefl _)).2.eq_or_lt with h|h
    · exact .inr ⟨h,(drop r (e h)).mp l⟩
    exact .inl h
  rintro (h|⟨h,l⟩)
  · apply (r.compare ..).mpr
    apply head_lt R
    rw [active R _ u,active R _ v]
    exact WithBot.coe_lt_coe.mpr (Prod.Lex.lt_iff.mpr (.inr ⟨rfl,h⟩))
  exact (drop r (e h)).mpr l

theorem finished (h : lengthAt R H x ≤ i) (q : lengthAt R H y ≤ j) :
    k.value x i < k.value y j ↔ p.body x < p.body y := by
  have t (z l) (c : lengthAt R H z ≤ l) : suffix R H p.height z l = fun _ => ⊥ := by
    funext u
    have e : l ≤ R5WInternal.add R l u := by
      simpa only [R5WInternal.add,PA.Arithmetic.add_zero] using
        (R5WBlocks.shift_strict R l).monotone (R5WBlocks.zero_le R u)
    rw [suffix,cell,if_neg (c.trans e).not_gt]
  rw [r.compare,t x i h,t y j q,Before,or_iff_right (diff_irrefl _),and_iff_right rfl]
end
end R5WKeys
