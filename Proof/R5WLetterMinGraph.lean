import R5WLetterMinAnchor

/-! 同一非空旧子集上所有内数长最小前缀的一张旧图。 -/
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace R5WLetterMin
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open BoundedDef (up)
open Bare.Endpoint.Local R5WInternal R5WFreeze R5WKeys Classical
open HeadClock R5WDescent R5WPrices R5WChanges R5WJoin
open R5WGoodPart (Used)
open _root_.OmegaY.PTO.Gap.Thin.Canonical
noncomputable section
variable {U : Type} {V : ℕ → U → U → Prop} [LinearOrder (Num V)] [Zero (Num V)]
  {H : HeadData V} {R : RawModel (Tests V)} {n : ℕ} {M : Thin.Model true (n+1) V} {A₀ : Raw (Tests V)}
  {D : R5WCode.Decoder n} {Q : R5WHistory.Extra n} (X : Request M R D Q A₀)
  (i : Fin (n+1)) (s : Old V)

def Candidate (k : Num V) (y : Old V) := ∃ z,
  Initial R M.toHeadData (fun t => Member X s (letter X i t)) (n-i.val) k z ∧
    X.letters.code (letter X i z) = y

theorem candidate_def {Y : Type} {Γ : Set (Y → U)} {k : Y → Num V} {y : Y → Old V}
    (a : Term M.toHeadData Γ (nat ∘ k)) (b : Term M.toHeadData Γ (old ∘ y)) :
    Def M.toHeadData Γ (fun t => Candidate X i s (k t) (y t)) := by
  refine existsPoint ?_
  intro Z Δ π m r x j h
  have q := initial_def R X.names (n-i.val) (p := fun t => Member X s (letter X i t))
    (low X i s) (Eval.number _ (a := k ∘ π) (m.term a)) x h
  exact q.and (X.letters.read _ (r := r) (y := y ∘ π) x (Eval.number _ (a := j) h) (m.term b))

variable {p : Ranking M.toHeadData}

def Pick (p : Ranking M.toHeadData) (k : Num V) (y : Old V) :=
  Candidate X i s k y ∧ ∀ w, p.code w < p.code y → ¬Candidate X i s k w

open HullTriangle (mark)
variable (read : Eval M.toHeadData {old} mark p.code)
include read in
theorem pick_def : Binary (W := part V) (fun x y => ∃ k,
    OldInduction.old M.toHeadData k = x ∧ Pick X i s p k y) := by
  let H := M.toHeadData
  refine binary (H := H) (Safe.exN H ?_)
  intro T Δ π m k a
  have t : Term H {old} (old (V := V)) := .inl rfl
  have y := m.term (Term.snd H _ _)
  refine (Safe.eq_old_def (x := OldInduction.old H ∘ k) (y := Prod.fst ∘ π) a (m.term (t.fst _))).and
    ((candidate_def X i s (k := k) (y := Prod.snd ∘ π) a y).and (Safe.allOld H ?_))
  intro Z Θ ρ b w u
  refine Def.imp ?_ (candidate_def X i s (k := k ∘ ρ) (y := w) (b.term a) u).neg
  apply (Safe.compare read).comp (fun z => (w z,(π (ρ z)).2))
  rintro _ (rfl|⟨⟨f,h⟩,rfl⟩)
  · exact b.term y
  obtain rfl : f = old := h
  exact u

variable (all : Actual X i s) (ne : ∃ z, Mem (part V) z s)
include all ne read in
theorem pick (k : Num V) : ∃! y, Pick X i s p k y := by
  let H := M.toHeadData
  obtain ⟨x,m⟩ := ne
  obtain ⟨c,h,rfl⟩ := all x m
  obtain ⟨z,j,_,_,rfl⟩ := origin X i h
  obtain ⟨v,l⟩ := initial R X.names (n-i.val) (p := fun z => Member X s (letter X i z))
    (low X i s) ⟨(z.val.1,j),m⟩ k
  let F := fun a => ∃ y, p.code y = a ∧ Candidate X i s k y
  have t : Def H {mark} F := by
    refine Safe.exOld H ?_
    intro T Δ π u y b
    refine Def.and (Def.comp read (fun x => (y x,π x)) ?_)
      (candidate_def X i s (k := fun _ => k) (y := y) (Term.const H (.old (OldInduction.old H k).property)) b)
    have a : Term H {mark} (mark (H := H)) := .inl rfl
    rintro _ (rfl|⟨⟨f,e⟩,rfl⟩)
    · exact u.term a
    obtain rfl : f = old := e
    exact b
  obtain ⟨_,⟨y,rfl,g⟩,q⟩ := HullTriangle.least_ord t.forget ⟨_,_,rfl,v,l,rfl⟩
  refine ⟨y,⟨g,fun w r f => q _ r ⟨w,rfl,f⟩⟩,fun w e => p.inj (le_antisymm ?_ ?_)⟩
  · exact le_of_not_gt fun r => e.2 _ r g
  exact le_of_not_gt fun r => q _ r ⟨w,rfl,e.1⟩

def Front (c : X.C) (k : Num V) := Member X s c ∧
  ∀ e, Member X s e → e < c → ∀ j < k, X.trim.decode e j = X.trim.decode c j

include all ne in
theorem prefixes : ∃ v : Num V → X.C, Admissible M.toHeadData (X.letters.code ∘ v) ∧
    ∀ k, Front X s (v k) k := by
  let H := M.toHeadData
  obtain ⟨p,d⟩ := Safe.catalogue M
  choose y h u using fun k => pick X i s d all ne k
  let P := fun x t => ∃ k, OldInduction.old H k = x ∧ Pick X i s p k t
  have eq (k t) : P (OldInduction.old H k) t ↔ t = y k := by
    constructor
    · rintro ⟨l,e,q⟩
      obtain rfl := OldInduction.old_inj H e
      exact u _ _ q
    rintro rfl;exact ⟨_,rfl,h k⟩
  obtain ⟨g,dom,q⟩ := graph H.model (NatPlus.wObj H) (P := P) (pick_def X i s d) (by
    intro x m
    obtain ⟨k,rfl⟩ := NatPlus.numbers H x m
    exact ⟨_,eq k⟩)
  choose z a b using fun k => (h k).1
  refine ⟨letter X i ∘ z,⟨g,dom,fun k t => ?_⟩,fun k => ?_⟩
  · exact (q _ _).trans ((and_iff_right (NatPlus.mem H k)).trans
      ((eq k t).trans (eq_comm.trans (by rw [← b];rfl))))
  refine ⟨(a k).1,fun e m l => ?_⟩
  have hit := actual_of X i s all m
  obtain ⟨w,j,_,_,rfl⟩ := origin X i hit
  have f := earlier X i hit (actual_of X i s all (a k).1) l
  simp only [comp_apply,decode] at f ⊢
  exact (a k).2 (w.val.1,j) m f

/- 若无最小项，一张旧图同时给出逐长相容、每位仍有实字形的实际逼近，
且任意给定闭母以前的所有出现最终都与这条逼近分开。 -/
include all ne in
theorem branch (fail : ¬Minimum X s) : ∃ v : Num V → X.C,
    Admissible M.toHeadData (X.letters.code ∘ v) ∧ (∀ k, Front X s (v k) k) ∧
    (∀ k l j, k ≤ l → j < k → X.trim.decode (v k) j = X.trim.decode (v l) j) ∧
    (∀ k j, j < k → X.trim.decode (v k) j ≠ ⊥) ∧
    (∀ c, Member X s c → ∃ a, ∀ k, a < k → v k < c) ∧
    ∀ b, ∃ a, ∀ k, a < k → ∀ l, Supports X i (v k) l →
      b < l ∧ X.key (X.u l) < X.key (X.u b) ∧ X.r.rank (X.u b) < X.r.rank (X.u l) := by
  obtain ⟨v,d,h⟩ := prefixes X i s all ne
  have agree (x y : X.C) (k l j) (u : Front X s x k) (w : Front X s y l) (a : j < k) (b : j < l) :
      X.trim.decode x j = X.trim.decode y j := by
    rcases lt_trichotomy x y with t|rfl|t
    · exact w.2 _ u.1 t _ b
    · rfl
    exact (u.2 _ w.1 t _ a).symm
  have live (k j) (a : j < k) : X.trim.decode (v k) j ≠ ⊥ := by
    obtain ⟨c,m,q⟩ := long_tail X i s all ne fail j
    have hc : Front X s c (R.S j) := ⟨m,fun t u w p l =>
      (q t u w.le).1 p ((R5WBlocks.lt_next R).mp l)⟩
    rw [agree _ _ _ _ j (h k) hc a ((R5WBlocks.lt_next R).mpr le_rfl)]
    exact (q c m le_rfl).2
  have lower (c) (m : Member X s c) : ∃ a, ∀ k, a < k → v k < c := by
    obtain ⟨l,r⟩ := supported X i (actual_of X i s all m)
    obtain ⟨a,f⟩ := support_bound X i l
    have bot := f c l r le_rfl a le_rfl
    refine ⟨a,fun k t => lt_of_not_ge fun q => live k a t ?_⟩
    rcases q.eq_or_lt with rfl|w
    · exact bot
    exact ((h k).2 c m w a t).symm.trans bot
  refine ⟨v,d,h,fun k l j t r => agree _ _ _ _ j (h k) (h l) r (r.trans_le t),live,lower,fun b => ?_⟩
  obtain ⟨a,f⟩ := support_bound X i b
  refine ⟨a,fun k t l w => ?_⟩
  have e : b < l := lt_of_not_ge fun r => live k a t (f _ l w r a le_rfl)
  exact ⟨e,mother_strict X e⟩
end
end R5WLetterMin
