import R5WKeysSeed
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
variable {K : Type} [LinearOrder K] {n m : ℕ} {P : R5WChart.Source H n X}
  {G : Five H (n+2)} {L : Scan P G} {C : Events V (Event P)} {S : Setup C H n K (O H)}
  {names : BareRun.Named H} {u : Num V → Old V} {adm : Admissible H u}
  {k : Keys V K} {p : Parts H A B} {d : TextOrder R H A} {D : R5WCode.Decoder m}
  {f : Num V → Num V}

variable {R} (s : Checked R D) (c : Complete R d p) (r : Reads R p k)
  (matchF : Matches R names adm L k S) (ph : R5WFreeze.Physical R L)
  (src : Source R D f) (w : ∀ i, R5WBlocks.member H R f (u i))

include s c r matchF ph src w

theorem agrees (x y : Num V) (tx : R5WBranches.Ticket R H u (numeral H x))
    (ty : R5WBranches.Ticket R H u (numeral H y)) :
    (S.raw S.first).key (numeral H x) < (S.raw S.first).key (numeral H y) ↔
      R5WMixed.Before R D (loc R x) (loc R y) := by
  obtain ⟨a,g,i,l,q⟩ := ticket_origin src w tx
  obtain ⟨b,h,j,m,v⟩ := ticket_origin src w ty
  rw [matchF.table,matchF.first]
  change k.value _ (L.cut _ _) < k.value _ (L.cut _ _) ↔ _
  rw [ph.first _ _ _ l _ q,ph.first _ _ _ m _ v]
  exact mixed_iff s a b c r

theorem candidate (seed : Seed R H D u) :
    letI := numOrder H
    letI := numBot (H := H) S.h
    ∃ y, (S.raw S.first).candidate S.D ↑(zero H) y := by
  obtain ⟨y,ok,t,lt⟩ := seed
  have q := zero_iff matchF ph src w
  have step (i j) (l : smallLt H i j) : (S.raw S.first).key (y j) < (S.raw S.first).key (y i) := by
    obtain ⟨a,b,ea,eb,h⟩ := lt i j l
    rw [ea,eb]
    exact (agrees s c r matchF ph src w a b (ea ▸ t j) (eb ▸ t i)).mpr h
  letI := numOrder H
  letI := numBot (H := H) S.h
  exact ⟨y,by rw [S.adm];exact ok,fun i => (q _).mpr (t i),fun {i j} l => step i j l⟩

omit s c r matchF ph src w

def bare (R : RawModel (Tests V)) (d : TextOrder R H A) :=
  d.weight (numeral H R.zero) (expr R R.zero)

include s c in
theorem zero_height (x : Old V) (i : Num V) :
    let v := R5WPrices.val R (head R (address R H x)) i
    (v = R.zero → p.height x i = bare R d) ∧ (v ≠ R.zero → bare R d < p.height x i) := by
  intro v
  have e (j) := (s.sound j R.zero).2.2.2.1
  have z := (e R.zero).mp rfl
  rw [c.top]
  change (v = R.zero → d.weight x (expr R v) = _) ∧ (v ≠ R.zero → _ < d.weight x (expr R v))
  constructor
  · intro l
    rw [l,bare,d.same]
    funext k
    rw [text,text,z,if_neg (R5WBlocks.zero_le R _).not_gt,if_neg (R5WBlocks.zero_le R _).not_gt]
  intro l
  have q := (R5WBlocks.zero_le R (len R (expr R v))).lt_of_ne (Ne.symm (mt (e v).mpr l))
  rw [bare,d.cmp]
  refine ⟨R.zero,fun _ h => ((R5WBlocks.zero_le R _).not_gt h).elim,?_⟩
  rw [text,text,z,if_neg (lt_irrefl _),if_pos q];exact WithBot.bot_lt_coe _

open R5WInternal R5WHistory R5KProgram
variable {T : BitTest (good m)} {Q : Extra m} {ex : Bool} {M : Thin.Model ex n V}
  {F : Raw (Tests V)}

theorem first (R : RawModel (Tests V)) (names : BareRun.Named M.toHeadData) (cert : Certified D T)
    (ok : Verified D (checks D Q)) (ad : Admissible M.toHeadData (OldInduction.old M.toHeadData ∘ f))
    (mark : ∀ i, Marked R D (f i)) (fall : ∀ i j, i < j → Earlier R (f j) (f i))
    (h : letI := numOrder M.toHeadData; KeyDecode.Numbers F) (mix : NatPlus.Mixed M.toHeadData F) :
    let H := M.toHeadData
    Checked R D ∧ (∃ t, Book R H D (checks D Q) f t) ∧ Source R D f ∧ R5WMixed.RowLaws R D f ∧
      (∀ i, Q.check R (f i)) ∧ ∃ u, Seed R H D u ∧ Admissible H u ∧ (∀ i, R5WBlocks.member H R f (u i)) := by
  obtain ⟨t,b,src,law,more,_,_,_,_,_,_,_,_,_,_,_,u,seed,adm,mem,_⟩ := R5WFreeze.input R names cert ok ad mark fall h mix
  have a (i) : (extra D).check R (f i) ∧ Q.check R (f i) := (more i).2.2.2.2
  exact ⟨checked R names ad fall (fun i => (a i).1),⟨_,b⟩,src,law,fun i => (a i).2,u,seed,adm,mem⟩
end
end R5WKeys
