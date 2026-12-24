import R5WCrossJoinCell
set_option autoImplicit false
set_option maxHeartbeats 4500000
namespace R5WCrossJoin
open OmegaY.PTO.Gap Thin Reduct OneY.PairPTO.ACA Second Function
open HeadClock R5WRegister R5WDescent R5WLogic R4Forest R5WChoose
open R5WInternal R5WCode R5WPool R5WBranches R5WFreeze R5WJoin R5WTerminal
open R5WHistory (Extra)
open R5WCrossStep (Below Valid)
open _root_.OmegaY.PTO.Gap.Thin.Canonical
noncomputable section
variable {n : ℕ} {D : Decoder n} {Q : Extra n}
  {U : Type} {V : ℕ → U → U → Prop} [LinearOrder (Num V)] [Zero (Num V)]
  {R : RawModel (Tests V)} {M : Thin.Model true (n+1) V} {A₀ : Raw (Tests V)}
  (X : Request M R D Q A₀) {x y t f h : Old V} {z w i j p q : Num V}
local notation "H₀" => M.toHeadData
open R5WGoodPart (Used Blocks)
open R5WLetterRows (Data Located)

section
variable {K L C : Type} [LinearOrder K] [LinearOrder L] [LinearOrder C]
  {Z : Fibre M.toHeadData K (O M.toHeadData)} {T : Table (Old V) Unit L (O M.toHeadData)} {use : C → Prop} {enc : C → Old V}
  (B' : Blocks M.toHeadData Z T use enc)

omit [LinearOrder (Num V)] [Zero (Num V)] in
/-- `Blocks.stop` 的取列部分。仅需在这一个常名下降列上找到一次可替换的格。 -/
theorem extract (names : BareRun.Named H₀) (h : letI := numOrder H₀; KeyDecode.Numbers A₀)
    (inj : Injective enc) {v : Num V → C} (ad : Admissible H₀ (enc ∘ v))
    (valid : ∀ i, use (v i)) :
    letI := numOrder H₀
    letI := numBot (H := H₀) h
    ∀ D : Tails (Num V) (Old V), D.admissible = Admissible H₀ → StrictAnti v →
    ∃ d, Admissible H₀ d ∧ (∀ i, ∃ j k, k < B'.len (v j) ∧ B'.kid (v j) k = d i) ∧
      (∀ i, B'.tag (d i) = B'.tag (d ⊥)) ∧
      ((B'.tag (d ⊥) = ⊥ ∧ StrictAnti (T.key ∘ d)) ∨
       (B'.tag (d ⊥) ≠ ⊥ ∧ StrictAnti (Z.key ∘ d))) := by
  let H := H₀
  letI := numOrder H
  letI := numBot (H := H) h
  intro D adm lt
  have ar := B'.readRows names inj ad valid
  obtain ⟨u,m⟩ := R5WLimits.value_set ar
  obtain ⟨s,r⟩ := R5WRead.values H u
  obtain ⟨g,q⟩ := B'.test s
  have mem (i j) (l : j < B'.len (v i)) : Mem (part V) (B'.kid (v i) j) s :=
    r _ _ _ ((m _).mpr ⟨i,rfl⟩) (B'.atKid _ (valid i) _ l)
  let Y : R5WRead.Rows H (R5WRead.Letter H K L) :=
    ⟨_,ar,B'.len ∘ v,B'.kid ∘ v,fun i => B'.dom _ (valid i),fun i => B'.atKid _ (valid i),
      B'.key,g,fun i j k l t => (q _ _ (mem i k l) (mem j k t)).trans (B'.eq _ _ (valid i) (valid j) k l t)⟩
  let W : R5WRead.Split Y := ⟨B'.tag,fun _ => false,B'.low,fun _ _ _ _ l =>
    (B'.smaller l).lt_or_eq.imp_right fun e => ⟨e,le_rfl⟩⟩
  obtain ⟨d,old,dec,used,tag,_⟩ := W.constant names h (fun i => B'.weak _ (valid i)) D adm
    (fun i j l => B'.split _ _ (valid i) (valid j) (lt l))
  have cmp {i j : Num V} (l : i < j) := ((R5WRead.letter_lt
    (show B'.key (d j) < B'.key (d i) from dec l)).resolve_left
      ((tag j).trans (tag i).symm).not_lt).2.resolve_left (lt_irrefl false)
  refine ⟨d,by rwa [← adm],used,tag,?_⟩
  by_cases b : B'.tag (d ⊥) = ⊥
  · exact .inl ⟨b,fun {_ j} l => (cmp l).2.1 ((tag j).trans b)⟩
  exact .inr ⟨b,fun {_ j} l => (cmp l).2.2 (fun e => b ((tag j).symm.trans e))⟩
end

variable (u : Fin (n+1)) (B : Data X u)

def ChainOf (d : Num V → Old V) := Admissible H₀ d ∧ (∀ j, Cell X u B (d j)) ∧
  (∀ j k, (X.pre.raw X.pre.first).name (d j) = (X.pre.raw X.pre.first).name (d k))

def Shut (d : Num V → Old V) := (∀ j, ∃ i p w, Root X (d j) i p w) ∧
  ∀ j k, smallLt H₀ j k → X.key (d k) < X.key (d j)

def Sent (d : Num V → Old V) := (∀ j, ∃ t w, Payer X (d j) t w) ∧
  ∀ j k, smallLt H₀ j k → (X.pre.raw X.pre.first).key (d k) < (X.pre.raw X.pre.first).key (d j)

variable (Y : Request M R D (R5WLetterOrder.query D Q) A₀)
  (fall : R5WSlotsReview.Fall Y) (L : Data Y u) (l : Located Y u L)
include fall l in
theorem column (fail : ¬ Y.Least u) :
    ∃ d, ChainOf Y u L d ∧ (Shut Y d ∨ Sent Y d) := by
  have no := mt (R5WSlotsReview.least_iff Y u).mpr fail
  unfold R5WGoodPart.NoLetters at no
  push Not at no
  obtain ⟨v,ad,lt,valid,_⟩ := no
  obtain ⟨a,cost,_,_⟩ := reclose Y
  let G := retable Y u a Y.p (R5WLetterOrder.blocks Y fall u L l)
  have col := extract G Y.names Y.h Y.letters.inj ad valid Y.F Y.adm (fun {_ _} e => lt _ _ e)
  obtain ⟨d,old,used,tag,cases⟩ := col
  have atD (i) : Cell Y u L (d i) := by
    obtain ⟨j,k,e,r⟩ := used i
    exact ⟨v j,valid j,k,e,r⟩
  have tags : G.tag = (Y.pre.raw Y.pre.first).name := L.tag_eq
  rw [tags] at tag cases
  have tr := fun j => trace Y u L (R5WLetterOrder.tested Y fall) l (atD j)
  refine ⟨d,⟨old,atD,fun j k => (tag j).trans (tag k).symm⟩,?_⟩
  rcases cases with ⟨b,desc⟩|⟨b,desc⟩
  · refine .inl ⟨fun j => (tr j).resolve_right ?_,fun _ _ e => desc e⟩
    rintro ⟨t,w,s⟩
    exact (s.1.stored Y.p).2.1 ((tag j).trans b)
  refine .inr ⟨fun j => (tr j).resolve_left ?_,fun _ _ e => desc e⟩
  rintro ⟨i,p,w,s⟩
  exact b ((tag j).symm.trans (s.stored a cost).1)
end
end R5WCrossJoin
