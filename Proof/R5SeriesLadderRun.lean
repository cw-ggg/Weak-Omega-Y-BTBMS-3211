import R5SeriesSeven
import R5SeriesSixRun
import R5TranslatorMerge

/-! 末 7 至 9 的母项及同下标子项的双向程序。每一族分别给出等秩证书。 -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace R5Series.Ladder
open OmegaY.Expansion.Dynamics (GeneratedExpr next_run)
open OmegaY.PTO (rho)
open R5TriProbe (R)
open R5WReselectReview (Cut)
open R5Series.Program (header D readHeader ok_slot)
open R5Series.Ord (V)
open TBMS.Native R4Validity

def word (t K : ℕ) := R5PointWeak.X (K+4) t

def top (t K : ℕ) : BTBMS.Forest :=
  .node ((header K ++ [D]) ++ [List.replicate (t-6+1) (2,.empty)])

def weak (t K : ℕ) : Option ℕ → List ℕ
  | none => word t K
  | some n => (OmegaY.Expansion.expand (word t K) n).toOption.getD []

def ordinary (t K : ℕ) : Option ℕ → BTBMS.Forest
  | none => top t K
  | some n => (BTBMS.expand (top t K) n).getD .empty

/-- 子项 1 和母项等长，先比较整个输入。 -/
def posY (t K : ℕ) (s : List ℕ) : Option ℕ :=
  if s = word t K then none else some (s.length-5)

def posB (t K : ℕ) (x : BTBMS.Forest) : Option ℕ :=
  if x = top t K then none else some ((enc x).columns.length-3)

def toOrdinary (t : ℕ) (s : List ℕ) : Option BTBMS.Forest :=
  let K := s[1]?.getD 0 - 4
  let a := posY t K s
  if weak t K a = s then some (ordinary t K a) else none

def toWeak (t : ℕ) (x : BTBMS.Forest) : Option (List ℕ) :=
  let K := readHeader ((enc x).columns[1]?.getD .nil)
  let a := posB t K x
  if ordinary t K a = x then some (weak t K a) else none

noncomputable section
variable {t : ℕ}

def parent (bounds : 7 ≤ t ∧ t ≤ 9) (K : ℕ) := high (K+1) t (by omega)

structure Ranks (t : ℕ) : Prop where
  bounds : 7 ≤ t ∧ t ≤ 9
  mother : ∀ K, rho (parent bounds K) = R (V (K+1) (t-6))
  children : ∀ K n, rho (OmegaY.PTO.child (parent bounds K) n) =
    R (R5PointAnchor.child (V (K+1) (t-6)) n)

variable (h : Ranks t)

def y (K : ℕ) (a : Option ℕ) : GeneratedExpr :=
  a.elim (parent h.bounds K) (OmegaY.PTO.child (parent h.bounds K))

def b (t K : ℕ) (a : Option ℕ) : Cut :=
  a.elim (V (K+1) (t-6)) (R5PointAnchor.child (V (K+1) (t-6)))

theorem rank_pair (K : ℕ) (a : Option ℕ) : rho (y h K a) = R (b t K a) := by
  cases a with
  | none => exact h.mother K
  | some n => exact h.children K n

theorem value (K : ℕ) : (parent h.bounds K).val.val = word t K := high_val _

theorem y_eq (K : ℕ) (a : Option ℕ) : (y h K a).val.val = weak t K a := by
  cases a with
  | none => exact value h K
  | some n => rw [weak,← value h,next_run];rfl

theorem top_val (t K : ℕ) : (V (K+1) (t-6)).val.val = top t K := by
  apply enc_injective
  change R5PointAnchor.code (V (K+1) (t-6)) = _
  rw [Ord.codeV,Ord.codeJ,top,enc_snoc,enc_snoc,Program.encD,col,List.map_replicate,cell]
  simp only [enc_empty];rfl

theorem b_eq (t K : ℕ) (a : Option ℕ) : (b t K a).val.val = ordinary t K a := by
  cases a with
  | none => exact top_val t K
  | some n => rw [ordinary,← top_val,R5PointAnchor.expand];rfl

theorem smaller (t K n : ℕ) : R (b t K (some n)) < R (b t K none) :=
  R5PointAnchor.smaller (Ord.Vlive (K+1) (t-6)).ne n

theorem ordinary_ne (t K n : ℕ) : ordinary t K (some n) ≠ top t K := by
  change ordinary t K (some n) ≠ ordinary t K none
  rw [← b_eq,← b_eq]
  exact fun e => (smaller t K n).ne (congrArg R (Subtype.ext (Subtype.ext e)))

include h in
theorem weak_ne (K n : ℕ) : weak t K (some n) ≠ word t K := by
  change weak t K (some n) ≠ weak t K none
  rw [← y_eq h,← y_eq h]
  intro e
  apply (smaller t K n).ne
  rw [← rank_pair h,← rank_pair h]
  exact congrArg rho (Subtype.ext (Subtype.ext e))

theorem peak (K : ℕ) : ∃ g, (board (parent h.bounds K)).Peak 5 g 4 := by
  have u := h.bounds
  rcases (show t = 7 ∨ t = 8 ∨ t = 9 by omega) with rfl|rfl|rfl
  · exact ⟨_,seven_peak (K+1)⟩
  · exact ⟨_,eight_peak (K+1)⟩
  · exact ⟨_,nine_peak (K+1)⟩

include h in
theorem readY (K : ℕ) (a : Option ℕ) :
    (weak t K a)[1]?.getD 0 - 4 = K ∧ posY t K (weak t K a) = a := by
  cases a with
  | none => simp [weak,posY,word,R5PointWeak.X,R5PointWeak.A]
  | some n =>
    rw [posY,if_neg (weak_ne h K n),← y_eq h]
    let s := parent h.bounds K
    change (OmegaY.PTO.child s n).val.val[1]?.getD 0 - 4 = K ∧
      some ((OmegaY.PTO.child s n).val.val.length-5) = some n
    obtain ⟨g,p⟩ := peak h K
    have l : (OmegaY.PTO.child s n).val.val.length = 5+n := by
      have q := congrArg OmegaY.Normalization.Scale.Table.n (native s
        (show (board s).n = 6 from high_size _) p n)
      rw [board,OmegaY.Normalization.Scale.code_n,unit_width] at q
      exact q
    rw [l,Nat.add_sub_cancel_left]
    refine ⟨?_,rfl⟩
    obtain ⟨v,r⟩ := OmegaY.Expansion.Dynamics.next_prefix s.val (Nat.zero_le n)
    change (OmegaY.Expansion.Dynamics.next s.val n).val[1]?.getD 0 - 4 = K
    rw [← r,OmegaY.Expansion.Dynamics.next_zero,value h];rfl

theorem readB (t K : ℕ) (a : Option ℕ) :
    readHeader ((enc (ordinary t K a)).columns[1]?.getD .nil) = K ∧
    posB t K (ordinary t K a) = a := by
  cases a with
  | none =>
    refine ⟨?_,by simp [posB,ordinary]⟩
    rw [← b_eq]
    change readHeader ((R5PointAnchor.code (V (K+1) (t-6))).columns[1]?.getD .nil) = K
    rw [Ord.codeV,Expr.columns,Ord.Jcols];exact ok_slot K
  | some n =>
    rw [posB,if_neg (ordinary_ne t K n),← b_eq]
    let cs := (R5PointAnchor.code (R5PointAnchor.child (V (K+1) (t-6)) n)).columns
    change readHeader (cs[1]?.getD .nil) = K ∧ some (cs.length-3) = some n
    unfold cs
    rw [Ord.Vcols,Ord.Jcols]
    refine ⟨ok_slot K,?_⟩
    simp

include h

theorem pair (K : ℕ) (a : Option ℕ) :
    toOrdinary t (y h K a).val.val = some (b t K a).val.val ∧
    toWeak t (b t K a).val.val = some (y h K a).val.val ∧ rho (y h K a) = R (b t K a) := by
  rw [y_eq,b_eq]
  refine ⟨?_,?_,rank_pair h _ _⟩
  · simp [toOrdinary,(readY h K a).1,(readY h K a).2]
  · simp [toWeak,(readB t K a).1,(readB t K a).2]

theorem graph (s : List ℕ) (x : BTBMS.Forest) : toOrdinary t s = some x ↔
    ∃ K a, s = weak t K a ∧ x = ordinary t K a := by
  constructor
  · unfold toOrdinary;dsimp;split
    · next e => exact fun q => ⟨_,_,e.symm,(Option.some.inj q).symm⟩
    simp
  rintro ⟨K,a,rfl,rfl⟩
  rw [← y_eq h,← b_eq];exact (pair h _ _).1

theorem inverse (s : List ℕ) (x : BTBMS.Forest) : toOrdinary t s = some x ↔ toWeak t x = some s := by
  rw [graph h]
  constructor
  · rintro ⟨K,a,rfl,rfl⟩;rw [← y_eq h,← b_eq];exact (pair h _ _).2.1
  unfold toWeak;dsimp;split
  · next e => exact fun q => ⟨_,_,(Option.some.inj q).symm,e.symm⟩
  simp

end

def translation {t : ℕ} (h : Ranks t) : R5Translator.Translation where
  toOrdinary := toOrdinary t
  toWeak := toWeak t
  inverse := inverse h
  sound := by
    intro s x q
    obtain ⟨K,a,rfl,rfl⟩ := (graph h s x).mp q
    exact ⟨y h K a,b t K a,y_eq h K a,b_eq t K a,rank_pair h K a⟩

end R5Series.Ladder
