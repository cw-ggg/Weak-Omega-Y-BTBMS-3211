import R5SeriesEightRun

/-! 末 9 与带附高的普通母项。用 J 和全部 V 统一编号两侧首代。 -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace R5Series.Nine
open OmegaY.Expansion.Dynamics (GeneratedExpr next_run)
open OmegaY.PTO (rho child)
open R5TriProbe (R)
open R5WReselectReview (Cut)
open R5Series.Program (header D readHeader ok_slot)
open R5Series.Ord (V Jk)
open TBMS.Native R4Validity

inductive Key where
  | mother
  | base
  | row (n : ℕ)
  deriving Repr

def fromY : ℕ → Key
  | 0 => .base
  | n+1 => .row (n+2)

def weak (K : ℕ) : Key → List ℕ
  | .mother => Ladder.word 9 K
  | .base => R5PointWeak.A (K+4)
  | .row 0 => Ladder.word 5 K
  | .row 1 => Ladder.word 7 K
  | .row (n+2) => Ladder.weak 9 K (some (n+1))

def ordinary (K : ℕ) : Key → BTBMS.Forest
  | .mother => .node ((header K ++ [D]) ++ [[(2,.node [[(3,.empty)]])]])
  | .base => .node (header K ++ [D])
  | .row n => .node ((header K ++ [D]) ++ [List.replicate (n+1) (2,.empty)])

/-- 母项、末 5、末 7 与弱子项 1 同长。先辨认三个完整词。 -/
def posY (K : ℕ) (s : List ℕ) : Key :=
  if s = weak K .mother then .mother else
  if s = weak K (.row 0) then .row 0 else
  if s = weak K (.row 1) then .row 1 else fromY (s.length-5)

/-- 第四外列不在时取 J，有附高时取母项，其余按裸头数减一读出 V 的下标。 -/
def posB (cs : List TBMS.Native.Column) : Key :=
  match cs[3]? with
  | none => .base
  | some c => match c.entries with
    | (_, .snoc ..) :: _ => .mother
    | es => .row (es.length-1)

def toOrdinary (s : List ℕ) : Option BTBMS.Forest :=
  let K := s[1]?.getD 0 - 4
  let a := posY K s
  if weak K a = s then some (ordinary K a) else none

def toWeak (x : BTBMS.Forest) : Option (List ℕ) :=
  let cs := (enc x).columns
  let K := readHeader (cs[1]?.getD .nil)
  let a := posB cs
  if ordinary K a = x then some (weak K a) else none

noncomputable section

structure Ranks : Prop where
  mother : ∀ K, rho (nine (K+1)) = R (Ord.peak (K+1))
  children : ∀ K n, rho (child (nine (K+1)) (n+1)) = R (V (K+1) (n+2))

def y (K : ℕ) : Key → GeneratedExpr
  | .mother => nine (K+1)
  | .base => child (nine (K+1)) 0
  | .row 0 => five (K+1)
  | .row 1 => seven (K+1)
  | .row (n+2) => child (nine (K+1)) (n+1)

def b (K : ℕ) : Key → Cut
  | .mother => Ord.peak (K+1)
  | .base => Jk (K+1)
  | .row n => V (K+1) n

theorem zero (K : ℕ) : child (nine (K+1)) 0 = wrow (K+1) 0 := by
  rw [wrow_zero]
  exact R5PointWeak.Seam.ext_zero (by omega) (by omega)

theorem rank_pair (h : Ranks) (K : ℕ) (a : Key) : rho (y K a) = R (b K a) := by
  match a with
  | .mother => exact h.mother K
  | .base => rw [y,b,zero,m_row,orow,Ord.M_zero]
  | .row 0 => rw [y,b,Ord.Vzero,m_value]
  | .row 1 => exact seven_eq K
  | .row (n+2) => exact h.children K n

theorem value (K : ℕ) : (nine (K+1)).val.val = Ladder.word 9 K := high_val _

theorem y_eq (K : ℕ) (a : Key) : (y K a).val.val = weak K a := by
  match a with
  | .mother => exact value K
  | .base => rw [y,zero,wrow_val];rfl
  | .row 0 => exact five_val _
  | .row 1 => exact high_val (by omega)
  | .row (n+2) => rw [weak,Ladder.weak,← value,next_run];rfl

theorem b_eq (K : ℕ) (a : Key) : (b K a).val.val = ordinary K a := by
  apply enc_injective
  change R5PointAnchor.code (b K a) = _
  cases a with
  | mother =>
    rw [b,Ord.code_peak,Ord.codeJ,ordinary,enc_snoc,enc_snoc,Program.encD]
    have e : enc (.node [[(3,.empty)]]) = .snoc .nil (R5PointAnchor.bare 4) := by
      rw [enc_node]
      simp only [col,List.map_cons,List.map_nil,cell,enc_empty]
      rfl
    simp only [col,List.map_cons,List.map_nil,cell,e]
    rfl
  | base => rw [b,Ord.codeJ,ordinary,enc_snoc,Program.encD];rfl
  | row n =>
    rw [b,Ord.codeV,Ord.codeJ,ordinary,enc_snoc,enc_snoc,Program.encD,col,List.map_replicate,cell]
    simp only [enc_empty];rfl

theorem readB (K : ℕ) (a : Key) :
    readHeader ((enc (ordinary K a)).columns[1]?.getD .nil) = K ∧
    posB (enc (ordinary K a)).columns = a := by
  rw [← b_eq]
  change readHeader ((R5PointAnchor.code (b K a)).columns[1]?.getD .nil) = K ∧
    posB (R5PointAnchor.code (b K a)).columns = a
  cases a with
  | mother => rw [b,Ord.code_peak,Expr.columns,Ord.Jcols];exact ⟨ok_slot K,rfl⟩
  | base => rw [b,Ord.Jcols];exact ⟨ok_slot K,rfl⟩
  | row n =>
    rw [b,Ord.codeV,Expr.columns,Ord.Jcols]
    refine ⟨ok_slot K,?_⟩
    change (match (R5PointAnchor.band 3 (n+1)).entries with
      | (_, .snoc ..) :: _ => Key.mother
      | es => .row (es.length-1)) = .row n
    rw [R5PointAnchor.band_entries,List.replicate_succ]
    simp

theorem equalRank (h : Ranks) (K : ℕ) (a : Key) :
    R5Translator.EqualRank (weak K a) (ordinary K a) :=
  ⟨y K a,b K a,y_eq K a,b_eq K a,rank_pair h K a⟩

theorem weak_inj (h : Ranks) (K : ℕ) : Function.Injective (weak K) := by
  intro a b e
  have q := ((equalRank h K a).identify (equalRank h K b)).mp e
  rw [← (readB K a).2,q,(readB K b).2]

theorem readY (h : Ranks) (K : ℕ) (a : Key) :
    (weak K a)[1]?.getD 0 - 4 = K ∧ posY K (weak K a) = a := by
  unfold posY
  match a with
  | .mother | .base | .row 0 | .row 1 =>
    simp [weak,Ladder.word,R5PointWeak.X,R5PointWeak.A,fromY]
  | .row (n+2) =>
    rw [if_neg (fun e => by cases weak_inj h K e),
      if_neg (fun e => by cases weak_inj h K e),if_neg (fun e => by cases weak_inj h K e)]
    rw [← y_eq,y]
    let s := nine (K+1)
    have l : (child s (n+1)).val.val.length = 5+(n+1) := by
      have q := congrArg OmegaY.Normalization.Scale.Table.n (native s
        (show (board s).n = 6 from high_size _) (nine_peak _) (n+1))
      rw [board,OmegaY.Normalization.Scale.code_n,unit_width] at q
      exact q
    refine ⟨?_,by rw [l,Nat.add_sub_cancel_left];rfl⟩
    obtain ⟨v,r⟩ := OmegaY.Expansion.Dynamics.next_prefix s.val (Nat.zero_le (n+1))
    change (OmegaY.Expansion.Dynamics.next s.val (n+1)).val[1]?.getD 0 - 4 = K
    rw [← r,OmegaY.Expansion.Dynamics.next_zero,value];rfl

theorem pair (h : Ranks) (K : ℕ) (a : Key) :
    toOrdinary (y K a).val.val = some (b K a).val.val ∧
    toWeak (b K a).val.val = some (y K a).val.val ∧ rho (y K a) = R (b K a) := by
  rw [y_eq,b_eq]
  refine ⟨?_,?_,rank_pair h K a⟩
  · simp [toOrdinary,(readY h K a).1,(readY h K a).2]
  · simp [toWeak,(readB K a).1,(readB K a).2]

theorem graph (h : Ranks) (s : List ℕ) (x : BTBMS.Forest) : toOrdinary s = some x ↔
    ∃ K a, s = weak K a ∧ x = ordinary K a := by
  constructor
  · unfold toOrdinary;dsimp;split
    · next e => exact fun q => ⟨_,_,e.symm,(Option.some.inj q).symm⟩
    simp
  rintro ⟨K,a,rfl,rfl⟩
  rw [← y_eq,← b_eq];exact (pair h _ _).1

theorem inverse (h : Ranks) (s : List ℕ) (x : BTBMS.Forest) :
    toOrdinary s = some x ↔ toWeak x = some s := by
  rw [graph h]
  constructor
  · rintro ⟨K,a,rfl,rfl⟩;rw [← y_eq,← b_eq];exact (pair h _ _).2.1
  unfold toWeak;dsimp;split
  · next e => exact fun q => ⟨_,_,(Option.some.inj q).symm,e.symm⟩
  simp

end

def translation (h : Ranks) : R5Translator.Translation where
  toOrdinary := toOrdinary
  toWeak := toWeak
  inverse := inverse h
  sound := by
    intro s x q
    obtain ⟨K,a,rfl,rfl⟩ := (graph h s x).mp q
    exact equalRank h K a

def Match (s : GeneratedExpr) (x : Cut) : Prop :=
  toOrdinary s.val.val = some x.val.val ∧ toWeak x.val.val = some s.val.val ∧ rho s = R x

theorem top (h : Ranks) (K : ℕ) : Match (nine (K+1)) (Ord.peak (K+1)) :=
  pair h K .mother

/-- 弱子项 0 对应 J，弱子项 n+1 对应 V (n+2)。 -/
theorem first_Y (h : Ranks) (K n : ℕ) :
    Match (child (nine (K+1)) n) (b K (fromY n)) := by
  cases n with
  | zero => exact pair h K .base
  | succ n => exact pair h K (.row (n+2))

/-- 普通子项 0、1 对应末 5、末 7，普通子项 n+2 对应弱子项 n+1。 -/
theorem first_B (h : Ranks) (K n : ℕ) :
    Match (y K (.row n)) (R5PointAnchor.child (Ord.peak (K+1)) n) :=
  pair h K (.row n)

end R5Series.Nine
