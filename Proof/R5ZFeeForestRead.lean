import R5ZFeeForestVisible
/-! 去掉副列根，顺序读取每一棵直接树。只有一棵的内头、低片及纯普通尾仍须由下层给出。 -/
set_option autoImplicit false
set_option maxHeartbeats 2100000
namespace R5Z.Fee.Pieces.Forest
open Classical OY OmegaY.Normalization.Scale Table Failure Failure.FeeStar Outer
noncomputable section
variable {A : Table} {x y i j u v m f q d r : ℕ} {g h : Addr} {s : Symbol}

structure Parts (γ β ν : Type) where
  core : ℕ → γ
  low : ℕ → β
  ordinary : ℕ → ℕ → ℕ → ν

variable {γ β ν : Type} {P : Parts γ β ν} {L : List ℕ} {tags : ℕ → Option ℕ}

def twig (P : Parts γ β ν) (i j : ℕ) : Tree γ β := toLex (toLex (j,P.core i),P.low i)

def join (P : Parts γ β ν) (u v i : ℕ) (j : Option ℕ) (b : Bundle γ β ν) : Bundle γ β ν :=
  match j with
  | none => toLex ([],P.ordinary u i v)
  | some k => toLex (twig P i k :: (ofLex b).1,(ofLex b).2)

variable [LinearOrder ν] [OrderBot ν]

def scan (P : Parts γ β ν) (tags : ℕ → Option ℕ) (u v : ℕ) (L : List ℕ) : Bundle γ β ν :=
  List.rec (motive:=fun _ => Bundle γ β ν) (blank γ β ν)
    (fun i _ b => join P u v i (tags i) b) L

theorem scan_step (P : Parts γ β ν) (tags : ℕ → Option ℕ) (u v i : ℕ) (L : List ℕ) :
    scan P tags u v (i::L) = join P u v i (tags i) (scan P tags u v L) := rfl

def rel (A : Table) (m v i : ℕ) := bodyTag A m (i-1) v

def absName (A : Table) (m v i : ℕ) := bodyNumber A m (i-1) v

def all (A : Table) (P : Parts γ β ν) (m u v : ℕ) :=
  scan P (absName A m v) u v (roots A u (u+1) v)

def fill (A : Table) (P : Parts γ β ν) : Fill γ β ν := fun m u v i =>
  let tail := scan P (rel A m v) u v (roots A u (i+1) v)
  ⟨P.core i,P.low i,(ofLex tail).1,(ofLex (join P u v i (rel A m v i) tail)).2⟩

theorem read_scan (p : Place A m u v) (P : Parts γ β ν) (stop : ℕ → ℕ) :
    readBundle A stop (fill A P) m (u,v) = scan P (rel A m v) u v (roots A u (u+1) v) := by
  rcases (show u+1 ≤ v from p.block.nonempty).eq_or_lt with rfl|l
  · rw [read_blank];simp only [roots,Nat.sub_self,List.range'_zero,List.filter_nil];rfl
  simp only [readBundle,p.start l,roots_start p.block l,scan_step]
  change hasBody _ (rel A m v (u+1)) = _
  unfold fill
  cases rel A m v (u+1) <;> rfl

theorem rank_scan (σ : ℕ → ℕ) (P : Parts γ β ν) (tags : ℕ → Option ℕ) (u v : ℕ) (L : List ℕ) :
    rankBundle σ (scan P tags u v L) = scan P (fun i => (tags i).map (rankTag σ)) u v L := by
  induction L with
  | nil => rfl
  | cons i L ih =>
    rw [scan_step,scan_step,← ih]
    cases tags i <;> rfl

theorem expand_scan (P : Parts γ β ν) (A : Table) (m u v : ℕ) (L : List ℕ) :
    rankBundle (unrank A m) (scan P (rel A m v) u v L) = scan P (absName A m v) u v L := by
  rw [rank_scan];simp only [rel,expand_body];rfl

theorem read_all (p : Place A m u v) (P : Parts γ β ν) (stop : ℕ → ℕ) :
    rankBundle (unrank A m) (readBundle A stop (fill A P) m (u,v)) = all A P m u v := by
  rw [read_scan p,expand_scan];rfl

theorem scan_inside (t : Tree γ β) (a : t ∈ (ofLex (scan P tags u v L)).1) :
    ∃ i ∈ L, ∃ j, tags i = some j ∧ t = twig P i j := by
  induction L with
  | nil => contradiction
  | cons i L ih =>
    rw [scan_step,join.eq_def] at a
    split at a
    · contradiction
    next j b =>
      rcases List.mem_cons.mp a with e|e
      · exact ⟨_,List.mem_cons_self,_,b,e⟩
      obtain ⟨k,w,h⟩ := ih e
      exact ⟨k,List.mem_cons_of_mem _ w,h⟩
end
end R5Z.Fee.Pieces.Forest
