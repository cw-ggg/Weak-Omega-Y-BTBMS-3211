import R5SeriesFigureInit

/-! 两个原始程序共同使用的截取、读根与展开。 -/
set_option autoImplicit false
set_option maxHeartbeats 300000
namespace R5Series.Figure
open OmegaY.Expansion.Dynamics (GeneratedExpr next_run)
open R5WReselectReview (Cut)
open R5PointAnchor (code child)
open R4Validity (enc columns)
open Grid (Stamp dbl)

abbrev Data := List ℕ × BTBMS.Forest

def seed (K n : ℕ) : Data := (Ladder.weak 8 K (some n),Ladder.ordinary 8 K (some n))

def cut (p : Data) (n : ℕ) : Data := (p.1.take (n+2),.node (p.2.cols.take n))

def cols (p : Data) := (enc p.2).columns

def width (p : Data) := (cols p).length

def top (p : Data) (i : ℕ) := match (cols p)[i]? with
  | some (.snoc _ (m+1) _) => m
  | _ => 0

def next (p : Data) (n : ℕ) : Data :=
  ((OmegaY.Expansion.expand p.1 n).toOption.getD [], (BTBMS.expand p.2 n).getD .empty)

def tierY (s : List ℕ) := s[1]?.getD 0 - 4

def tierB (x : BTBMS.Forest) := Program.readHeader ((enc x).columns[1]?.getD .nil)

noncomputable section
variable {K n i j r m l : ℕ} {p q : Data}

def raw (y : GeneratedExpr) (x : Cut) : Data := (y.val.val,x.val.val)

def Good (K : ℕ) (p : Data) : Prop := ∃ y x, p = raw y x ∧ Shape K (board y) (code x).columns

theorem cols_cut (p : Data) (n : ℕ) : cols (cut p n) = (cols p).take n := by
  change (enc (.node (p.2.cols.take n))).columns = ((enc p.2).columns).take n
  rw [columns,columns,BTBMS.Tree.cols,List.map_take]

theorem width_cut (p : Data) (n : ℕ) : width (cut p n) = min n (width p) := by
  unfold width;rw [cols_cut,List.length_take]

theorem cut_cut (p : Data) (h : i ≤ j) : cut (cut p j) i = cut p i := by
  simp [cut,BTBMS.Tree.cols,List.take_take,min_eq_left h,min_eq_left (Nat.add_le_add_right h 2)]

theorem top_cut (p : Data) (h : i < j) : top (cut p j) i = top p i := by
  rw [top,top,cols_cut,List.getElem?_take_of_lt h]

theorem top_dbl (h : (cols p)[i]? = some (dbl r m)) : top p i = m := by rw [top,h];rfl

theorem raw_next (y : GeneratedExpr) (x : Cut) (n : ℕ) : next (raw y x) n =
    raw (OmegaY.PTO.child y n) (child x n) := by
  rw [next,raw,next_run,R5PointAnchor.expand];rfl

theorem raw_seed (K n : ℕ) : seed K n = raw (OmegaY.PTO.child (eight (K+1)) n)
    (child (Ord.V (K+1) 2) n) := by
  rw [seed,← Ladder.y_eq Eight.ranks,← Ladder.b_eq];rfl

theorem good_seed (K n : ℕ) : Good K (seed K n) := by
  rw [raw_seed]
  refine ⟨_,_,rfl,?_⟩
  rw [native _ (show (board (eight (K+1))).n = 6 from high_size _) (eight_peak _)]
  exact start K n

theorem width_seed (K n : ℕ) : width (seed K n) = 3+n := by
  rw [raw_seed]
  change (code (child (Ord.V (K+1) 2) n)).columns.length = _
  rw [Ord.Vcols,Ord.Jcols,List.length_append,List.length_map,List.length_range];rfl

namespace Good

theorem rank (g : Good K p) : R5Translator.EqualRank p.1 p.2 := by
  obtain ⟨y,x,rfl,t⟩ := g
  exact ⟨y,x,rfl,rfl,t.eq rfl⟩

theorem wide (g : Good K p) : 3 ≤ width p := by obtain ⟨y,x,rfl,t⟩ := g;exact t.wide

theorem len (g : Good K p) : p.1.length = width p + 2 := by
  obtain ⟨y,x,rfl,t⟩ := g
  have s := t.len
  rw [board,OmegaY.Normalization.Scale.code_n] at s;exact s

theorem full (g : Good K p) (h : width p ≤ n) : cut p n = p := by
  have e : p.2.cols.length = width p := by rw [width,cols,columns,List.length_map]
  have r : p.1.length ≤ n+2 := by rw [g.len];omega
  rw [cut,List.take_of_length_le r,List.take_of_length_le (e.le.trans h)]
  rcases p with ⟨s,⟨t⟩⟩;rfl

theorem pre (g : Good K p) (h : 3 ≤ n) : Good K (cut p n) := by
  obtain ⟨y,x,rfl,t⟩ := g
  let v : GeneratedExpr := ⟨OmegaY.Expansion.Dynamics.take y.val (n+2),by
    obtain ⟨m,a⟩ := y.property
    exact ⟨m,a.trans (OmegaY.Expansion.Dynamics.path_take _ _)⟩⟩
  let b := cut (raw y x) n
  have e : (enc b.2).columns = (code x).columns.take n := cols_cut _ _
  obtain ⟨z,u,_⟩ := R5PointAnchor.of_path (R4Prefix.columns (R5PointAnchor.gen x) (y:=enc b.2)
    (by rw [e];exact List.take_prefix _ _))
  refine ⟨v,z,Prod.ext rfl (R4Validity.enc_injective u.symm),?_⟩
  have q : board v = (board y).take (n+2) := OmegaY.Normalization.Scale.code_take _ _
  rw [q,u,e];exact t.take h

theorem compare (g : Good K p) (b : Good K q) (h : 3 ≤ n) :
    (cut p n).1 = (cut q n).1 ↔ (cut p n).2 = (cut q n).2 :=
  (g.pre h).rank.identify (b.pre h).rank

theorem of_cols (g : Good K p) (b : Good K q) (h : cols p = cols q) : p = q := by
  have e := R4Validity.enc_injective (TBMSY.BTBMS.NER.Raw.Scope.cols_inj
    (show (enc p.2).columns = (enc q.2).columns from h))
  exact Prod.ext ((g.rank.identify b.rank).mpr e) e

theorem of_word (g : Good K p) (b : Good K q) (h : p.1 = q.1) : p = q :=
  Prod.ext h ((g.rank.identify b.rank).mp h)

theorem tier (g : Good K p) : tierY p.1 = K ∧ tierB p.2 = K := by
  obtain ⟨y,x,rfl,t⟩ := g
  have a : cols (cut (raw y x) 3) = (code (Ord.Jk (K+1))).columns := by
    rw [cols_cut];exact t.beginB
  have b : cols (seed K 0) = (code (Ord.Jk (K+1))).columns := by
    rw [raw_seed,Ord.Vstart];rfl
  have eq := of_cols (pre (show Good K (raw y x) from ⟨_,_,rfl,t⟩) le_rfl) (good_seed K 0) (a.trans b.symm)
  have d : tierY (cut (raw y x) 3).1 = K ∧ tierB (cut (raw y x) 3).2 = K := by
    simp only [eq,seed,tierY,tierB,(Ladder.readY Eight.ranks K (some 0)).1,(Ladder.readB 8 K (some 0)).1,and_self]
  unfold tierY tierB at d ⊢
  change (cut (raw y x) 3).1[1]?.getD 0 - 4 = K ∧ Program.readHeader ((cols (cut (raw y x) 3))[1]?.getD .nil) = K at d
  rw [cols_cut,List.getElem?_take_of_lt (by decide : 1 < 3)] at d
  exact ⟨by simpa only [cut,List.getElem?_take_of_lt (by decide : 1 < 3+2)] using d.1,d.2⟩

theorem earlier (g : Good K p) (l : 2 ≤ i) (w : i < width p) : top p i < i := by
  obtain ⟨y,x,rfl,t⟩ := g
  obtain ⟨r,m,u,_,_,e⟩ := t.atCol l w
  rw [top_dbl (p:=raw y x) e];have h := OmegaY.Normalization.Scale.Table.lt u.high;omega

end Good
end
end R5Series.Figure
