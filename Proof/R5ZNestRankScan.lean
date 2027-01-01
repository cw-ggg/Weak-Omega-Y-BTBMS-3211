import R5ZNestRankPrint
import R5ZNestRankNative

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 16000
namespace R5ZNestRank
open TBMSY TBMSY.Lift TBMSY.Private TBMSY.Reader
open TBMS.Native (Expr Column one)

def word (n : ℕ) : ZeroY.Expr := ⟨original n,by
  change ZeroY.Legal (1 :: 2 :: 4 :: 8 :: 13 :: 20 :: List.replicate n 28)
  simp [ZeroY.Legal]⟩

theorem length (n : ℕ) : (word n).values.length = n+6 := by
  simp [word,original]

def extra (i : ℕ) : Vertex := ⟨i,1,[[5,4,3,2,1,0],[5,4,3,2,1]],0⟩
abbrev v2 : Vertex := ⟨2,1,[[1,0],[1]],0⟩
abbrev v3 : Vertex := ⟨3,1,[[2,1,0],[2,1],[2]],0⟩

abbrev v4 : Vertex := ⟨4,1,[[3,2,1,0],[3,2,1]],0⟩
abbrev v5 : Vertex := ⟨5,1,[[4,3,2,1,0],[4,3,2,1],[4]],0⟩

theorem fixed : vertex (word 1) 0 = zero ∧ vertex (word 1) 1 = ib ∧
    vertex (word 1) 2 = v2 ∧ vertex (word 1) 3 = v3 ∧ vertex (word 1) 4 = v4 ∧
    vertex (word 1) 5 = v5 ∧ vertex (word 1) 6 = extra 6 := by
  decide +kernel

def jump (i j : ℕ) := if j = 6 then i else j

variable {n i : ℕ}

theorem digit (a : 6 ≤ i) (b : i < n+6) : v (word n) 0 i = 28 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le a
  rw [Nat.add_comm]
  change ((List.replicate n (28 : ℕ))[k]?).getD 1 = 28
  rw [List.getElem?_replicate,if_pos (by omega)];rfl

theorem public_jump (a : 6 ≤ i) (b : i < n+6) : Public (word 1) (word n) (jump i) := by
  refine ⟨rfl,?_,?_,?_,?_⟩
  · intro j l;rw [length] at l ⊢;unfold jump;split <;> omega
  · intro j k t l;rw [length] at l;unfold jump;split_ifs <;> omega
  · intro j l;rw [length] at l
    rcases j with _|_|_|_|_|_|_|k
    all_goals try rfl
    · exact digit a b
    omega
  intro j k t l h;rw [length] at t
  have e : j = 5 := by unfold jump at l h;split_ifs at * <;> omega
  subst j
  change 5 < k at l;change k < i at h
  change v (word n) 0 i ≤ _
  rw [digit a b,digit (by omega) (by omega)]

theorem tracks (a : 6 ≤ i) (b : i < n+6) (t j : ℕ) (l : j ≤ 6) :
    trail ((M (word n)).row t) (jump i j) = trail ((M (word 1)).row t) j := by
  induction j using Nat.strongRecOn with
  | ind j ih =>
    have p := ((public_jump a b).rows_agree t j (by rw [length];omega)).2
    unfold parent at p
    rw [trail,trail,p]
    cases e : ((M (word 1)).row t).parent j with
    | none => rfl
    | some z =>
      have v := ((M (word 1)).row t).parent_left e
      change jump i z :: trail _ (jump i z) = z :: trail _ z
      rw [ih z v (by omega),jump,if_neg (by omega)]

theorem vertex_extra (a : 6 ≤ i) (b : i < n+6) : vertex (word n) i = extra i := by
  have q := public_jump a b
  have g : 6 < (word 1).values.length := by rw [length];omega
  have p : vertex (word n) i = { vertex (word 1) 6 with no := i } := by
    rw [actual _ _ (by rw [length];omega),actual _ _ g]
    have t := q.top_eq _ g
    have j := q.height_eq _ g
    change top (word n) i = _ at t
    change h (word n) i = _ at j
    have w (r) : trail ((M (word n)).row r) i = trail ((M (word 1)).row r) 6 :=
      tracks a b r 6 le_rfl
    have tip : top (word 1) 6 = 1 := by
      have z := fixed.2.2.2.2.2.2
      rw [actual _ _ g] at z
      exact congrArg Vertex.tip z
    simp only [physical,t,tip,j,w,show ¬(1:ℕ) = 2 by decide,↓reduceIte]
  rw [p,fixed.2.2.2.2.2.2];rfl

abbrev item (v : Vertex) : Cell := ⟨v,[]⟩

def tails (i k : ℕ) : List Cell := (List.range' i k).map (fun j => item (extra j))

theorem tails_succ (i k : ℕ) : tails i (k+1) = item (extra i) :: tails (i+1) k := by
  rw [tails,List.range'_succ,List.map_cons];rfl

def items (n : ℕ) := item zero :: item ib :: item v2 :: item v3 :: item v4 :: item v5 :: tails 6 n

theorem scanned (n : ℕ) : scan (word n) = items n := by
  have tail (i k : ℕ) (a : 6 ≤ i) (b : i+k ≤ n+6) :
      walk (word n) i (List.replicate k 28) = tails i k := by
    induction k generalizing i with
    | zero => rw [List.replicate_zero,walk,tails,List.range'_zero,List.map_nil]
    | succ k ih =>
      rw [List.replicate_succ,plain _ _ _ (vertex_extra a (by omega)) (fun _ => rfl),
        ih _ (by omega) (by omega),tails_succ]
  have pre (j : ℕ) (l : j < 6) : vertex (word n) j = vertex (word 1) j := by
    apply from_prefix
    apply ZeroY.Expr.ext
    change ([1,2,4,8,13,20] ++ List.replicate n 28).take (j+1) =
      ([1,2,4,8,13,20] ++ List.replicate 1 28).take (j+1)
    rw [List.take_append_of_le_length (by simp;omega), List.take_append_of_le_length (by simp;omega)]
  obtain ⟨a,b,c,d,e,f,_⟩ := fixed
  change walk (word n) 0 (1::2::4::8::13::20::List.replicate n 28) = _
  rw [plain _ 0 _ ((pre _ (by decide)).trans a) (fun _ => rfl),
      plain _ 1 _ ((pre _ (by decide)).trans b) (fun _ => rfl),
      plain _ 2 _ ((pre _ (by decide)).trans c) (fun _ => rfl),
      plain _ 3 _ ((pre _ (by decide)).trans d) (fun _ => rfl),
      plain _ 4 _ ((pre _ (by decide)).trans e) (fun _ => rfl),
      plain _ 5 _ ((pre _ (by decide)).trans f) (fun _ => rfl),tail _ _ (by decide) (by omega)]
  rfl

theorem plain_items (n : ℕ) : ∀ c ∈ items n, c.side = false := by
  have aux (i k : ℕ) : ∀ c ∈ tails i k, c.side = false := by
    induction k generalizing i with
    | zero => simp [tails]
    | succ k ih => rw [tails_succ];exact List.forall_mem_cons.mpr ⟨rfl,ih _⟩
  exact List.forall_mem_cons.mpr ⟨rfl,List.forall_mem_cons.mpr ⟨rfl,List.forall_mem_cons.mpr
    ⟨rfl,List.forall_mem_cons.mpr ⟨rfl,List.forall_mem_cons.mpr ⟨rfl,List.forall_mem_cons.mpr ⟨rfl,aux _ _⟩⟩⟩⟩⟩⟩

def simple (c : Cell) : Column := Column.ofEntries ((List.range c.height).map fun t =>
  ((c.row t).length,one))

theorem build_plain (q : List Cell) (a : ∀ i ∈ q, i.side = false) (f : List ℕ → Expr) :
    build f q = Expr.ofColumns (q.map simple) := by
  have off (i : Cell) (h : i ∈ q) (t : ℕ) : charged q i t = none := by
    have e : q.find? (crossing i t) = none := by
      apply List.find?_eq_none.mpr
      intro j m
      simp [crossing,a j m]
    simp [charged,a i h,e]
  rw [build,List.filter_eq_self.mpr (fun i h => by simp [closed,a i h])]
  apply congrArg Expr.ofColumns
  apply List.map_congr_left
  intro i hi
  simp only [column,simple,off i hi,width]

theorem raw_word (n : ℕ) : raw (word n) = digits n := by
  have e (i k : ℕ) : (tails i k).map simple = List.replicate k (duo 6 5) := by
    induction k generalizing i with
    | zero => rfl
    | succ k ih => rw [tails_succ,List.map_cons,ih,List.replicate_succ];rfl
  rw [raw,run,scanned,build_plain _ (plain_items n),items]
  simp only [List.map_cons,e];rfl
end R5ZNestRank
