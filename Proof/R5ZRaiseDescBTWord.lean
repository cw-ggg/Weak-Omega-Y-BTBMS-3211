import R5ZRaiseDescBTCap
set_option maxHeartbeats 1900000
namespace R5ZRaiseDescBT
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.Phys R5ZFan R5ZSupportBT R5ZBTZone
open R5ZZoneBTRun hiding cut
open R5ZRaisedBT
open R5ZTreeBT (head low layer tree packet book raiseHead Blocks)
open R5Z.Cantor (Named)
open R5ZBTMaterial (paintAll)
variable {d e y h : Forest} {cs ds bs : List Column} {c : Column} {p q r i n : ℕ}
  {s t : Forward} {f : ℕ → ℕ} {w : Layer} {b : Book}

open R5WReselectReview (Cut)
variable {x : Cut} {xs : List Forest}

theorem emitExit (u : Word xs) (i : ℕ) : Exit 1 (emit i xs) := by
  intro p t
  cases xs with
  | nil => contradiction
  | cons e es =>
    obtain ⟨_,k⟩ := emit_start u.cons.1 i es
    rw [k] at t;obtain rfl := Option.some.inj t;decide

theorem emitSize (u : Word xs) (i : ℕ) (m : e ∈ xs) : 2 + size e ≤ vis (emit i xs) := by
  induction xs generalizing i with
  | nil => contradiction
  | cons a xs ih =>
    obtain ⟨g,t⟩ := u.cons
    obtain ⟨cs,k⟩ := g.start
    have j : ∀ c ∈ (shift 1 (i-1) a).cols, c = doubleRoot ∨ stays 1 c = true := by
      obtain ⟨bs,f⟩ := (g.shifted (i-1)).start
      have hi := (g.shifted (i-1)).2;rw [f,List.tail_cons] at hi
      rw [f];exact List.forall_mem_cons.mpr ⟨.inl rfl,fun c m => .inr (hi c m)⟩
    rw [emit_cons,add (fun q h => of_decide_eq_true ((j _ h).resolve_left (by simp [bare,doubleRoot,lowRoot])))
      (emitExit t _),shift,ker_map_cols,mapSize (ker_shiftVal_strictMono _ _),k,
      show doubleRoot = pair 0 from rfl,pairSize]
    rcases List.mem_cons.mp m with rfl|m
    · rw [size,k,List.tail_cons];omega
    have := ih t (i+(pair 0::cs).length) m;omega

theorem total (u : Strong x.val.val) : size x.val.val = size (high x.val.val) +
    vis (emit (high x.val.val).cols.length (doubles x.val.val)) := by
  have v := ((strong_raw _).mp u).1
  have k := List.length_pos_iff.mp ((cut_len _).symm ▸ cut_pos v : 0 < (high x.val.val).cols.length)
  have l : ∀ j, bare j ∈ (high x.val.val).cols.tail → 1 ≤ j := by
    intro j m;cases j with
    | zero =>
      obtain ⟨a,g,h,_⟩ := high_spec u
      rw [g] at m;exact (h.2 (List.mem_of_mem_tail m)).elim
    | succ => omega
  have w : Word (doubles x.val.val) := fun _ m => doubles_block v m
  have t := congrArg Tree.cols (rebuild u)
  rw [size,← t,Tree.cols,List.tail_append_of_ne_nil k,add l (emitExit w _)];rfl

theorem letterSize (u : Strong x.val.val) (m : e ∈ scanLetters x.val.val) :
    size e < size x.val.val ∨ (size e = size x.val.val ∧ e = lift x.val.val ∧
      doubleRoot ∉ x.val.val.cols ∧ scanLetters x.val.val = [e]) := by
  have v := ((strong_raw _).mp u).1
  have t := total u
  have w : Word (doubles x.val.val) := fun _ m => doubles_block v m
  rw [scan_letters v,letters] at m ⊢
  have short (k : e ∈ doubles x.val.val) : size e < size x.val.val := by
    have := emitSize w (high x.val.val).cols.length k;omega
  split at m
  case isFalse => exact .inl (short m)
  next l =>
    rcases prepend_mem m with rfl|m
    · have g : size (lift (high x.val.val)) = size (high x.val.val) := capSize _
      by_cases ne : emit (high x.val.val).cols.length (doubles x.val.val) ≠ []
      · have := pos ne;left;omega
      push Not at ne
      have em : doubles x.val.val = [] := by
        by_contra h
        obtain ⟨a,k⟩ := List.exists_mem_of_ne_nil _ h
        have := emitSize w (high x.val.val).cols.length k;rw [ne,nil] at this;omega
      have eq := rebuild u;rw [ne,List.append_nil,R5ZPaste.node_cols] at eq
      have a := (cut_spec x.val.val).1;rw [eq] at a
      exact .inr ⟨g.trans (congrArg size eq),congrArg lift eq,a,by rw [if_pos l,em];rfl⟩
    exact .inl (short m)

end R5ZRaiseDescBT
