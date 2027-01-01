import R5ZCantorTable
import R5ZSupportBTLeaves
import R5ZCantorTop
import R5ZCantorRead

/-! 普通 extractZones 的名字投影。位置是本层的实际栈长，附高从当前列的下一位起算。 -/
set_option maxHeartbeats 1400000
namespace R5ZBTZone
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.Phys R5ZFan R5ZSupportBT
open R5Series.Figure.Gate (stripPort)
open R5WReselectReview (Cut)
open R5Z.Cantor (leaves)
open R5Z.Cantor.BT (cnf)

abbrev mass (cs : List Column) := mu (.node cs)

def bare (p : ℕ) : Column := [(p,.empty)]

def port : Column → Option ℕ
  | [(p,.node [])] => some p
  | _ => none

def rename (r p : ℕ) (cs : List Column) : Forest :=
  Tree.map (· - r) (.node (cs.map (stripPort p)))

def value (r p : ℕ) (cs : List Column) := rename r p (bare p :: segment p cs)

abbrev Reader := ℕ → List Column → List Forest

def step (go : Reader) (r : ℕ) : List Column → List Forest
  | [] => []
  | c :: cs =>
    match port c with
    | some p => value r p cs :: go (r + 1 + (segment p cs).length) (cs.dropWhile (stays p))
    | none => (c.flatMap fun e => go (r+1) e.2.cols) ++ go (r+1) cs

def readAt (n : ℕ) := Nat.rec (motive:=fun _ => Reader) (fun _ _ => []) (fun _ => step) n

def scan (r : ℕ) (cs : List Column) := readAt (mass cs + 1) r cs

def names (d : Forest) := scan 0 ([] :: d.cols)

def atoms (d : Forest) := R5Z.Cantor.Table.names ((names d).map cnf)

def Occurs (d : Forest) (e : Cut) := e.val.val ∈ atoms d

variable {cs ts : List Column} {c : Column} {n r p : ℕ} {a d v : Forest}

theorem cons_mass (c : Column) (cs : List Column) : mass (c :: cs) = mass [c] + mass cs :=
  mu_app [c] cs

theorem strip_mass (p : ℕ) (cs : List Column) : mass (cs.map (stripPort p)) = mass cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    rw [List.map_cons,cons_mass,ih,cons_mass c,stripPort]
    split
    · next e => rw [e];rfl
    rfl

theorem rename_mass (r p : ℕ) (cs : List Column) : mu (rename r p cs) = mass cs := by
  rw [rename,mu_map];exact strip_mass p cs

theorem port_iff : port c = some p ↔ c = bare p := by
  constructor
  · unfold port;split
    · intro e;rw [Option.some.inj e];rfl
    intro e;contradiction
  rintro rfl;rfl

theorem segment_mass (p : ℕ) (cs : List Column) :
    mass (segment p cs) + mass (cs.dropWhile (stays p)) = mass cs := by
  rw [← mu_app,segment,List.takeWhile_append_dropWhile]

theorem rest_lt (c : Column) (cs : List Column) : mass cs < mass (c :: cs) := by
  rw [cons_mass];exact Nat.lt_add_of_pos_left (mu_pos_E2 (by simp [Tree.cols]))

theorem inner_lt {e : ℕ × Forest} (m : e ∈ c) (cs : List Column) :
    mass e.2.cols < mass (c :: cs) := by
  rw [mass,mu_cols];exact mu_sub (bs:=[]) (F:=.node (c::cs)) rfl m

theorem stable (h : mass cs < n) (r : ℕ) : readAt n r cs = step scan r cs := by
  induction n using Nat.strongRecOn generalizing cs r with
  | ind n ih =>
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    have sub (ts : List Column) (k : mass ts < mass cs) (i : ℕ) : readAt n i ts = scan i ts := by
      rw [ih n (by omega) (by omega),scan,ih (mass ts+1) (by omega) (by omega)]
    change step (readAt n) r cs = _
    cases cs with
    | nil => rfl
    | cons c cs =>
      have l := rest_lt c cs
      simp only [step]
      cases port c with
      | some p =>
        have t := segment_mass p cs
        dsimp only
        rw [sub _ (show mass (cs.dropWhile (stays p)) < mass (c :: cs) by omega)]
      | none =>
        dsimp only;rw [sub cs l];congr 1
        rw [List.flatMap_def,List.flatMap_def];congr 1
        exact List.map_congr_left (fun e m => sub _ (inner_lt m cs) _)

theorem unfold_scan (r : ℕ) (cs : List Column) : scan r cs = step scan r cs :=
  stable (Nat.lt_succ_self _) _

theorem scan_mass (m : v ∈ scan r cs) : mu v ≤ mass cs := by
  induction cs using (measure mass).wf.induction generalizing r with
  | h cs ih =>
    rw [unfold_scan] at m
    cases cs with
    | nil => contradiction
    | cons c cs =>
      have l := rest_lt c cs
      rw [step] at m
      cases k : port c with
      | none =>
        rw [k] at m
        rcases List.mem_append.mp m with q|q
        · obtain ⟨e,t,u⟩ := List.mem_flatMap.mp q
          exact (ih _ (inner_lt t cs) u).trans (inner_lt t cs).le
        exact (ih _ l q).trans l.le
      | some p =>
        rw [k] at m
        have t := segment_mass p cs
        rcases List.mem_cons.mp m with rfl|m
        · rw [value,rename_mass,(port_iff.mp k),cons_mass,cons_mass (bare p) cs];omega
        have z : mass (cs.dropWhile (stays p)) < mass (c :: cs) := by omega
        exact (ih _ z m).trans z.le

theorem names_eq (h : d.cols = doubleRoot :: cs) : names d = scan 2 cs := by
  rw [names,h,unfold_scan];change scan 1 (doubleRoot :: cs) = _
  rw [unfold_scan];rfl

theorem names_mass (h : isDouble d = true) (m : v ∈ names d) : mu v + 2 ≤ mu d := by
  obtain ⟨cs,k⟩ : ∃ cs, d.cols = doubleRoot :: cs := by
    simpa [isDouble,List.head?_eq_some_iff] using h
  rw [names_eq k] at m
  rw [← mu_cols d,k,← mass,cons_mass,show mass [doubleRoot] = 2 from rfl]
  exact (Nat.add_comm _ _).trans_le (Nat.add_le_add_left (scan_mass m) _)

theorem mem_atoms : a ∈ atoms d ↔ ∃ v ∈ names d, a ∈ leaves (cnf v).term := by
  rw [atoms,R5Z.Cantor.Table.inside];simp
end R5ZBTZone
