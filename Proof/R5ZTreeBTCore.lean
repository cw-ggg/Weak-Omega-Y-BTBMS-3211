import R5ZZoneBTRun
import R5ZCantorPromote

/-! §3.2 以同一个 peel 读根下低片和升层各低片。 -/
set_option maxHeartbeats 1800000
namespace R5ZTreeBT
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5ZFan R5ZSupportBT R5ZBTZone R5ZZoneBTRun
open R5ZBTMaterial hiding pair
open R5Z.Cantor (Named B Codec)
open R5WReselectReview (Cut)
open R5ZPaste (node_cols)
abbrev T := Named Forest Forest
abbrev width (d : Forest) := d.cols.length
abbrev nilT : T := .tail .empty

def keep (a : Column) := decide (a ≠ bare 1 ∧ a ≠ pair 1)
def head (d : Forest) : Forest := .node (d.cols.takeWhile keep)
def low (d : Forest) := d.cols.dropWhile keep
def layer (d : Forest) := peel (width (head d)+1) 1 (low d)
def join (h : Forest) (w : Layer) : Forest := .node (h.cols ++ putLayer (width h+1) 1 w)

variable {d h v : Forest} {c : Column} {cs ds bs : List Column} {r p : ℕ} {w : Layer}

theorem split (d : Forest) : (head d).cols ++ low d = d.cols := List.takeWhile_append_dropWhile

theorem head_keep (m : c ∈ (head d).cols) : keep c = true := by
  change c ∈ d.cols.takeWhile keep at m
  generalize d.cols = cs at m
  induction cs with
  | nil => contradiction
  | cons a cs ih =>
    rw [List.takeWhile_cons] at m;split at m
    · next e => rcases List.mem_cons.mp m with rfl|m;exact e;exact ih m
    contradiction

theorem low_start (e : low d = c::cs) : trigger true c = some 1 := by
  have l : ¬ keep c = true := by
    unfold low at e;generalize d.cols = ds at e
    induction ds with
    | nil => contradiction
    | cons a ds ih =>
      rw [List.dropWhile_cons] at e;split at e
      · exact ih e
      next k => rwa [← (List.cons.inj e).1]
  rw [trigger_iff];simp [keep] at l;tauto

theorem block_head (u : DoubleBlock d) : DoubleBlock (head d) := by
  obtain ⟨cs,t⟩ := u.start
  have k := u.2
  rw [t,List.tail_cons] at k
  rw [head,t,List.takeWhile_cons,if_pos (show keep doubleRoot = true by decide)]
  exact ⟨rfl,fun a m => k _ ((List.takeWhile_prefix keep).subset m)⟩

theorem prefix_supplied (u : Supplied d) (p : DoubleBlock h) (e : d.cols = h.cols ++ cs) : Supplied h := by
  obtain ⟨_,x,y,g⟩ := R5ZPaste.supplied_iff.mp u
  have t : y.val.val.cols = (adjoin x.val.val h).cols ++ moved (x.val.val.cols.length-1) cs := by
    rw [g.2.2,adjoin,adjoin,Tree.cols,Tree.cols,shift,shift,ker_map_cols,ker_map_cols,e,
      List.map_append,List.append_assoc]
  obtain ⟨a,j,_⟩ := prefix_cut t
  rw [node_cols] at j
  exact ((R5ZBTAdmit.install_iff g.1 p).mp ⟨a,j.symm⟩).1

theorem real_head (u : Supplied d) : RealHead (head d) := by
  have k (a : Column) (m : a ∈ (head d).cols.tail) := of_decide_eq_true
    (head_keep (d:=d) (List.mem_of_mem_tail m))
  exact ⟨prefix_supplied u (block_head u.1) (split d).symm,
    fun m => (k _ m).1 rfl,fun m => (k _ m).2 rfl⟩

theorem low_high (p : DoubleBlock d) : ∀ a ∈ low d, stays 1 a = true := by
  obtain ⟨cs,t⟩ := p.start
  have k := p.2
  rw [t,List.tail_cons] at k
  rw [low,t,List.dropWhile_cons,if_pos (show keep doubleRoot = true by decide)]
  exact fun _ m => k _ ((List.dropWhile_suffix keep).subset m)

theorem whole_context (d : Forest) : Context d [] d.cols := by
  intro i w a
  rw [node_cols] at a;exact fuel_enough (Nat.lt_succ_self _) a

theorem complete (l : ∀ a ∈ cs, stays p a = true) : segment p cs = cs := by
  simpa only [segment,List.append_nil,show List.takeWhile (stays p) [] = [] from rfl] using
    List.takeWhile_append_of_pos (l₂:=[]) l

theorem scan_head (hi : ∀ q, bare q ∈ bs → 2 ≤ q) (exit : Exit 2 cs)
    (m : v ∈ scan (r+bs.length) cs) : v ∈ scan r (bs ++ cs) := by
  induction bs using (measure List.length).wf.induction generalizing r with
  | h ls ih =>
    cases ls with
    | nil => exact m
    | cons t ls =>
      rw [List.cons_append,unfold_scan,R5ZBTZone.step]
      rw [List.length_cons,show r+(ls.length+1) = r+1+ls.length by omega] at m
      cases f : port t with
      | none => exact List.mem_append_right _ (ih ls (Nat.lt_succ_self _) (fun q l => hi q (.tail _ l)) m)
      | some q =>
        obtain rfl := port_iff.mp f
        have y := hi q (.head _)
        let ws := ls.dropWhile (stays q)
        have w : segment q ls ++ ws = ls := List.takeWhile_append_dropWhile
        have g : Exit q (ws ++ cs) := by
          have v : Exit q ws := exit_drop _ _
          revert v;cases ws with
          | nil => exact fun _ => exit.mono y
          | cons => exact fun v => v
        obtain ⟨l,h⟩ := split_segment (cs:=segment q ls) (fun _ m => in_segment m) g
        rw [← List.append_assoc,w] at l h
        have n := congrArg List.length w;rw [List.length_append] at n
        dsimp only;rw [l,h];apply List.mem_cons_of_mem
        have sub : ws ⊆ bare q :: ls := fun _ x => .tail _ (by rw [← w];exact List.mem_append_right _ x)
        apply ih ws (by change ws.length < ls.length+1;omega) (fun _ l => hi _ (sub l))
        rw [show r+1+(segment q ls).length+ws.length = r+1+ls.length by omega];exact m

theorem root_read (u : Supplied d) : join (head d) (layer d) = d ∧
    ((layer d).val = .empty ∨ (layer d).val ∈ values d) := by
  obtain ⟨p,x,y,g⟩ := R5ZPaste.supplied_iff.mp u
  have ctx := whole_context d
  have high := low_high p
  obtain ⟨as,e⟩ := (block_head p).start
  have eq := split d
  rw [e,List.cons_append] at eq
  rw [← split d] at ctx
  have z := Context.tail (ds:=(head d).cols) ctx
  rw [join,layer,values_eq,names_eq eq.symm]
  cases k : low d with
  | nil =>
    rw [peel_nil,put_nil,show paintAll (width (head d)+1) 1 Tree.empty.cols = [] from rfl,List.append_nil]
    have a := split d;rw [k,List.append_nil] at a
    exact ⟨by rw [a,node_cols],.inl rfl⟩
  | cons c cs =>
    rw [k] at high z
    have tr := low_start k
    have b := peel_back g z tr
    rw [List.nil_append,List.length_map,complete (List.forall_mem_cons.mp high).2] at b
    refine ⟨by rw [b.1,← k,split,node_cols],b.2.imp_right ?_⟩
    intro m
    apply scan_head
    · intro q l
      have v := (block_head p).2
      rw [e,List.tail_cons] at v
      have y : 1 ≤ q := of_decide_eq_true (v _ l)
      exact y.lt_of_ne fun r => (of_decide_eq_true (head_keep (d:=d) (c:=bare q)
        (by rw [e];exact .tail _ l))).1 (by rw [r])
    · intro q h
      rcases trigger_iff.mp tr with rfl|⟨_,rfl⟩ <;> obtain rfl := Option.some.inj h <;> decide
    rw [← show (head d).cols.length+1 = 2+as.length by rw [e,List.length_cons];omega];exact m
end R5ZTreeBT
