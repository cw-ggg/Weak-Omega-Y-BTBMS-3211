import R5ZRaisedY
import R5ZTreeSY
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace R5ZStableY
open R5Z R5Z.Cantor R5ZZoneYRun R5ZYZone R5ZTreeY R5ZRaisedY
open R5Z.Letter hiding Stop High
open R5Z.Outer.Y (State initial delta advance star)
variable {w u t h d pre v : Word} {g : Zones} {ds es : Blocks} {m : ℕ} {s : Tree}

def scanB (c : State) (t : Word) := t.foldr (fun x next (a : State) =>
  delta a x != 2 && next (advance a x)) (fun _ => true) c

def stable (w : List ℕ) : Bool :=
  !w.tail.isEmpty && w.tail.all (· > 7) && scanB ⟨[w.headD 4,2,1],0⟩ w.tail && !bitAt w
where bitAt (w : Word) := star ⟨[w.headD 4,2,1],0⟩ w.tail

theorem scanB_iff {c : State} : scanB c t = true ↔ Scan c t := by
  induction t generalizing c with
  | nil => exact iff_of_true rfl trivial
  | cons x t ih =>
    change ((delta c x != 2) && scanB (advance c x) t) = true ↔ _
    simp only [Bool.and_eq_true,bne_iff_ne,ih,scan_cons]

theorem stable_iff : stable (4 :: t) = true ↔ t ≠ [] ∧ High initial t ∧ bit (4 :: t) = false := by
  simp [stable, stable.bitAt, bit, High, Above, scanB_iff, initial, and_assoc]

/-- 每项都按薄化后的实际占位计数，保留重数。 -/
def mass (ds : Blocks) := (ds.map (fun v => (unpack v).tail.length)).sum

def visible (w : Word) := w.length - mass (names w)
def rank (w : Word) := 2 * visible w + (bit w).toNat

theorem mass_cons : mass (v :: ds) = (lowOut m v).length + mass ds := by simp [mass,lowOut]

theorem mass_append : mass (ds ++ es) = mass ds + mass es := by simp [mass]

def kept (g : Zones) := (g.filterMap fun c => match c with
  | .keep x => some x
  | .hole _ _ _ => none).length

theorem split (a : Legal false pre g) : (render g).length = kept g + mass (values g) := by
  induction a with
  | nil => rfl
  | @keep pre g x m _ _ _ ih =>
    rw [render_keep,List.length_cons,values_keep,ih,show kept (.keep x :: g) = kept g + 1 from rfl];omega
  | @hole pre g m ds v a _ _ _ ih =>
    obtain rfl := a.plain rfl
    rw [render_hole,List.length_append,values_hole,mass_cons (m:=m),ih]
    change (lowOut m v).length + _ = kept g + _;omega

theorem visible_eq (a : Legal false [1,2,4] g) : visible (4 :: render g) = kept g + 1 := by
  rw [visible,names,at_four,a.scan le_rfl,List.length_cons,split a]
  change _ - mass (values g) = _;omega

theorem physical (i : Internal w) : w.length = visible w + mass (names w) ∧ 0 < visible w := by
  obtain ⟨g,_,a,rfl⟩ := actual i false
  rw [visible_eq a,names,at_four,a.scan le_rfl,List.length_cons,split a]
  change _ = _ + mass (values g) ∧ _;omega

def weight (ds : Blocks) := (ds.map visible).sum

theorem weight_cons : weight (d :: ds) = visible d + weight ds := by simp [weight]

theorem weight_flat (a : LettersOK ds) : ds.flatten.length = weight ds + mass (ds.flatMap names) := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    obtain ⟨i,j⟩ := List.forall_mem_cons.mp a
    rw [List.flatten_cons,List.length_append,List.flatMap_cons,mass_append,weight_cons,ih j,(physical i).1];omega

theorem weight_pos (a : LettersOK ds) (n : ds ≠ []) : 0 < weight ds := by
  cases ds with
  | nil => contradiction
  | cons d ds => rw [weight_cons];have := (physical (a d List.mem_cons_self)).2;omega

theorem joined_size (r : RealHead h) (a : LettersOK ds) (b : Point v)
    (i : Internal (h ++ raw ds v)) : visible (h ++ raw ds v) = visible h + weight ds := by
  have k := (physical i).1
  rw [R5ZTreeSY.names_join r a b,mass_append,mass_append,List.length_append,raw_eq,
    List.length_append,List.length_map,weight_flat a,(physical r.1).1] at k
  have e : mass (if v = [] then [] else [v]) = (lowOut 4 v).length := by
    split
    · next z => rw [z];rfl
    rw [mass_cons (m:=4)];rfl
  rw [e] at k;rw [raw_eq];omega

theorem tree_bound (a : Graph ds v s) (i : LettersOK ds) (k : h ∈ Named.heads s) :
    visible h ≤ weight ds := by
  induction a with
  | tail => contradiction
  | @node d es u t ds v s r g _ left right =>
    obtain ⟨j,b⟩ := List.forall_mem_cons.mp i
    have y := children j
    rw [(joined r.2 g.data.1 g.data.2.1).2.2] at y
    have l : LettersOK es := fun _ m => (y.2 _ m).1
    rw [weight_cons,joined_size r l g.data.2.1 j]
    rcases List.mem_cons.mp k with rfl|m
    · omega
    rcases List.mem_append.mp m with m|m
    · have := left l m;omega
    have := right b m;omega

theorem treeSize (i : Internal d) (k : h ∈ Named.heads (tree d)) : RealHead h ∧ visible h ≤ visible d := by
  have a := single i
  exact ⟨a.data.2.2.2.1 _ k,by simpa [weight] using tree_bound a (List.forall_mem_singleton.mpr i) k⟩

theorem rank_lt (a : visible h < visible w) : rank h < rank w := by
  unfold rank;cases bit w <;> cases bit h <;> simp [Bool.toNat] <;> omega
end R5ZStableY
