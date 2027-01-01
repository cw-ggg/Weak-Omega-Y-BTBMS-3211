import R5ZTreeBTCore
set_option maxHeartbeats 1800000
namespace R5ZTreeBT
open BTBMS BTBMS.Scan BTBMS.Closure R5Z.BT R5Z.Phys R5ZFan R5ZSupportBT R5ZBTZone R5ZZoneBTRun
open R5ZBTMaterial hiding pair
open R5Z.Cantor (Named B Codec)
open R5WReselectReview (Cut)
open R5ZPaste (node_cols)
variable {d e h j v : Forest} {c : Column} {cs ds bs : List Column} {r p n : ℕ} {w : Layer}
variable {s t a b : T} {es : List Forest}

theorem peel_size (m : e ∈ (peel r p cs).kids) : width e ≤ cs.length := by
  induction cs using (measure List.length).wf.induction generalizing r with
  | h cs ih =>
    cases cs with
    | nil => rw [peel_nil] at m;contradiction
    | cons c cs =>
      rw [peel_cons] at m;split at m
      · have k := congrArg List.length (show segment (p+1) cs ++ cs.dropWhile (stays (p+1)) = cs from
          List.takeWhile_append_dropWhile)
        rw [List.length_append] at k
        rcases List.mem_cons.mp m with rfl|l
        · rw [width,unkid_width,List.length_cons];omega
        exact (ih _ (drop_lt _ c cs) l).trans (drop_lt _ c cs).le
      contradiction

theorem shorter (z : 0 < width (head d)) (m : e ∈ (layer d).kids) : width e < width d := by
  have l := peel_size m
  have w := congrArg List.length (split d);rw [List.length_append] at w
  unfold width at *;omega

theorem pos (u : DoubleBlock d) : 0 < width d := by
  obtain ⟨cs,e⟩ := u.start;rw [width,e,List.length_cons];omega

def link : T → T → T
  | .node h s _,t => .node h s t
  | .tail _,t => t

def chain (v : Forest) (ts : List T) := ts.foldr link (.tail v)

def step (d : Forest) (go : ∀ e, width e < width d → T) : T :=
  if z : 0 < width (head d) then
    .node (head d) (chain (layer d).val ((layer d).kids.pmap go (fun _ m => shorter z m))) nilT
  else nilT

def tree (d : Forest) : T := bounded width step d
def packet (w : Layer) := chain w.val (w.kids.map tree)

theorem tree_eq (u : DoubleBlock d) : tree d = .node (head d) (packet (layer d)) nilT := by
  rw [tree,bounded_eq,step,dif_pos (pos (block_head u)),List.pmap_eq_map];rfl

theorem packet_nil (v : Forest) : packet ⟨[],v⟩ = .tail v := rfl

theorem packet_cons (u : DoubleBlock d) (es : List Forest) (v : Forest) :
    packet ⟨d::es,v⟩ = .node (head d) (packet (layer d)) (packet ⟨es,v⟩) := by
  change link (tree d) _ = _;rw [tree_eq u];rfl

def merge (h : Forest) (u w : Layer) : Layer := ⟨join h u :: w.kids,w.val⟩

noncomputable def unpack : T → Layer := Named.rec (motive:=fun _ => Layer) plain (fun h _ _ => merge h)

def readStep (prev : T → Layer) : T → Layer
  | .tail v => plain v
  | .node h s t => merge h (prev s) (prev t)

def back : ℕ → T → Layer := Nat.rec (motive:=fun _ => T → Layer) (fun _ => plain .empty)
  (fun _ => readStep)

def pack (n : ℕ) (t : T) := ((back n t).kids.head?).getD .empty

theorem back_eq (b : Named.height t ≤ n) : back n t = unpack t := by
  induction t generalizing n with
  | tail v => change 1 ≤ n at b;cases n with
    | zero => omega
    | succ => rfl
  | node h s t i j =>
    change max (Named.height s) (Named.height t)+1 ≤ n at b
    cases n with
    | zero => omega
    | succ n =>
      change merge h (back n s) (back n t) = _
      rw [i (by omega),j (by omega)];rfl

theorem pack_eq (b : Named.height (.node h s t) ≤ n) : pack n (.node h s t) = join h (unpack s) := by
  rw [pack,back_eq b];rfl

theorem height_packet (l : ∀ e ∈ es, DoubleBlock e ∧ Named.height (tree e) ≤ width e+1) (v : Forest) :
    Named.height (packet ⟨es,v⟩) ≤ (es.map width).sum+1 := by
  induction es with
  | nil => exact le_rfl
  | cons d es ih =>
    obtain ⟨⟨p,q⟩,k⟩ := List.forall_mem_cons.mp l
    have b := ih k
    rw [tree_eq p] at q
    change max (Named.height (packet (layer d))) 1+1 ≤ _ at q
    have := pos p
    rw [packet_cons p,List.map_cons,List.sum_cons]
    change max (Named.height (packet (layer d))) (Named.height (packet ⟨es,v⟩))+1 ≤ _
    omega

theorem unkid_double (hi : ∀ a ∈ bs, stays (p+1) a = true) : DoubleBlock (unkid r bs) := by
  refine ⟨rfl,?_⟩
  rw [unkid,ker_map_cols,Tree.cols,List.tail_cons,Tree.cols]
  intro a m
  obtain ⟨c,g,rfl⟩ := List.mem_map.mp m
  have z := hi _ g
  cases c with
  | nil => contradiction
  | cons a cs =>
    have y : p+1 ≤ a.1 := of_decide_eq_true z
    exact decide_eq_true (show 1 ≤ if r ≤ a.1 then a.1+1-r else a.1 by split <;> omega)

theorem peel_info (r p : ℕ) (cs : List Column) :
    (∀ e ∈ (peel r p cs).kids, DoubleBlock e) ∧
    ((peel r p cs).kids.map width).sum ≤ cs.length := by
  induction cs using (measure List.length).wf.induction generalizing r with
  | h cs ih =>
    cases cs with
    | nil => rw [peel_nil];exact ⟨by simp,le_rfl⟩
    | cons c cs =>
      rw [peel_cons];split
      · have k := congrArg List.length (show segment (p+1) cs ++ cs.dropWhile (stays (p+1)) = cs from
          List.takeWhile_append_dropWhile)
        rw [List.length_append] at k
        obtain ⟨a,b⟩ := ih _ (drop_lt (p+1) c cs) (r+1+(segment (p+1) cs).length)
        refine ⟨List.forall_mem_cons.mpr ⟨unkid_double (p:=p) (fun _ m => in_segment m),a⟩,?_⟩
        dsimp only;rw [List.map_cons,List.sum_cons,width,unkid_width,List.length_cons];omega
      exact ⟨by simp,Nat.zero_le _⟩

theorem kids_double (m : e ∈ (layer d).kids) : DoubleBlock e := (peel_info _ _ _).1 _ m

theorem height_tree (u : DoubleBlock d) : Named.height (tree d) ≤ width d+1 := by
  induction d using (measure width).wf.induction with
  | h d ih =>
    have a := pos (block_head u)
    have t := height_packet (es:=(layer d).kids) (fun e m => ⟨kids_double m,
      ih e (shorter a m) (kids_double m)⟩) (layer d).val
    change Named.height (packet (layer d)) ≤ ((layer d).kids.map width).sum+1 at t
    have y : ((layer d).kids.map width).sum ≤ (low d).length := (peel_info _ _ _).2
    have l := congrArg List.length (split d);rw [List.length_append] at l
    rw [tree_eq u]
    change max (Named.height (packet (layer d))) 1+1 ≤ _
    unfold width at *;omega
end R5ZTreeBT
