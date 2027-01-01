import R5ZYZoneSupport
import R5ZCantorNativeTables
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace R5ZZoneYRun
open R5Z R5Z.Letter R5Z.Letter.SupportY R5Z.Cantor R5Z.Cantor.Codec
open OmegaY.Expansion.Dynamics (Expr)

abbrev Point (v : Word) := ∃ a : Y.point, Y.raw a = v

def logWord (w : Word) := Weak.thinLog CrownThin.primitive w
def pack (w : Word) := Direct.expand (logWord w)
def unpack (v : Word) := Weak.thin StrongRun.strong (Direct.cnf v)

theorem pack_spec {t : Expr} (s : R5Z.Thin.Shape t) (r : Relative t) :
    Point (pack t.val) ∧ unpack (pack t.val) = t.val ∧
    (Direct.cnf (pack t.val)).term = (logWord t.val).term := by
  have h := Weak.read_log CrownThin.primitive_ok s r
  obtain ⟨a,e,_⟩ := Direct.write _ h.1
  have q := Direct.writeback _ h.1
  refine ⟨⟨a,e.symm⟩,?_,q⟩
  apply (Weak.thin_iff Weak.strong_ok s r (a:=Direct.cnf (pack t.val)) (q.symm ▸ h.1)).mpr
  exact (congrArg (val Y.score) q).trans h.2

theorem unpack_spec {v : Word} (p : Point v) :
    pack (unpack v) = v ∧ (unpack v = [1] ∨ ∃ l, unpack v = 1 :: 2 :: l ∧ ∀ i ∈ l, 2 ≤ i) := by
  obtain ⟨a,rfl⟩ := p
  have h := (Direct.read a).1
  obtain ⟨s,k,q,e,u⟩ := Weak.write Weak.strong_ok h
  have f := Weak.read_log CrownThin.primitive_ok k q
  obtain ⟨b,y,l⟩ := Direct.write _ f.1
  have z : b = a := Y.unique (l.trans (f.2.trans (u.trans (Direct.read a).2)))
  change pack (Weak.thin StrongRun.strong (Direct.cnf (Roots.raw a))) = _ ∧ _
  constructor
  · rw [e];exact y.trans (congrArg Y.raw z)
  change Weak.thin StrongRun.strong (Direct.cnf (Roots.raw a)) = _ ∨ _
  rcases k with w|w
  · exact .inl (e.trans w)
  obtain ⟨l,b⟩ := w.start
  refine .inr ⟨l,e.trans b,fun i m => R5Z.Thin.Shape.min (.inr w) ?_⟩
  rw [b];simp [m]

variable {m x : ℕ} {u v w z : Word} {ds : Blocks}

def Above (m : ℕ) (w : Word) := ∀ i ∈ w, m < i

def Stop (m : ℕ) (w : Word) := ∀ i ∈ w.head?, i ≤ m

theorem stop_drop (m : ℕ) (w : Word) : Stop m (w.dropWhile (· > m)) := by
  have h := List.head?_dropWhile_not (· > m) w
  unfold Stop
  cases e : (w.dropWhile (· > m)).head? <;> simp_all

theorem above_take (m : ℕ) (w : Word) : Above m (w.takeWhile (· > m)) :=
  fun _ h => of_decide_eq_true (while_mem h)

theorem cut (a : Above m v) (s : Stop m w) :
    (v ++ w).takeWhile (· > m) = v ∧ (v ++ w).dropWhile (· > m) = w := by
  induction v with
  | nil => cases w <;> simp_all [Stop]
  | cons x v ih =>
    have l := a x List.mem_cons_self
    obtain ⟨b,c⟩ := ih (fun _ e => a _ (.tail _ e))
    simp [l,b,c]

def lowOut (m : ℕ) (v : Word) := (unpack v).tail.map (fun i => i+m-1)
def lowIn (m : ℕ) (u : Word) := pack (1 :: unbias m u)

theorem low_out (p : Point v) (m : ℕ) :
    Above m (lowOut m v) ∧ lowIn m (lowOut m v) = v ∧
    (lowOut m v = [] ∨ ∃ t, lowOut m v = (m+1) :: t) := by
  obtain ⟨h,q⟩ := unpack_spec p
  have k : ∀ i ∈ (unpack v).tail, 2 ≤ i := by
    rcases q with e|⟨l,e,b⟩
    · simp [e]
    rw [e,List.tail_cons,List.forall_mem_cons];exact ⟨le_rfl,b⟩
  refine ⟨?_,?_,?_⟩
  · intro i a; obtain ⟨j,b,rfl⟩ := List.mem_map.mp a;have := k j b;omega
  · rw [lowIn,lowOut,unbias,List.map_map,List.map_congr_left (g:=id) (by
      intro j b;have := k _ b;dsimp;omega),List.map_id]
    have e : 1 :: (unpack v).tail = unpack v := by
      rcases q with e|⟨_,e,_⟩ <;> rw [e] <;> rfl
    rwa [e]
  · rcases q with e|⟨_,e,_⟩
    · left;rw [lowOut,e];rfl
    right;rw [lowOut,e,List.tail_cons,List.map_cons,show 2+m-1=m+1 by omega];exact ⟨_,rfl⟩

theorem low_in (h : R5ZYZone.Internal w) (a : Above m v)
    (k : v = [] ∨ ∃ l, v = (m+1) :: l ∧ Zone w m l) :
    Point (lowIn m v) ∧ lowOut m (lowIn m v) = v ∧
    (Direct.cnf (lowIn m v)).term = (logWord (1 :: unbias m v)).term := by
  obtain ⟨s,e,p,r⟩ : ∃ s : Expr, s.val = 1 :: unbias m v ∧ R5Z.Thin.Shape s ∧ Relative s := by
    rcases k with rfl|⟨l,rfl,z⟩
    · obtain ⟨s,p,r,e,_⟩ := Weak.write_zero;exact ⟨s,e.symm,p,r⟩
    obtain ⟨s,e,r⟩ := h.zone z
    have b : s.val = 1 :: unbias m ((m+1) :: l) := by simp [e,unbias]
    refine ⟨s,b,.inr ⟨⟨l.map (fun i => i-m+1),e⟩,?_⟩,r⟩
    rw [b,List.tail_cons];intro j
    obtain ⟨i,g,k⟩ := List.mem_map.mp j;have := a i g;omega
  obtain ⟨b,f,q⟩ := pack_spec p r
  rw [lowIn,← e]
  refine ⟨b,?_,q⟩
  rw [lowOut,f,e,List.tail_cons,unbias,List.map_map,List.map_congr_left (g:=id) (by
    intro i g;have := a i g;dsimp;omega),List.map_id]

def kidsIn (m : ℕ) (u : Word) := (cut4 (u.map (fun i => i-m+2))).2
def kidsOut (m : ℕ) (ds : Blocks) := ds.flatten.map (fun i => i+m-2)

theorem kids_in (a : Above (m+1) v) (e : v = [] ∨ ∃ t, v = (m+2) :: t) :
    Pieces (kidsIn m v) ∧ kidsOut m (kidsIn m v) = v := by
  let u := v.map (fun i => i-m+2)
  have b : ∀ i ∈ u, 4 ≤ i := by
    intro i h; obtain ⟨j,g,rfl⟩ := List.mem_map.mp h;have := a j g;omega
  have c : u.idxOf 4 = 0 := by
    rcases e with rfl|⟨_,rfl⟩
    · rfl
    simp [u]
  obtain ⟨_,p,k,f⟩ := cut4_spec b (show cut4 u = ((cut4 u).1,kidsIn m v) from rfl)
  have g := List.length_eq_zero_iff.mp (f.symm.trans c)
  rw [g,List.nil_append] at k
  refine ⟨p,?_⟩
  rw [kidsOut,← k];unfold u
  rw [List.map_map,List.map_congr_left (g:=id) (by intro i h;have := a i h;dsimp;omega),List.map_id]

theorem kids_out (p : Pieces ds) (m : ℕ) :
    Above (m+1) (kidsOut m ds) ∧ kidsIn m (kidsOut m ds) = ds ∧
    (ds = [] ∨ ∃ t, kidsOut m ds = (m+2) :: t) := by
  have a : ∀ i ∈ ds.flatten, 4 ≤ i := by
    intro i h;obtain ⟨d,g,k⟩ := List.mem_flatten.mp h
    obtain ⟨l,rfl,b⟩ := p d g
    rcases List.mem_cons.mp k with rfl|u
    · exact le_rfl
    exact (b i u).le
  refine ⟨?_,?_,?_⟩
  · intro i h;obtain ⟨j,b,rfl⟩ := List.mem_map.mp h;have := a j b;omega
  · rw [kidsIn,kidsOut,List.map_map,List.map_congr_left (g:=id) (by
      intro i h;have := a i h;dsimp;omega),List.map_id,cut4_flatten p]
  · cases ds with
    | nil => left;rfl
    | cons d ds =>
      obtain ⟨l,rfl,_⟩ := p d List.mem_cons_self
      right;rw [kidsOut,List.flatten_cons,List.cons_append,List.map_cons,show 4+m-2=m+2 by omega]
      exact ⟨_,rfl⟩
end R5ZZoneYRun
