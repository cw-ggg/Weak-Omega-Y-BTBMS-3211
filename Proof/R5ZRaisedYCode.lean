import R5ZRaisedYRows
set_option autoImplicit false
set_option maxHeartbeats 1300000
namespace R5ZRaisedY
open R5Z R5ZZoneYRun R5ZYZone
open R5Z.Letter hiding Stop
open R5Z.Outer.Y (initial)
variable {u v w t d e : Word} {xs ys ds es : Blocks}

def Seven (u : Word) := ∃ t, u = 7 :: t ∧ Above 7 t
def Sevens (xs : Blocks) := ∀ u ∈ xs, Seven u

def split7 (x : ℕ) (p : Word × Blocks) : Word × Blocks :=
  if x = 7 then ([],(7 :: p.1) :: p.2) else (x :: p.1,p.2)

def cut7 (v : Word) := v.foldr split7 ([],[])

theorem cut_cons (x : ℕ) (t : Word) : cut7 (x :: t) = split7 x (cut7 t) := rfl

theorem cut_spec (a : Above 6 t) (k : cut7 t = (v,xs)) :
    Above 7 v ∧ Sevens xs ∧ t = v ++ xs.flatten ∧ t.idxOf 7 = v.length := by
  induction t generalizing v xs with
  | nil => simp [cut7] at k;obtain ⟨rfl,rfl⟩ := k;simp [Above,Sevens]
  | cons x t ih =>
    obtain ⟨⟨u,ys⟩,z⟩ : ∃ p, cut7 t = p := ⟨_,rfl⟩
    obtain ⟨b,c,g,h⟩ := ih (fun _ m => a _ (.tail _ m)) z
    rw [cut_cons,z,split7] at k
    split at k
    · next l =>
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj k
        subst x
        exact ⟨by simp [Above],List.forall_mem_cons.mpr ⟨⟨_,rfl,b⟩,c⟩,by simp [g],List.idxOf_cons_self⟩
    next l =>
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj k
      exact ⟨List.forall_mem_cons.mpr ⟨by have := a _ List.mem_cons_self;omega,b⟩,c,
        by simp [g],by rw [List.idxOf_cons_ne t l,h];rfl⟩

theorem stop (p : Sevens xs) : Stop 7 xs.flatten := by
  cases xs with
  | nil => simp [Stop]
  | cons u xs => obtain ⟨_,rfl,_⟩ := p _ List.mem_cons_self;simp [Stop]

def topped (v : Word) (ds : Blocks) := if v = [] then ds else addCap (cap v) ds

def raisedLetters (t : Word) :=
  let p := cut7 (t.drop 3)
  (p.2.mapM lowerY).map (topped p.1)

def raisedRestore : Blocks → Word
  | [] => anchor
  | d :: ds =>
    let t := demand d
    let rest := if hat t = d then ds else d :: ds
    t ++ (rest.map raiseY).flatten

def Pair (u d : Word) := Copies u d ∧ Internal d

def Pairs (xs ds : Blocks) := List.Forall₂ Pair xs ds

theorem pairs (f : Pairs xs ds) : xs.mapM lowerY = some ds ∧ ds.map raiseY = xs ∧
    Pieces ds ∧ (∀ d ∈ ds, R5ZYFirst.Native d) ∧ xs.flatten.length = ds.flatten.length := by
  induction f with
  | nil => exact ⟨rfl,rfl,by simp [Pieces],by simp,rfl⟩
  | cons p _ ih =>
    obtain ⟨l,r,z⟩ := grid_spec p.1 p.2
    rw [List.mapM_cons,l,ih.1]
    exact ⟨rfl,by rw [List.map_cons,r,ih.2.1],List.forall_mem_cons.mpr ⟨p.2.1,ih.2.2.1⟩,
      List.forall_mem_cons.mpr ⟨R5ZYFirst.native_iff.mpr p.2,ih.2.2.2.1⟩,
      by rw [List.flatten_cons,List.flatten_cons,List.length_append,List.length_append,z,ih.2.2.2.2]⟩

theorem letters (k : cut7 t = (v,xs)) (f : Pairs xs ds) :
    raisedLetters (base t) = some (topped v ds) := by
  change ((cut7 t).2.mapM lowerY).map (topped (cut7 t).1) = _
  rw [k];exact congrArg (Option.map (topped v)) (pairs f).1

/-- 只在首字母吸收帽时检查向根返回。 -/
def Bound (v t : Word) : Blocks → Prop
  | [] => True
  | d :: _ => (v = [] ∨ cap v < d) → d ≤ 4 :: t

theorem restore_cap (h : High initial v) (n : v ≠ []) (ds : Blocks) :
    raisedRestore (cap v :: ds) = base v ++ (ds.map raiseY).flatten := by
  have e : hat (base v) = cap v := by rw [hat_base,if_neg n];rfl
  rw [raisedRestore,←show demand (hat (base v)) = demand (cap v) by rw [e],demand_hat h,if_pos e]

theorem restore_drop (h : High initial v) (s : Stop 7 t) (p : Double d)
    (n : v = [] ∨ cap v < d) (l : d ≤ 4 :: (v ++ t)) (ds : Blocks) :
    raisedRestore (d :: ds) = base v ++ ((d :: ds).map raiseY).flatten := by
  obtain ⟨w,rfl,_⟩ := p
  have k : Outer.Y.hat initial v ≤ w := by
    rcases n with rfl | k
    · exact le_of_not_gt (List.not_lt_nil _)
    exact le_of_lt (show Outer.Y.hat initial v < w from List.lex_cons_iff.mp k)
  have a : demand (4 :: w) = base v := congrArg base
    (between h (by decide) s k (le_of_not_gt (fun y => l.not_gt (List.Lex.cons y))))
  have b : hat (base v) ≠ 4 :: w := by
    rw [hat_base];split
    · simp
    next e => exact (n.resolve_left e).ne
  rw [raisedRestore,a,if_neg b]

theorem restore (h : High initial v) (s : Sevens xs) (f : Pairs xs ds)
    (b : Bound v (v ++ xs.flatten) ds) :
    raisedRestore (topped v ds) = base (v ++ xs.flatten) := by
  have l := (pairs f).2.1
  have e : base (v ++ xs.flatten) = base v ++ (ds.map raiseY).flatten := by rw [l,base,base,List.append_assoc]
  rw [e,topped]
  cases ds with
  | nil =>
    split
    · next y => rw [y];rfl
    next y => exact restore_cap h y []
  | cons d ds =>
    have r := restore_drop h (stop s) (pairs f).2.2.1.head (ds:=ds)
    split
    · next y => exact r (.inl y) (b (.inl y))
    next y =>
      rw [addCap];split
      · next z => exact r (.inr z) (b (.inr z))
      exact restore_cap h y _
end R5ZRaisedY
