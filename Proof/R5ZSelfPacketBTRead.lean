import R5ZSelfPacketBTWrite
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace R5ZSelfPacketBT
open BTBMS R5Z R5Z.HistStart.Bare
open R5Z.PhysBT (forest Stack)
open R5ZStableInflate (BPacket BTree Charges)
open R5ZStableScanY (plain one charged grade)
open R5ZFullTowerPacket (unpack pack push StackRun stack_eval)
open R5ZStableCrownBT (Pad Prune)

def pad (u : ℕ) : Column → Option (ℕ × Column)
  | [] => none
  | (q,h)::t =>
    if q ≠ u then none else if h ≠ Tree.empty then some (u,(q,h)::t) else
      match t with
      | [] => none
      | (p,k)::y => if k ≠ Tree.empty then some (p,(p,k)::y) else
        if y = [] then none else some (p,y)

theorem pad_spec {u p : ℕ} {c y : Column} : pad u c = some (p,y) ↔ Pad u c p y := by
  constructor
  · cases c with
    | nil => intro h;contradiction
    | cons a t =>
      obtain ⟨q,h⟩ := a
      rw [pad.eq_def];dsimp only
      split
      · intro e;contradiction
      next e =>
        have := not_ne_iff.mp e;subst q
        split
        · next pos => intro g;cases g;exact .zero pos
        next eq =>
          have := not_ne_iff.mp eq;subst h
          cases t with
          | nil => intro g;contradiction
          | cons b r =>
            obtain ⟨i,k⟩ := b
            by_cases l : k = Tree.empty
            · subst k
              by_cases t : r = []
              · simp [t]
              simp only [ne_eq,not_true_eq_false,if_false,t,Option.some.injEq,Prod.mk.injEq]
              rintro ⟨rfl,rfl⟩; exact .two t
            simp only [ne_eq,l,not_false_eq_true,if_true,Option.some.injEq,Prod.mk.injEq]
            rintro ⟨rfl,rfl⟩;exact .one l
  intro a
  cases a with
  | zero h => simp [pad,h]
  | one h => simp [pad,h]
  | two h => simp [pad,h]

def high (j : ℕ) (a : BTree) := decide (2*j+1 < grade a)
def lower (j : ℕ) (ts : List BTree) := (ts.dropWhile (high j)).all (fun t => !high j t)

/-- 列首确定补裸数，按物理底体划分递归。每列检查同父归约后仍为原列。 -/
inductive Reads : ℕ → ℕ → List ℕ → Stack → List BTree → Prop where
  | nil {z u path} : Reads z u path [] []
  | node {z u p j : ℕ} {path : List ℕ} {c y : Column} {T B S : Stack}
      {r : Charges} {ks us : List BTree} :
      Pad u c p y → p ∈ path → j = path.idxOf p → StackRun (seed u p) y c →
      y.mapM (unpack z (path.take (j+1))) = some r →
      B = (PhysBT.body z T).cols → T = B ++ S →
      Reads (z+1) z (path.take (j+1) ++ [z]) B ks → lower j ks →
      Reads (z+1+B.length) u path S us →
      Reads z u path (c::T) (charged j r (.mk ks Tree.empty)::us)

abbrev Reader := ℕ → ℕ → List ℕ → Stack → Option (List BTree)

def scanStep (next : Reader) (z u : ℕ) (path : List ℕ) : Stack → Option (List BTree)
  | [] => some []
  | c::T => do
    let (p,y) ← pad u c
    guard (p ∈ path ∧ y.foldl push (seed u p) = c)
    let j := path.idxOf p
    let active := path.take (j+1)
    let r ← y.mapM (unpack z active)
    let B := (PhysBT.body z T).cols
    let ks ← next (z+1) z (active ++ [z]) B
    guard (lower j ks)
    let us ← next (z+1+B.length) u path (T.drop B.length)
    return charged j r (.mk ks Tree.empty)::us

def scan : ℕ → Reader := Nat.rec (motive := fun _ => Reader)
  (fun _ _ _ t => if t.isEmpty then some [] else none) (fun _ => scanStep)

theorem scan_step (m : ℕ) : scan (m+1) = scanStep (scan m) := rfl

variable {z u j m : ℕ} {path : List ℕ} {R T : Stack} {ts vs : List BTree}

theorem Reads.run (a : Reads z u path R ts) (b : R.length ≤ m) : scan m z u path R = some ts := by
  induction a generalizing m with
  | nil => cases m <;> rfl
  | @node z u p j path c y T B S r ks us pad' mem idx norm pay body tail _ low _ down rest =>
    subst j;subst T
    cases m with
    | zero => simp at b
    | succ m =>
      simp only [List.length_cons,List.length_append] at b
      rw [scan_step,scanStep]
      simp only [pad_spec.mpr pad',Option.bind_eq_bind,Option.bind_some,guard,mem,stack_eval norm,
        and_self,if_true,pay,←body,down (m:=m) (by omega),low,List.drop_left,
        rest (m:=m) (by omega),Option.pure_def]

theorem Reads.unique (a : Reads z u path R ts) (b : Reads z u path R vs) : ts = vs :=
  Option.some.inj ((a.run le_rfl).symm.trans (b.run le_rfl))

theorem scan_sound (a : scan m z u path R = some ts) : Reads z u path R ts := by
  induction m generalizing z u path R ts with
  | zero =>
    cases R with
    | nil => cases a;exact .nil
    | cons => contradiction
  | succ m ih =>
    rw [scan_step] at a
    cases R with
    | nil => cases a;exact .nil
    | cons c T =>
      rw [scanStep] at a
      simp only [Option.bind_eq_bind,guarded,Option.bind_eq_some_iff,Option.pure_def,
        Option.some.injEq] at a
      obtain ⟨⟨p,y⟩,g,_,⟨mem,norm⟩,r,pay,ks,down,_,lo,us,rest,rfl⟩ := a
      refine .node (pad_spec.mp g) mem rfl (stack_iff.mpr norm) pay rfl ?_ (ih down) lo (ih rest)
      have e := List.takeWhile_append_dropWhile (l:=T) (p:=PhysBT.below z)
      exact (congrArg (fun t => (PhysBT.body z T).cols ++ t.drop (PhysBT.body z T).cols.length)
        e.symm |>.trans (by rw [show (PhysBT.body z T).cols = T.takeWhile (PhysBT.below z) by rfl,
          List.drop_left,e])).symm

theorem Reads.write (a : Reads z u path R ts) : Writes z u path ts R := by
  induction a with
  | nil => exact .nil
  | @node z u p j path c y T B S r ks us _ mem idx norm pay _ tail _ low _ down rest =>
    have len : j < path.length := idx ▸ List.idxOf_lt_length_iff.mpr mem
    have cut := List.takeWhile_append_dropWhile (l:=ks) (p:=high j)
    rw [←cut] at down
    obtain ⟨H,L,rfl,h,l⟩ := down.split
    subst T
    have lo : ∀ t ∈ ks.dropWhile (high j), grade t ≤ 2*j+1 := by
      intro t m
      have a := List.all_eq_true.mp low t m
      simpa [high] using a
    exact .node (by rw [idx];exact List.getElem?_idxOf mem) (fees_back pay) norm h
      (l.shorten (by simp;omega) lo) rest

end R5ZSelfPacketBT
