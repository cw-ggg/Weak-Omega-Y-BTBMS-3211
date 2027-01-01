import R5ZSelfPacketBTFees
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace R5ZSelfPacketBT
open BTBMS R5Z R5Z.HistStart.Bare
open R5Z.PhysBT (forest Stack)
open R5ZStableInflate (BPacket BTree Charges)
open R5ZStableScanY (plain one charged grade)
open R5ZFullTowerPacket (unpack pack push StackRun stack_eval)
open R5ZStableCrownBT (Pad Prune)

abbrev seed (u p : ℕ) : Column := [(u,Tree.empty),(p,Tree.empty)]

/-- 高段、低片与同胞三处，分别装回三份不同的祖先栈。 -/
inductive Writes : ℕ → ℕ → List ℕ → List BTree → Stack → Prop where
  | nil {z u path} : Writes z u path [] []
  | node {z u p j : ℕ} {path : List ℕ} {c : Column} {H L S : Stack} {r : Charges} {raw : Column} {hs ls us : List BTree} :
      path[j]? = some p → r.mapM (pack z (path.take (j+1))) = some raw →
      StackRun (seed u p) raw c →
      Writes (z+1) z (path.take (j+1) ++ [z]) hs H →
      Writes (z+1+H.length) z (path.take (j+1)) ls L →
      Writes (z+1+(H ++ L).length) u path us S →
      Writes z u path (.mk (.odd j r hs) (.mk ls Tree.empty)::us) (c::((H ++ L) ++ S))

abbrev Writer := ℕ → ℕ → List ℕ → List BTree → Option Stack

def putStep (next : Writer) (m z u : ℕ) (path : List ℕ) : List BTree → Option Stack
  | [] => some []
  | .mk (.odd j r hs) (.mk ls v)::us => do
    guard (v = Tree.empty)
    let p ← path[j]?
    let active := path.take (j+1)
    let raw ← r.mapM (pack z active)
    let c := raw.foldl push (seed u p)
    let H ← next (z+1) z (active ++ [z]) hs
    let L ← next (z+1+H.length) z active ls
    let S ← next (z+1+(H ++ L).length) u path us
    guard (((H ++ L) ++ S).length ≤ m)
    return c::((H ++ L) ++ S)
  | _ => none

def put : ℕ → Writer :=
  Nat.rec (motive := fun _ => Writer) (fun _ _ _ ts => if ts.isEmpty then some [] else none)
    (fun m next => putStep next m)

theorem put_step (m : ℕ) : put (m+1) = putStep (put m) m := rfl

variable {z u j m : ℕ} {path extra : List ℕ} {R T : Stack} {ts hs ls : List BTree}

theorem Writes.run (a : Writes z u path ts R) (b : R.length ≤ m) : put m z u path ts = some R := by
  induction a generalizing m with
  | nil => cases m <;> rfl
  | node get pay stack _ _ _ hi lo rest =>
    cases m with
    | zero => simp at b
    | succ m =>
      have h := Nat.le_of_succ_le_succ b
      simp only [List.length_cons,List.length_append] at b
      rw [put_step,putStep]
      simp only [guard,if_true,get,pay,stack_eval stack,Option.bind_eq_bind,Option.bind_some,
        hi (m:=m) (by omega),lo (m:=m) (by omega),rest (m:=m) (by omega),h,Option.pure_def]

theorem Writes.unique (a : Writes z u path ts R) (b : Writes z u path ts T) : R = T :=
  Option.some.inj ((a.run (Nat.le_max_left _ _)).symm.trans (b.run (Nat.le_max_right _ _)))

theorem guarded {P : Prop} [Decidable P] {w : Unit} :
    ((guard P : Option Unit) = some w) ↔ P := by
  cases w; by_cases h : P <;> simp [guard,h]

theorem put_sound (a : put m z u path ts = some R) : Writes z u path ts R ∧ R.length ≤ m := by
  induction m generalizing z u path ts R with
  | zero =>
    cases ts with
    | nil => cases a;exact ⟨.nil,le_rfl⟩
    | cons => contradiction
  | succ m ih =>
    rw [put_step] at a
    cases ts with
    | nil => cases a;exact ⟨.nil,Nat.zero_le _⟩
    | cons t us =>
      obtain ⟨tip,⟨ls,v⟩⟩ := t
      cases tip <;> try contradiction
      rw [putStep] at a
      simp only [Option.bind_eq_bind,guarded,Option.bind_eq_some_iff,Option.pure_def,
        Option.some.injEq] at a
      obtain ⟨_,rfl,p,get,raw,pay,H,h,L,l,S,s,_,b,rfl⟩ := a
      exact ⟨.node get pay (stack_iff.mpr rfl) (ih h).1 (ih l).1 (ih s).1,Nat.succ_le_succ b⟩

theorem Writes.split (a : Writes z u path (hs ++ ls) R) :
    ∃ H L, R = H ++ L ∧ Writes z u path hs H ∧ Writes (z+H.length) u path ls L := by
  induction hs generalizing z R with
  | nil => exact ⟨[],R,rfl,.nil,a⟩
  | cons t ts ih =>
    rw [List.cons_append] at a
    cases a with
    | @node z u p j path c H L S _ _ _ _ _ get pay eq hi lo rest =>
      obtain ⟨Y,Z,rfl,y,b⟩ := ih rest
      refine ⟨_,Z,?_,.node get pay eq hi lo y,?_⟩
      · simp
      rw [show z+(c::((H ++ L) ++ Y)).length=z+1+(H ++ L).length+Y.length by simp;omega]
      exact b

theorem Writes.shorten (a : Writes z u (path ++ extra) ts R) (len : j < path.length)
    (lo : ∀ t ∈ ts, grade t ≤ 2*j+1) : Writes z u path ts R := by
  induction ts generalizing z R with
  | nil => cases a;exact .nil
  | cons t ts ih =>
    cases a with
    | @node z _ p i _ c H L S r raw hs ls us get pay eq hi low rest =>
      have small : 2*i+1 ≤ 2*j+1 := lo _ List.mem_cons_self
      have le : i < path.length := by omega
      rw [List.getElem?_append_left le] at get
      rw [List.take_append_of_le_length le] at pay hi low
      exact .node get pay eq hi low (ih rest (fun t m => lo _ (List.mem_cons_of_mem _ m)))

end R5ZSelfPacketBT
