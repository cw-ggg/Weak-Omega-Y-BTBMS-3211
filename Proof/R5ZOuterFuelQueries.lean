import R5ZOuterFuelTraverse

namespace R5ZOuterFuel
open R5Z.Cantor R5Z.Cantor.Queries
variable {α β : Type}

/-- 给定块和实际支持表后，比较两次写出的结果。 -/
def Blocks (G : ℕ → BlockMap α β) (F : BlockMap α β) :=
  ∀ d, Approximates (fun n => G n d) (F d)

variable {G : ℕ → BlockMap α β} {F : BlockMap α β}

theorem Blocks.applyBlock (a : Blocks G F) (q : Queries α) (lookup : α → Option β) :
    Approximates (fun n => q.applyBlock (G n) lookup) (q.applyBlock F lookup) := by
  apply pointwise
  intro d
  exact (constant ((q.support d).mapM lookup)).bind (k := fun n => G n d) ((a d).atInput)

/-- 保持查询本身的递归深度不变，只增加每次写出可用的头预算。 -/
theorem Blocks.query (a : Blocks G F) (q : Queries α) (k : ℕ) :
    Approximates (fun n => q.run (G n) k) (q.run F k) := by
  induction k with
  | zero => exact pointwise fun _ => constant none
  | succ k ih =>
    exact pointwise fun x => (ih.mapM (q.calls x)).bind (k := fun n => G n x) ((a x).atInput)

variable [LinearOrder α]

theorem alphabet {g : ℕ → α → Option β} {f : α → Option β} (a : Approximates g f)
    (A : Face α) (B : Face β) : Blocks (fun n => A.alphabet B (g n)) (A.alphabet B f) := by
  intro d
  apply pointwise
  intro ys
  have t := (constant (A.dense d)).bind (k := g) (l := f) a.atInput
  exact t.bind (k := fun _ => B.rename (B.c.high ys)) (fun _ => constant _)

theorem Blocks.letter (a : Blocks G F) (A : Site α) (B : Site β) :
    Blocks (fun n => A.letter B (G n)) (A.letter B F) := by
  intro d
  apply pointwise
  intro ys
  let lookup := fun x => ((A.q.support d).zip ys).lookup x
  have low : Approximates (fun _ => A.c.move B.c lookup) (A.c.move B.c lookup) :=
    pointwise fun _ => constant _
  exact ((tree (a.applyBlock A.q lookup) low (A.size d)).atInput (A.tree d)).map (B.pack (A.size d))

theorem Blocks.writer (a : Blocks G F) (q : Queries α) (load : List β → β) :
    Blocks (fun n => q.writer (G n) load) (q.writer F load) := by
  intro x
  apply pointwise
  intro ys
  let lookup := fun z => ((q.calls x).zip ys).lookup z
  exact ((a.applyBlock q lookup).mapM (q.blocks x)).map load

theorem Blocks.convert (a : Blocks G F) (q : Queries α) (load : List β → β) :
    Approximates (fun n => q.convert (G n) load) (q.convert F load) :=
  pointwise fun x => ((a.writer q load).query q (q.width x + 1)).atInput x

theorem Blocks.value (a : Blocks G F) (q : Queries α) (C : Codec α) (D : Codec β)
    (load : List β → β) : Approximates (fun n => q.value C D (G n) load) (q.value C D F load) :=
  (a.convert q load).move C D

end R5ZOuterFuel
