import R5ZTipStructData

namespace R5ZTipStruct
variable {X A : Type}

/-- 数据定义的 `support`、`walk` 为归纳规格。这里的预算版可直接执行。 -/
structure Scan (X : Type) where
  tip : Tip X → List ℕ
  tree : Tree X → List ℕ
  packet : Packet X → List ℕ

def scanStep (f : X → List ℕ) (s : Scan X) : Scan X where
  tip
    | .dual => []
    | .odd _ c h => c.flatMap (fun r => s.packet r.2) ++ h.flatMap s.tree
    | .even _ _ w => w.flatMap s.packet
  tree
    | .mk t l => s.tip t ++ s.packet l
  packet
    | .mk kids v => kids.flatMap s.tree ++ f v

def scan (f : X → List ℕ) : ℕ → Scan X :=
  Nat.rec (motive := fun _ => Scan X) ⟨fun _ => [],fun _ => [],fun _ => []⟩
    (fun _ s => scanStep f s)

def lowScan (get : Tip X → List A) (put : X → List A) : ℕ → Packet X → List A :=
  Nat.rec (motive := fun _ => Packet X → List A) (fun _ => [])
    (fun _ recLow p => match p with
      | .mk kids v => kids.flatMap (fun | .mk t l => get t ++ recLow l) ++ put v)

def collectAt (n : ℕ) (w : List (Packet X)) :=
  w.flatMap (lowScan (fun t => [t]) (fun _ => []) n)

def tailsAt (f : X → List ℕ) (n : ℕ) (w : List (Packet X)) :=
  w.flatMap (lowScan (fun _ => []) f n)

theorem flat_congr {l : List X} {f g : X → List A} (e : ∀ x ∈ l, f x = g x) :
    l.flatMap f = l.flatMap g := by
  rw [List.flatMap_def,List.flatMap_def,List.map_congr_left e]

variable [SizeOf X]
structure Exact (f : X → List ℕ) (n : ℕ) : Prop where
  tip : ∀ t, sizeOf t < n → (scan f n).tip t = t.support f
  tree : ∀ t, sizeOf t < n → (scan f n).tree t = t.support f
  packet : ∀ p, sizeOf p < n → (scan f n).packet p = p.support f

theorem scan_exact (f : X → List ℕ) (n : ℕ) : Exact f n := by
  induction n with
  | zero => constructor <;> intros <;> omega
  | succ n ih =>
    constructor
    · rintro (_|⟨j,c,h⟩|⟨k,x,w⟩) lt
      · rw [Tip.support]; rfl
      · rw [Tip.odd.sizeOf_spec] at lt
        rw [Tip.support,← List.flatMap_def,← List.flatMap_def]
        change c.flatMap (fun r => (scan f n).packet r.2) ++ h.flatMap (scan f n).tree = _
        congr 1
        · apply flat_congr
          rintro ⟨i,p⟩ e
          have v := List.sizeOf_lt_of_mem e
          rw [Prod.mk.sizeOf_spec] at v
          rw [chargeSupport]; exact ih.packet p (by omega)
        · exact flat_congr fun t e => ih.tree t (by have := List.sizeOf_lt_of_mem e; omega)
      · rw [Tip.even.sizeOf_spec] at lt
        rw [Tip.support,← List.flatMap_def]
        exact flat_congr (f := (scan f n).packet) fun p e => ih.packet p
          (by have := List.sizeOf_lt_of_mem e; omega)
    · rintro ⟨t,p⟩ lt
      rw [Tree.mk.sizeOf_spec] at lt
      rw [Tree.support,← ih.tip t (by omega),← ih.packet p (by omega)]; rfl
    · rintro ⟨kids,x⟩ lt
      rw [Packet.mk.sizeOf_spec] at lt
      rw [Packet.support,← List.flatMap_def]
      change kids.flatMap (scan f n).tree ++ f x = _
      rw [flat_congr (l := kids) (f := (scan f n).tree) (g := Tree.support f)
        fun t e => ih.tree t (by have := List.sizeOf_lt_of_mem e; omega)]

theorem low_exact (get : Tip X → List A) (put : X → List A) {n : ℕ} {p : Packet X}
    (lt : sizeOf p < n) : lowScan get put n p = p.walk get put := by
  induction n generalizing p with
  | zero => omega
  | succ n ih =>
    obtain ⟨kids,x⟩ := p
    rw [Packet.mk.sizeOf_spec] at lt
    rw [Packet.walk,← List.flatMap_def]
    change kids.flatMap (fun | .mk t l => get t ++ lowScan get put n l) ++ put x = _
    congr 1
    apply flat_congr
    rintro ⟨t,l⟩ e
    have v := List.sizeOf_lt_of_mem e
    rw [Tree.mk.sizeOf_spec] at v
    rw [Tree.walk]; exact congrArg (get t ++ ·) (ih (p := l) (by omega))

theorem collect_exact {w : List (Packet X)} {n : ℕ} (lt : sizeOf w < n) :
    collectAt n w = collect w :=
  flat_congr fun _ e => low_exact _ _ ((List.sizeOf_lt_of_mem e).trans lt)

theorem tails_exact (f : X → List ℕ) {w : List (Packet X)} {n : ℕ} (lt : sizeOf w < n) :
    tailsAt f n w = tails f w :=
  flat_congr fun _ e => low_exact _ _ ((List.sizeOf_lt_of_mem e).trans lt)

end R5ZTipStruct
