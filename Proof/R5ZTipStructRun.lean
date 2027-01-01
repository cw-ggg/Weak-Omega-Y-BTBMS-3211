import R5ZTipStructScan

namespace R5ZTipStruct
open R5Z.Joint.Program (gather)
variable {X Y A B : Type}

/-- 一次成功返回含完整的内头调用记录，保留重复及先后。 -/
abbrev Out (X Y A : Type) := Option (List (X × Y) × A)

def seq (a : Out X Y A) (b : A → Out X Y B) : Out X Y B :=
  a.bind fun r => (b r.2).map fun s => (r.1 ++ s.1,s.2)

def batch (f : A → Out X Y B) (l : List A) : Out X Y (List B) :=
  (gather f l).map fun xs => (xs.flatMap Prod.fst,xs.map Prod.snd)

structure Codec (X : Type) where
  leaves : X → List ℕ
  headLeaves : X → List ℕ
  compressTip : ℕ → Grade → X → List (Packet X) → Option (X × List (Tip X))
  expandTip : ℕ → Grade → X → List (Tip X) → Option (X × List (Packet X))

structure Pass (X Y : Type) where
  small : X → Option Y
  head : X → Option Y

structure Stage (X Y : Type) where
  convertTip : Tip X → Out X Y (Tip Y)
  cross : Tree X → Out X Y (Tree Y)
  change : Packet X → Out X Y (Packet Y)

def Stage.price (s : Stage X Y) (p : ℕ × Packet X) : Out X Y (ℕ × Packet Y) :=
  (s.change p.2).map fun r => (r.1,p.1,r.2)

variable (a : Codec X) (b : Codec Y) (f : Pass X Y) (m : ℕ)

def tipStep (s : Stage X Y) : Tip X → Out X Y (Tip Y)
  | .dual => some ([], .dual)
  | .odd j c h => seq (batch s.price c) fun charges =>
      (batch s.cross h).map fun r => (r.1, .odd j charges r.2)
  | .even k x w => (a.compressTip m k x w).bind fun p =>
      seq (batch s.convertTip p.2) fun names =>
        (f.head p.1).bind fun z => (b.expandTip m k z names).map fun r =>
          ([(p.1,z)], .even k r.1 r.2)

def crossStep (s : Stage X Y) : Tree X → Out X Y (Tree Y)
  | .mk t p => seq (s.convertTip t) fun u => (s.change p).map fun r => (r.1,.mk u r.2)

def changeStep (s : Stage X Y) : Packet X → Out X Y (Packet Y)
  | .mk kids v => seq (batch s.cross kids) fun ts => (f.small v).map fun y => ([],.mk ts y)

def stage : ℕ → Stage X Y :=
  Nat.rec (motive := fun _ => Stage X Y) ⟨fun _ => none,fun _ => none,fun _ => none⟩
    (fun _ s => ⟨tipStep a b f m s,crossStep s,changeStep f s⟩)

def forest (n : ℕ) := batch (stage a b f m n).cross

def resolveTrees (h : X) (n : ℕ) := forest a b f (fresh (a.headLeaves h)) n

theorem batch_nil (g : A → Out X Y B) : batch g [] = some ([],[]) := rfl

theorem batch_cons {g : A → Out X Y B} {x : A} {xs : List A} {y : B} {ys : List B}
    {u v : List (X × Y)} (h : g x = some (u,y)) (k : batch g xs = some (v,ys)) :
    batch g (x::xs) = some (u ++ v,y::ys) := by
  obtain ⟨l,e,p⟩ := Option.map_eq_some_iff.mp k
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj p
  unfold batch
  rw [show gather g (x::xs) = (g x).bind (fun z => (gather g xs).map (z :: ·)) from rfl,
    h,Option.bind_some,e]
  rfl

/-- 反读一批的首项，保留原输入与实际调用数。 -/
theorem unbatch {f : A → Out X Y B} {x : A} {xs : List A}
    {log : List (X × Y)} {ys : List B} (e : batch f (x::xs) = some (log,ys)) :
    ∃ u v y rest, f x = some (u,y) ∧ batch f xs = some (v,rest) ∧ log = u ++ v ∧ ys = y::rest := by
  obtain ⟨l,t,h⟩ := Option.map_eq_some_iff.mp e
  change (f x).bind (fun z => (R5Z.Joint.Program.gather f xs).map (z :: ·)) = _ at t
  obtain ⟨⟨u,y⟩,r,w⟩ := Option.bind_eq_some_iff.mp t
  obtain ⟨ls,b,rfl⟩ := Option.map_eq_some_iff.mp w
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
  exact ⟨u,_,y,_,r,Option.map_eq_some_iff.mpr ⟨ls,b,rfl⟩,rfl,rfl⟩

end R5ZTipStruct
