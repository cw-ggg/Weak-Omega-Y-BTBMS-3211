import R5ZTipStructBridge
import R5ZCantorOccupancy

namespace R5ZTipCompress
open R5ZTipStruct
open R5Z.Cantor (Named)
variable {X K : Type} {key : Tip X → K} {w : List (Packet X)} {p : Packet X}
  {t : Named K X} {ts : List (Named K X)} {n : ℕ}

def push (h : Tip X) (a : Packet X) : Packet X → Packet X
  | .mk l v => .mk (.mk h a :: l) v

inductive Shape (key : Tip X → K) : Packet X → Named K X → Prop where
  | tail (x : X) : Shape key (.mk [] x) (.tail x)
  | node (h : Tip X) {a b s t} (l : Shape key a s) (r : Shape key b t) :
      Shape key (push h a b) (.node (key h) s t)

def flattenStep (key : Tip X → K) (prev : Packet X → Option (Named K X)) :
    Packet X → Option (Named K X)
  | .mk [] v => some (.tail v)
  | .mk (.mk h a :: l) v => do
    let s ← prev a
    let t ← prev (.mk l v)
    return .node (key h) s t

def flattenAt (key : Tip X → K) : ℕ → Packet X → Option (Named K X) :=
  Nat.rec (motive := fun _ => Packet X → Option (Named K X)) (fun _ => none)
    (fun _ => flattenStep key)

def rebuildStep (find : K → Option (Tip X)) (prev : Named K X → Option (Packet X)) :
    Named K X → Option (Packet X)
  | .tail v => some (.mk [] v)
  | .node i s t => do
    let h ← find i
    let a ← prev s
    let b ← prev t
    return push h a b

def rebuildAt (find : K → Option (Tip X)) : ℕ → Named K X → Option (Packet X) :=
  Nat.rec (motive := fun _ => Named K X → Option (Packet X)) (fun _ => none)
    (fun _ => rebuildStep find)

theorem walk_push {A : Type} (get : Tip X → List A) (put : X → List A)
    (h : Tip X) (a b : Packet X) : (push h a b).walk get put =
      get h ++ (a.walk get put ++ b.walk get put) := by
  cases b; simp [push,Packet.walk,Tree.walk,List.append_assoc]

theorem Shape.data (e : Shape key p t) :
    (p.walk (fun h => [h]) (fun _ => [])).map key = t.heads ∧
    ∀ f : X → List ℕ, p.walk (fun _ => []) f = t.values.flatMap f := by
  induction e with
  | tail x => simp [Packet.walk,Named.heads,Named.values]
  | node h _ _ l r =>
    constructor
    · rw [walk_push,List.singleton_append,List.map_cons,List.map_append,l.1,r.1]; rfl
    intro f
    rw [walk_push,List.nil_append,l.2,r.2,← List.flatMap_append]; rfl

theorem Shape.exec (e : Shape key p t) (b : t.height ≤ n) :
    flattenAt key n p = some t ∧ lowScan (fun h => [h]) (fun _ => []) n p =
      p.walk (fun h => [h]) (fun _ => []) := by
  induction e generalizing n with
  | tail x =>
    change 1 ≤ n at b
    cases n with
    | zero => omega
    | succ => exact ⟨rfl,by rw [Packet.walk]; rfl⟩
  | @node h a c s t _ _ l r =>
    change max s.height t.height + 1 ≤ n at b
    cases n with
    | zero => omega
    | succ n =>
      obtain ⟨ha,la⟩ := l (n:=n) (by omega)
      have hc := (r (n:=n) (by omega)).1
      have lc := (r (n:=n+1) (by omega)).2
      cases c with
      | mk kids x =>
        constructor
        · change flattenStep key (flattenAt key n) (push h a (.mk kids x)) = _
          rw [push,flattenStep,ha,hc]; rfl
        rw [walk_push,← la,← lc]
        simp [push,lowScan]

theorem Shape.back (e : Shape key p t) (b : t.height ≤ n) {find : K → Option (Tip X)}
    (g : ∀ h ∈ p.walk (fun u => [u]) (fun _ => []), find (key h) = some h) :
    rebuildAt find n t = some p := by
  induction e generalizing n with
  | tail => change 1 ≤ n at b; cases n with | zero => omega | succ => rfl
  | @node h a c s t _ _ l r =>
    change max s.height t.height + 1 ≤ n at b
    rw [walk_push,List.singleton_append,List.forall_mem_cons,List.forall_mem_append] at g
    cases n with
    | zero => omega
    | succ n =>
      change rebuildStep find (rebuildAt find n) (.node (key h) s t) = _
      rw [rebuildStep,g.1,l (n:=n) (by omega) g.2.1,r (n:=n) (by omega) g.2.2]; rfl

theorem rebuild_exists {as : List (Tip X)} (h : t.heads ⊆ as.map key) :
    ∃ p, Shape key p t ∧ p.walk (fun u => [u]) (fun _ => []) ⊆ as := by
  induction t with
  | tail x => exact ⟨_,.tail x,by simp [Packet.walk]⟩
  | node i s t l r =>
    change i :: (s.heads ++ t.heads) ⊆ _ at h
    rw [List.cons_subset,List.append_subset] at h
    obtain ⟨a,m,rfl⟩ := List.mem_map.mp h.1
    obtain ⟨_,x,u⟩ := l h.2.1
    obtain ⟨_,y,v⟩ := r h.2.2
    exact ⟨_,.node a x y,by rw [walk_push,List.singleton_append,List.cons_subset,List.append_subset]; exact ⟨m,u,v⟩⟩

end R5ZTipCompress
