import R5ZFrontBookGrade

/-! 每一次实际成功的偶头调用贡献一行。子表先于父表，保留重复。 -/
set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace R5ZFrontBook
open R5ZTipOrder (Book All Valid)
open R5ZTipStruct (Tip Tree Packet Stage Out batch stage collect)
open R5ZTipRoom (pass)
open R5ZFrontTipRoom (code)
open R5ZTipCompress (demand)
variable {X Z U V : Type} [LinearOrder X] [SizeOf X] [LinearOrder Z] [SizeOf Z]
  {A : Book X} {B : Book Z} {a : Tip X → ℕ} {b : Tip Z → ℕ} {f : X → Option Z} {m n : ℕ}

structure Log (X Z : Type) where
  tip : Tip X → Items X Z
  tree : Tree X → Items X Z
  packet : Packet X → Items X Z

noncomputable def row (B : Book Z) (w : List (Packet X)) (bs : List (Tip Z))
    (z : Z) (t : List (Packet Z)) : Row X × Row Z :=
  ((collect w,sizeOf w+1),(bs,max (demand B.C (B.side.F.values z)) (sizeOf t+1)))

noncomputable def note (A : Book X) (B : Book Z) (a : Tip X → ℕ) (b : Tip Z → ℕ)
    (f : X → Option Z) (m n : ℕ) (s : Log X Z) : Log X Z where
  tip
    | .dual => []
    | .odd _ c h => c.flatMap (fun r => s.packet r.2) ++ h.flatMap s.tree
    | .even j x w => (Option.getD · []) do
        let (u,as) ← (code A a).compressTip m j x w
        let (_,bs) ← batch (stage (code A a) (code B b) (pass A B f) m n).convertTip as
        let z ← f u
        let (_,t) ← (code B b).expandTip m j z bs
        return as.flatMap s.tip ++ [row B w bs z t]
  tree | .mk t p => s.tip t ++ s.packet p
  packet | .mk l _ => l.flatMap s.tree

noncomputable def notes (A : Book X) (B : Book Z) (a : Tip X → ℕ) (b : Tip Z → ℕ)
    (f : X → Option Z) (m : ℕ) : ℕ → Log X Z
  | 0 => ⟨fun _ => [],fun _ => [],fun _ => []⟩
  | n+1 => note A B a b f m n (notes A B a b f m n)

noncomputable abbrev Ref (A : Book X) (B : Book Z) (f : X → Option Z) (m n : ℕ)
    (I : Stock A) (K : Stock B) := stage I.book.code K.book.code (pass A B f) m n
noncomputable abbrev View (A : Book X) (B : Book Z) (f : X → Option Z) (m : ℕ)
    (I : Stock A) (K : Stock B) := scope I.book (Done I.book K.book f m)

def Ready (I : Stock A) (K : Stock B) (a : Tip X → ℕ) (b : Tip Z → ℕ) (l : Items X Z) :=
  ∀ e ∈ l, Stock.Has I K e ∧ Test A a b e

theorem split {I : Stock A} {K : Stock B} {l r : Items X Z} (h : Ready I K a b (l ++ r)) :
    Ready I K a b l ∧ Ready I K a b r := List.forall_mem_append.mp h

/-- 左边的有限性和右边的可重装性先于换键检查。 -/
def Result (A : Book X) (B : Book Z) (a : Tip X → ℕ) (b : Tip Z → ℕ)
    (l : Items X Z) (v : Prop) (p : Stock A → Stock B → Prop) :=
  All (Usable A B a) l ∧ v ∧ ∀ I K, Ready I K a b l → p I K

variable {ok : X × Z → Prop} {go : U → Out X Z V} {read : U → Prop} {valid : V → Prop}
    {items : U → Items X Z} {dom : Stock A → Stock B → U → Prop}
    {run : Stock A → Stock B → U → Out X Z V}

def Records (A : Book X) (B : Book Z) (a : Tip X → ℕ) (b : Tip Z → ℕ)
    (ok : X × Z → Prop) (go : U → Out X Z V) (read : U → Prop) (valid : V → Prop)
    (items : U → Items X Z) (dom : Stock A → Stock B → U → Prop)
    (run : Stock A → Stock B → U → Out X Z V) :=
  ∀ {u log v}, read u → go u = some (log,v) → All ok log →
    Result A B a b (items u) (valid v) (fun I K => dom I K u ∧ run I K u = some (log,v))

theorem many (h : Records A B a b ok go read valid items dom run) :
    Records A B a b ok (batch go) (All read) (All valid) (List.flatMap items)
      (fun I K => All (dom I K)) (fun I K => batch (run I K)) := by
  intro xs log ys g r l
  induction xs generalizing log ys with
  | nil =>
    rw [R5ZTipStruct.batch_nil] at r
    cases r
    exact ⟨by simp [All],by simp [All],fun _ _ _ => ⟨by simp [All],rfl⟩⟩
  | cons x xs ih =>
    obtain ⟨_,_,_,_,d,e,rfl,rfl⟩ := R5ZTipStruct.unbatch r
    obtain ⟨i,j⟩ := List.forall_mem_append.mp l
    obtain ⟨u,v,s⟩ := h (g _ (.head _)) d i
    obtain ⟨w,y,t⟩ := ih (fun _ k => g _ (.tail _ k)) e j
    rw [List.flatMap_cons]
    refine ⟨List.forall_mem_append.mpr ⟨u,w⟩,List.forall_mem_cons.mpr ⟨v,y⟩,?_⟩
    intro I K r'
    obtain ⟨h₁,h₂⟩ := s I K (split r').1
    obtain ⟨k₁,k₂⟩ := t I K (split r').2
    exact ⟨List.forall_mem_cons.mpr ⟨h₁,k₁⟩,R5ZTipStruct.batch_cons h₂ k₂⟩

structure At (A : Book X) (B : Book Z) (a : Tip X → ℕ) (b : Tip Z → ℕ)
    (f : X → Option Z) (m n : ℕ) (s : Stage X Z) (t : Log X Z) : Prop where
  tip : Records A B a b (fun r => B.side.valid r.2) s.convertTip
    (ReadTip A (Local A m)) (Valid B.side).tip t.tip
    (fun I K => (View A B f m I K).tip) (fun I K => (Ref A B f m n I K).convertTip)
  tree : Records A B a b (fun r => B.side.valid r.2) s.cross
    (ReadTree A (Local A m)) (Valid B.side).tree t.tree
    (fun I K => (View A B f m I K).tree) (fun I K => (Ref A B f m n I K).cross)
  packet : Records A B a b (fun r => B.side.valid r.2) s.change
    (ReadPacket A (Local A m)) (Valid B.side).packet t.packet
    (fun I K => (View A B f m I K).packet) (fun I K => (Ref A B f m n I K).change)

theorem At.fees {s : Stage X Z} {t : Log X Z} (h : At A B a b f m n s t) :
    Records A B a b (fun r => B.side.valid r.2) s.price
      (fun r => ReadPacket A (Local A m) r.2) (fun r => (Valid B.side).packet r.2)
      (fun r => t.packet r.2) (fun I K r => (View A B f m I K).packet r.2)
      (fun I K => (Ref A B f m n I K).price) := by
  intro u log v r e g
  obtain ⟨⟨_,_⟩,eq,h'⟩ := Option.map_eq_some_iff.mp e
  cases h'
  obtain ⟨x,y,w⟩ := h.packet r eq g
  refine ⟨x,y,fun I K k => ⟨(w I K k).1,?_⟩⟩
  simp only [Stage.price,(w I K k).2,Option.map_some]
end R5ZFrontBook
