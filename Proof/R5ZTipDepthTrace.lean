import R5ZTipStructBridge

/-! 只用来源森林和实际压名结果列出调用。失败时允许保守多列后继。 -/
namespace R5ZTipDepth
open R5ZTipStruct
set_option maxHeartbeats 1600000
variable {X Y A B : Type}

structure Scan (X : Type) where
  tip : Tip X → List X
  tree : Tree X → List X
  packet : Packet X → List X

def next (a : Codec X) (m : ℕ) (s : Scan X) : Scan X where
  tip
    | .dual => []
    | .odd _ c h => c.flatMap (fun p => s.packet p.2) ++ h.flatMap s.tree
    | .even k x w => match a.compressTip m k x w with
      | none => []
      | some (h,atoms) => atoms.flatMap s.tip ++ [h]
  tree | .mk t l => s.tip t ++ s.packet l
  packet | .mk kids _ => kids.flatMap s.tree

def scan (a : Codec X) (m : ℕ) : ℕ → Scan X :=
  Nat.rec (motive := fun _ => Scan X) ⟨fun _ => [],fun _ => [],fun _ => []⟩
    (fun _ => next a m)

def Agree (f g : X → Option Y) (l : List X) := ∀ x ∈ l, f x = g x

structure Exact (f g : X → Option Y) (l : List X) (r t : Out X Y A) : Prop where
  same : Agree f g l → r = t
  log : ∀ u y, r = some (u,y) → u.map Prod.fst = l ∧ ∀ p ∈ u, f p.1 = some p.2

variable {f g : X → Option Y} {l k : List X} {r s : Out X Y A}

theorem Exact.batch {u v : A → Out X Y B} {h : A → List X}
    (e : ∀ x, Exact f g (h x) (u x) (v x)) (xs : List A) :
    Exact f g (xs.flatMap h) (batch u xs) (batch v xs) := by
  constructor
  · intro a
    have j : R5Z.Joint.Program.gather u xs = R5Z.Joint.Program.gather v xs := by
      induction xs with
      | nil => rfl
      | cons x xs ih =>
        simp only [Agree,List.flatMap_cons,List.forall_mem_append] at a
        simp only [R5Z.Joint.Program.gather,List.foldr_cons] at ih ⊢
        rw [(e x).same a.1,ih a.2]
    rw [R5ZTipStruct.batch,R5ZTipStruct.batch,j]
  · intro z y b
    induction xs generalizing z y with
    | nil => rw [batch_nil] at b; cases b; simp
    | cons x xs ih =>
      obtain ⟨p,q,_,_,i,j,rfl,rfl⟩ := unbatch b
      obtain ⟨a,c⟩ := (e x).log _ _ i
      obtain ⟨d,w⟩ := ih _ _ j
      exact ⟨by rw [List.map_append,a,d,List.flatMap_cons],List.forall_mem_append.mpr ⟨c,w⟩⟩

theorem Exact.map (e : Exact f g l r s) (j : A → B) :
    Exact f g l (r.map fun p => (p.1,j p.2)) (s.map fun p => (p.1,j p.2)) := by
  refine ⟨fun a => by rw [e.same a],?_⟩
  intro u y t
  obtain ⟨⟨v,x⟩,a,b⟩ := Option.map_eq_some_iff.mp t
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj b
  exact e.log _ _ a

theorem Exact.seq {u v : A → Out X Y B} (e : Exact f g l r s)
    (i : ∀ x, Exact f g k (u x) (v x)) :
    Exact f g (l ++ k) (seq r u) (seq s v) := by
  constructor
  · intro a
    rw [Agree,List.forall_mem_append] at a
    rw [R5ZTipStruct.seq,R5ZTipStruct.seq,e.same a.1]
    cases s with
    | none => rfl
    | some x => rw [Option.bind_some,Option.bind_some,(i _).same a.2]
  intro z y t
  obtain ⟨⟨p,x⟩,b,d⟩ := Option.bind_eq_some_iff.mp t
  obtain ⟨⟨q,w⟩,a,c⟩ := Option.map_eq_some_iff.mp d
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj c
  obtain ⟨j,h⟩ := e.log _ _ b
  obtain ⟨j',h'⟩ := (i x).log _ _ a
  exact ⟨by rw [List.map_append,j,j'],List.forall_mem_append.mpr ⟨h,h'⟩⟩

structure Follows (f g : X → Option Y) (t : Scan X) (s u : Stage X Y) : Prop where
  tip : ∀ x, Exact f g (t.tip x) (s.convertTip x) (u.convertTip x)
  tree : ∀ x, Exact f g (t.tree x) (s.cross x) (u.cross x)
  packet : ∀ x, Exact f g (t.packet x) (s.change x) (u.change x)

theorem follows (a : Codec X) (b : Codec Y) (small f g : X → Option Y) (m n : ℕ) :
    Follows f g (scan a m n) (stage a b ⟨small,f⟩ m n) (stage a b ⟨small,g⟩ m n) := by
  induction n with
  | zero => constructor <;> intro x <;> exact ⟨fun _ => rfl,fun _ _ e => nomatch e⟩
  | succ n ih =>
    let s := stage a b ⟨small,f⟩ m n
    let u := stage a b ⟨small,g⟩ m n
    let t := scan a m n
    constructor
    · rintro (_|⟨j,c,h⟩|⟨k,x,w⟩)
      · exact ⟨fun _ => rfl,fun _ _ e => by cases e; exact ⟨rfl,by simp⟩⟩
      · have price (p : ℕ × Packet X) : Exact f g (t.packet p.2) (s.price p) (u.price p) :=
          (ih.packet p.2).map (Prod.mk p.1)
        exact (Exact.batch price c).seq fun d => (Exact.batch ih.tree h).map (Tip.odd j d)
      · change Exact f g ((next a m t).tip (.even k x w))
          (tipStep a b ⟨small,f⟩ m s (.even k x w)) (tipStep a b ⟨small,g⟩ m u (.even k x w))
        cases e : a.compressTip m k x w with
        | none => simp only [next,tipStep,e,Option.bind_none];exact ⟨fun _ => rfl,fun _ _ z => nomatch z⟩
        | some p =>
          obtain ⟨h,atoms⟩ := p
          simp only [next,tipStep,e,Option.bind_some]
          apply (Exact.batch ih.tip atoms).seq
          intro names
          constructor
          · intro l; rw [l h List.mem_cons_self]
          intro log y z
          obtain ⟨v,i,q⟩ := Option.bind_eq_some_iff.mp z
          obtain ⟨_,_,j⟩ := Option.map_eq_some_iff.mp q
          obtain ⟨rfl,rfl⟩ := Prod.mk.inj j
          exact ⟨rfl,List.forall_mem_singleton.mpr i⟩
    · rintro ⟨x,l⟩
      exact (ih.tip x).seq fun d => (ih.packet l).map (Tree.mk d)
    · rintro ⟨xs,x⟩
      change Exact f g (xs.flatMap t.tree) (changeStep ⟨small,f⟩ s (.mk xs x))
        (changeStep ⟨small,g⟩ u (.mk xs x))
      rw [← List.append_nil (xs.flatMap t.tree),changeStep,changeStep]
      apply (Exact.batch ih.tree xs).seq
      intro d
      refine ⟨fun _ => rfl,?_⟩
      intro z y h
      obtain ⟨_,_,i⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj i
      exact ⟨rfl,by simp⟩

theorem trace (a : Codec X) (b : Codec Y) (small f g : X → Option Y) (m n : ℕ)
    (l : List (Tree X)) :
    Exact f g (l.flatMap (scan a m n).tree) (forest a b ⟨small,f⟩ m n l)
      (forest a b ⟨small,g⟩ m n l) := Exact.batch (follows a b small f g m n).tree l
end R5ZTipDepth
