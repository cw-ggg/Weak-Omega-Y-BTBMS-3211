import R5ZTipOrderY

namespace R5ZTipOrder
open R5ZTipStruct (Tip Tree Packet collect)
open R5ZTipCompress
open R5Z.Cantor (Named)
open R5Z.Cantor.Named (Before Ordered Next)
variable {X : Type} [LinearOrder X] [SizeOf X] {S : Side X} {pool : List (Tip X)}
  {p q a b : Packet X} {t u : Tip X} {s z : Named ℕ X}

open R5ZTipStruct (Tip Tree Packet) in
noncomputable def key (S : Side X) (pool : List (Tip X)) := rank (less S) pool

def Covered (pool : List (Tip X)) (p : Packet X) := p.walk (fun h => [h]) (fun _ => []) ⊆ pool

omit [LinearOrder X] [SizeOf X] in
theorem covered_push : Covered pool (push t a b) ↔ t ∈ pool ∧ Covered pool a ∧ Covered pool b := by
  simp only [Covered,walk_push,List.singleton_append,List.cons_subset,List.append_subset]

theorem key_same (k : Sound S) (d : All (Valid S).tip pool) (i : t ∈ pool) (j : u ∈ pool) :
    Same (tips S) (· < ·) t u (key S pool t) (key S pool u) := by
  have o := localOrder k d
  exact ⟨(lt_iff S).symm.trans (o.lt i j).symm,⟨fun e => congrArg _ e,o.sep (List.Subset.refl _) _ i _ j⟩⟩

omit [LinearOrder X] [SizeOf X] in
theorem push_eq {h j : Tip X} {v w : Packet X} :
    push h a b = push j v w ↔ h = j ∧ a = v ∧ b = w := by
  cases b;cases w;simp [push,and_assoc]

theorem push_lt {h j : Tip X} {v w : Packet X} :
    packets S (push h a b) (push j v w) ↔
      First (tips S) (packets S) h j a v ∨ (h = j ∧ a = v) ∧ packets S b w := by
  cases b;cases w
  simp only [push,packet_eq,forestLT,First,lex_cons,tree_eq,List.cons.injEq,Tree.mk.injEq]
  tauto

omit [SizeOf X] in
theorem node_lt {h j : ℕ} {l m : Named ℕ X} :
    Before (.node h s l) (.node j z m) ↔
      First (· < ·) Before h j s z ∨ (h = j ∧ s = z) ∧ Before l m := by
  constructor
  · intro e;cases e with
    | head f => exact .inl (.inl f)
    | kids f => exact .inl (.inr ⟨rfl,f⟩)
    | rest f => exact .inr ⟨⟨rfl,rfl⟩,f⟩
  rintro ((e|⟨rfl,e⟩)|⟨⟨rfl,rfl⟩,e⟩)
  · exact .head e
  · exact .kids e
  exact .rest e

theorem shape_same (k : Sound S) (d : All (Valid S).tip pool)
    (f : Shape (key S pool) p s) (g : Shape (key S pool) q z)
    (i : Covered pool p) (j : Covered pool q) : Same (packets S) Before p q s z := by
  induction f generalizing q z with
  | tail x =>
    cases g with
    | tail y =>
      simp [Same,packet_eq,First,forestLT]
      exact ⟨Before.low,fun e => by cases e;assumption⟩
    | @node t a b s u =>
      cases b
      exact ⟨iff_of_true ((packet_eq S).mpr (.inl .nil)) .enter,by simp [push]⟩
  | @node t a b s u _ _ l r =>
    cases g with
    | tail y =>
      cases b
      exact ⟨iff_of_false (by simp [push,packet_eq,First,forestLT]) (by intro e;cases e),by simp [push]⟩
    | node h f g =>
      rw [covered_push] at i j
      have v := (key_same k d i.1 j.1).pair (l f i.2.1 j.2.1)
      have w := r g i.2.2 j.2.2
      simp only [Same,push_lt,node_lt,v.1,v.2,w.1,push_eq,Named.node.injEq,w.2]
      rw [← and_assoc,v.2,and_assoc]
      simp

/-- 同胞允许相等。只对压入字典的低片检查子头上界。 -/
def Desc (S : Side X) (l : List (Tree X)) := l.Pairwise (fun a b => trees S b a ∨ b = a)

def Top (S : Side X) (t : Tip X) : Packet X → Prop
  | .mk l _ => ∀ u v, Tree.mk u v ∈ l → tips S u t ∨ u = t

inductive Low (S : Side X) : Packet X → Prop where
  | mk {l x} (siblings : Desc S l)
      (kids : ∀ t v, Tree.mk t v ∈ l → Low S v)
      (cap : ∀ t v, Tree.mk t v ∈ l → Top S t v) : Low S (.mk l x)

theorem low_push (l : Low S (push t a b)) : Low S a ∧ Low S b ∧ Top S t a ∧
    ∀ u v w, b = push u v w → trees S (.mk u v) (.mk t a) ∨ Tree.mk u v = .mk t a := by
  cases b with
  | mk xs x =>
    cases l with
    | mk o h j =>
      obtain ⟨e,f⟩ := List.pairwise_cons.mp o
      refine ⟨h _ _ (.head _),.mk f (fun _ _ m => h _ _ (.tail _ m)) (fun _ _ m => j _ _ (.tail _ m)),
        j _ _ (.head _),?_⟩
      rintro u v ⟨_,_⟩ eq
      cases eq;exact e _ (.head _)

theorem cap (k : Sound S) (d : All (Valid S).tip pool) (h : Shape (key S pool) a s)
    (i : Covered pool a) (l : Low S a) (c : Top S t a) (m : t ∈ pool) :
    ∀ z ∈ s.heads, z ≤ key S pool t := by
  induction h generalizing t with
  | tail => simp [Named.heads]
  | @node u a b s r _ _ f g =>
    rw [covered_push] at i
    obtain ⟨a₁,b₁,c₁,_⟩ := low_push l
    have j : (tips S u t ∨ u = t) ∧ Top S t b := by
      cases b;exact ⟨c _ _ (.head _),fun _ _ z => c _ _ (.tail _ z)⟩
    have v : key S pool u ≤ key S pool t := j.1.elim
      (fun z => ((key_same k d i.1 m).1.mp z).le) (fun z => le_of_eq (congrArg _ z))
    change ∀ z ∈ key S pool u :: (s.heads ++ r.heads), _
    exact List.forall_mem_cons.mpr ⟨v,List.forall_mem_append.mpr
      ⟨fun _ z => (f i.2.1 a₁ c₁ i.1 _ z).trans v,g i.2.2 b₁ j.2 m⟩⟩

theorem ordered (k : Sound S) (d : All (Valid S).tip pool) (h : Shape (key S pool) p s)
    (i : Covered pool p) (l : Low S p) : Ordered s := by
  induction h with
  | tail => exact .tail _
  | @node t a b s r h g f j =>
    rw [covered_push] at i
    obtain ⟨a₁,b₁,c₁,q⟩ := low_push l
    refine .node (f i.2.1 a₁) (j i.2.2 b₁) (cap k d h i.2.1 a₁ c₁ i.1) ?_
    cases g with
    | tail => trivial
    | node u v w =>
      rw [covered_push] at i
      have e := key_same k d i.2.2.1 i.1
      have g := shape_same k d v h i.2.2.2.1 i.2.1
      specialize q _ _ _ rfl
      rw [tree_eq,Tree.mk.injEq] at q
      exact q.elim (fun z => z.elim (fun r => .inl (e.1.mp r))
        (fun r => .inr ⟨e.2.mp r.1,.inr (g.1.mp r.2)⟩))
        (fun r => .inr ⟨e.2.mp r.1,.inl (g.2.mp r.2)⟩)
end R5ZTipOrder
