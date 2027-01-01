import R5ZTipOrderShape

namespace R5ZTipOrder
open R5ZTipStruct (Tip Packet Grade Packed collect tails)
open R5ZTipCompress
open R5Z.Cantor
open R5ZTipTails (Tail)
variable {X : Type} [LinearOrder X] [SizeOf X] {S : Side X} {pool : List (Tip X)}
  {C : Codec X} {N : Names X} {n m : ℕ} {zero body : X} {w : List (Packet X)}

/-- 仅含原生片上的约束。 -/
structure Source (S : Side X) (C : Codec X) (N : Names X) (pool : List (Tip X))
    (zero : X) (n m : ℕ) (w : List (Packet X)) : Prop where
  budget : sizeOf w < n
  covers : collect w ⊆ pool
  low : All (Low S) w
  small : ∀ p ∈ w, ∀ x ∈ p.walk (fun _ => []) (fun y => [y]), Tail N x
  old : ∀ i ∈ tails (fun x => indices C [x]) w, i < m
  live : Packet.mk [] zero ∉ w

omit [LinearOrder X] [SizeOf X] in
theorem plain_values {p : Packet X} {t : Named ℕ X} {f : Tip X → ℕ} (h : Shape f p t) :
    p.walk (fun _ => []) (fun y => [y]) = t.values := by
  induction h with
  | tail => simp [Packet.walk,Named.values]
  | node _ _ _ l r => rw [walk_push,List.nil_append,l,r];rfl

theorem input (k : Sound S) (d : All (Valid S).tip pool) (c : C.Ready N)
    (a : Source S C N pool zero n m w) : ∃ ts, Input C N (key S pool) n m zero w ts := by
  obtain ⟨ts,_,h,b⟩ := flatten_total (key S pool) a.budget
  have sm : All (Tail N) (ts.flatMap Named.values) := by
    intro x i
    obtain ⟨t,j,g⟩ := List.mem_flatMap.mp i
    obtain ⟨p,u,e⟩ := Table.memberRight h j
    exact a.small p u x (by rw [plain_values e];exact g)
  have v : Codec.Native N (ts.flatMap Named.values) := by
    intro x i;obtain ⟨y,g,_⟩ := sm x i;exact ⟨y,g⟩
  have f : ∀ x ∈ ts.flatMap Named.values, N.score x < Small.limit := by
    intro x i;obtain ⟨y,rfl,l⟩ := sm x i; rwa [N.read]
  refine ⟨ts,h,⟨⟨b,v⟩,?_⟩,bound_from_tails c.toCorrect h v f a.old,?_,(localOrder k d).sep a.covers⟩
  · intro t j
    obtain ⟨p,u,e⟩ := Table.memberRight h j
    exact ordered k d e (fun _ i => a.covers (List.mem_flatMap.mpr ⟨_,u,i⟩)) (a.low _ u)
  intro j
  obtain ⟨p,u,e⟩ := Table.memberRight h j
  cases e;exact a.live u

structure Native (S : Side X) (C : Codec X) (N : Names X) (zero : X) [LinearOrder X] : Prop where
  sound : Sound S
  ready : C.Ready N
  raw : Named.RawOrder N
  positive : ∀ x, (∃ y : N.point, N.raw y = x) → x ≠ zero → S.pos x
  empty : ∀ m (hs : List ℕ), Named.demoteOne C (book C m hs) zero = some (.tail zero)

theorem nativeY : Native Y.weak Codec.words R5Z.Cantor.Y [] :=
  ⟨Y.weak_sound,Codec.word_ready,Named.words_order,fun _ p h => ⟨p,h⟩,fun _ _ => rfl⟩

theorem nativeBT : Native ordinary Codec.forests R5Z.Cantor.B .empty := by
  refine ⟨ordinary_sound,Codec.forest_ready,Named.forests_order,?_,fun _ _ => rfl⟩
  rintro _ ⟨y,rfl⟩ h; exact R5ZZoneBTRun.native_pos y h

/-- 按同一张高名表解释整片。`f` 只在实际出现的片上使用。 -/
def Actual (S : Side X) (C : Codec X) (N : Names X) (pool : List (Tip X))
    (m : ℕ) (hs : List ℕ) (p : Packet X) (x : X) :=
  ∃ t, Shape (key S pool) p t ∧ Link C N m hs t x

structure Painted (S : Side X) (C : Codec X) (N : Names X) (pool : List (Tip X))
    (m : ℕ) (hs : List ℕ) (body : X) (w : List (Packet X)) (h : X) : Prop where
  valid : S.valid h
  frame : S.F.body h = body
  back : S.F.install body (S.F.values h) = some h
  cover : collect w ⊆ pool
  live : All S.pos (S.F.values h)
  actual : List.Forall₂ (Actual S C N pool m hs) w (S.F.values h)

variable {hs : List ℕ} {h : X} {ts : List (Named ℕ X)}

theorem join {xs : List X} (s : List.Forall₂ (Shape (key S pool)) w ts)
    (e : List.Forall₂ (Link C N m hs) ts xs) : List.Forall₂ (Actual S C N pool m hs) w xs := by
  induction s generalizing xs with
  | nil => cases e;exact .nil
  | cons h _ ih => cases e with | cons k v => exact .cons ⟨_,h,k⟩ (ih v)

theorem paint (k : Native S C N zero) (d : All (Valid S).tip pool)
    (a : Source S C N pool zero n m w) (b : Fits S body w.length)
    (o : hs.Pairwise (· < ·)) (s : (collect w).map (key S pool) ⊆ hs) :
    ∃ h, Painted S C N pool m hs body w h ∧
      Codec.Native N (S.F.values h) ∧ (∀ x ∈ S.F.values h, N.score x < Small.limit) ∧
      zero ∉ S.F.values h ∧ ∃ ts, Input C N (key S pool) n m zero w ts ∧
      List.Forall₂ (Link C N m hs) ts (S.F.values h) := by
  obtain ⟨ts,i⟩ := input k.sound d k.ready a
  rw [(shape_data i.shape).1] at s
  obtain ⟨xs,e,v,r⟩ := links_out k.ready k.raw o s i.bound i.data
  have live : zero ∉ xs := by
    intro u
    obtain ⟨t,g,f⟩ := Table.memberLeft (Table.map_iff.mp (run_links k.ready o e i.data.depth).2) u
    rw [k.empty] at f
    exact i.live (Option.some.inj f.symm ▸ g)
  have l : All S.pos xs := fun x j => k.positive _ (v _ j) (fun g => live (g ▸ j))
  obtain ⟨h,g,j,y,z⟩ := k.sound.mount (xs:=xs) (by rw [← e.length_eq,← i.shape.length_eq];exact b) l
  refine ⟨h,⟨j,y,by rw [z];exact g,a.covers,by rw [z];exact l,by rw [z];exact join i.shape e⟩,?_⟩
  rw [z];exact ⟨v,r,live,ts,i,e⟩

theorem pack (k : Native S C N zero) (d : All (Valid S).tip pool)
    (a : Source S C N pool zero n m w) (b : Fits S body w.length) (j : Grade) :
    ∃ h atoms, Packed (codec C S.F (key S pool) n) m j body w h atoms ∧
      atoms.Pairwise (tips S) ∧ Painted S C N pool m (atoms.map (key S pool)) body w h ∧
      Codec.Native N (S.F.values h) ∧ (∀ x ∈ S.F.values h, N.score x < Small.limit) ∧
      zero ∉ S.F.values h := by
  have l := localOrder k.sound d
  obtain ⟨atoms,_,o,_,c⟩ := l.atoms a.covers
  have u : (atoms.map (key S pool)).Pairwise (· < ·) := List.pairwise_map.mpr
    ((l.order (l:=atoms) (fun t e => a.covers ((c t).mp e))).mpr o)
  obtain ⟨h,p,v,r,g,ts,i,e⟩ := paint k d a b u (List.map_subset _ (fun t z => (c t).mpr z))
  exact ⟨h,atoms,packed k.ready S.F j u c i.shape i.data.depth e p.back p.frame rfl,
    o.imp (fun z => (lt_iff S).mp z),p,v,r,g⟩
end R5ZTipOrder
