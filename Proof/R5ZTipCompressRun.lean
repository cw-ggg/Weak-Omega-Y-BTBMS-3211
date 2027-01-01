import R5ZTipCompressLayer

namespace R5ZTipCompress
open R5Z.Cantor R5Z.Cantor.Named
open R5ZTipStruct (Grade Tip Packet Packed collect collectAt tails)
variable {X K : Type} [LinearOrder X] [LinearOrder K]
  {C : Codec X} {N : Names X} {m n : ℕ} {hs : List K} {t : Named K X} {x : X}
  {ts : List (Named K X)} {xs : List X} {key : Tip X → K} {as : List (Tip X)}
  {w : List (Packet X)}

structure Frame (X : Type) where
  body : X → X
  values : X → List X
  install : X → List X → Option X

def compressTip (C : Codec X) (F : Frame X) (key : Tip X → K) (n m : ℕ) (_ : Grade)
    (body : X) (w : List (Packet X)) : Option (X × List (Tip X)) := do
  let as ← alphabet key (collectAt n w)
  let ts ← w.mapM (flattenAt key n)
  let us ← ts.mapM (assign C (book C m (as.map key)) n)
  let xs ← C.writeLayers m (fuel C n ts) us
  let h ← F.install body xs
  return (h,as)

def expandTip (C : Codec X) (F : Frame X) (key : Tip X → K) (n m : ℕ) (_ : Grade)
    (h : X) (as : List (Tip X)) : Option (X × List (Packet X)) := do
  let ts ← demote C (book C m (as.map key)) (F.values h)
  let w ← ts.mapM (rebuildAt (fetch key as) n)
  return (F.body h,w)

def codec (C : Codec X) (F : Frame X) (key : Tip X → K) (n : ℕ) : R5ZTipStruct.Codec X where
  leaves x := indices C [x]
  headLeaves h := indices C (F.values h)
  compressTip := compressTip C F key n
  expandTip := expandTip C F key n

omit [LinearOrder K] in
theorem indices_mem (j : ℕ) : j ∈ indices C xs ↔ ∃ x ∈ xs, j ∈ indices C [x] := by
  simp only [indices,List.mem_filterMap,Codec.directory,Table.inside,List.mem_map]
  simp only [List.mem_singleton,exists_eq_left]
  constructor
  · rintro ⟨y,⟨a,⟨z,b,rfl⟩,k⟩,d⟩; exact ⟨z,b,y,⟨_,rfl,k⟩,d⟩
  rintro ⟨z,b,y,⟨a,rfl,k⟩,d⟩; exact ⟨y,⟨_,⟨z,b,rfl⟩,k⟩,d⟩

theorem run_links (p : C.Ready N) (o : hs.Pairwise (· < ·))
    (e : List.Forall₂ (Link C N m hs) ts xs) (b : ∀ t ∈ ts, t.height ≤ n) :
    (ts.mapM (assign C (book C m hs) n)).bind (C.writeLayers m (fuel C n ts)) = some xs ∧
      demote C (book C m hs) xs = some ts := by
  let f := assign C (book C m hs) n
  have g : ∀ t ∈ ts, ∀ x, Link C N m hs t x →
      (f t).bind (C.writeLayer m (fuel C n ts)) = some x ∧
      demoteOne C (book C m hs) x = some t := by
    rintro t a x ⟨u,h,v,r⟩
    have k : R5Z.ChargeLabel.budget u ≤ fuel C n ts := by
      unfold fuel; rw [low_eq b]
      refine le_trans ?_ (Nat.add_le_add_right (b t a) _)
      apply h.1.bound p.toCorrect (old_valid p _ _) h.2
      intro z d
      exact fold_bound _ (List.mem_map_of_mem (f:=fun x => (C.read x).budget)
        (List.mem_flatMap.mpr ⟨_,a,d⟩))
    have w := r _ k
    refine ⟨by unfold f; rw [h.1.exec (b _ a),Option.bind_some,w],?_⟩
    rw [← old_len C m hs] at v w
    exact recover p.toCorrect h v (old_valid p _ _) o k w
  obtain ⟨l,d⟩ := List.forall₂_iff_get.mp e
  unfold Codec.writeLayers
  rw [Table.map_bind]
  constructor
  · exact Table.map_iff.mpr (List.forall₂_iff_get.mpr ⟨l,fun i a b' =>
      (g _ (List.getElem_mem a) _ (d i a b')).1⟩)
  exact Table.map_iff.mpr (List.forall₂_iff_get.mpr ⟨l.symm,fun i a b' =>
    (g _ (List.getElem_mem b') _ (d i b' a)).2⟩)

theorem links_low (p : C.Ready N) (o : hs.Pairwise (· < ·))
    (e : List.Forall₂ (Link C N m hs) ts xs) (j : ℕ) :
    j ∈ (ts.flatMap Named.values).flatMap (fun z => indices C [z]) ↔
      j < m ∧ j ∈ indices C xs := by
  rw [indices_mem (xs:=xs),List.mem_flatMap]
  constructor
  · rintro ⟨z,h,b⟩
    obtain ⟨t,a,k⟩ := List.mem_flatMap.mp h
    obtain ⟨x,q,r⟩ := Table.memberLeft e a
    have l : j < m := by
      obtain ⟨_,g,_⟩ := r
      obtain ⟨y,u,v⟩ := List.mem_filterMap.mp b
      have d : y ∈ leaves (C.read z).term := by simpa [Codec.directory,Table.inside] using u
      obtain ⟨i,c,rfl⟩ := assigned_bound g.1 z k _ d
      rw [p.index] at v
      exact Option.some.inj v ▸ c
    exact ⟨l,x,q,(link_indices p o r j).mpr (.inl ⟨l,List.mem_flatMap.mpr ⟨_,k,b⟩⟩)⟩
  rintro ⟨l,x,q,a⟩
  obtain ⟨t,b,r⟩ := Table.memberRight e q
  rcases (link_indices p o r j).mp a with ⟨_,k⟩|⟨i,f,_⟩
  · obtain ⟨z,h,g⟩ := List.mem_flatMap.mp k
    exact ⟨_,List.mem_flatMap.mpr ⟨_,b,h⟩,g⟩
  omega

theorem links_high (p : C.Ready N) (o : hs.Pairwise (· < ·))
    (e : List.Forall₂ (Link C N m hs) ts xs) (i : ℕ) :
    m+i ∈ indices C xs ↔ ∃ a ∈ ts.flatMap Named.heads, hs[i]? = some a := by
  rw [indices_mem]
  constructor
  · rintro ⟨x,a,b⟩
    obtain ⟨t,k,r⟩ := Table.memberRight e a
    rcases (link_indices p o r _).mp b with ⟨l,_⟩|⟨j,g,y,h,d⟩
    · omega
    exact ⟨_,List.mem_flatMap.mpr ⟨_,k,h⟩,by rw [Nat.add_left_cancel g,d]⟩
  rintro ⟨y,a,b⟩
  obtain ⟨t,k,h⟩ := List.mem_flatMap.mp a
  obtain ⟨x,g,r⟩ := Table.memberLeft e k
  exact ⟨x,g,(link_indices p o r _).mpr (.inr ⟨_,rfl,_,h,b⟩)⟩

theorem packed (p : C.Ready N) (F : Frame X) (k : Grade) {h body : X}
    (o : (as.map key).Pairwise (· < ·)) (c : ∀ a, a ∈ as ↔ a ∈ collect w)
    (s : List.Forall₂ (Shape key) w ts) (b : ∀ t ∈ ts, t.height ≤ n)
    (e : List.Forall₂ (Link C N m (as.map key)) ts xs)
    (put : F.install body xs = some h) (get : F.body h = body) (vals : F.values h = xs) :
    Packed (codec C F key n) m k body w h as := by
  obtain ⟨r,d⟩ := run_links p o e b
  obtain ⟨u,v⟩ := shape_exec s b
  constructor
  · change compressTip C F key n m k body w = _
    unfold compressTip
    simp only [v,alphabet_eq o c,u]
    cases g : ts.mapM (assign C (book C m (as.map key)) n) with
    | none => rw [g] at r; contradiction
    | some us => rw [g,Option.bind_some] at r; simp [g,r,put]
  · change expandTip C F key n m k h as = _
    have q := shape_back s b o (fun a z => (c a).mpr z)
    simp [expandTip,vals,get,d,q]
  · exact c
  · exact (List.pairwise_map.mp o).imp (fun l g => l.ne (congrArg key g))
  · intro i
    change i ∈ tails (fun x => indices C [x]) w ↔ i < m ∧ i ∈ indices C (F.values h)
    rw [(shape_data s).2,vals];exact links_low p o e i
  intro j l
  change j ∈ indices C (F.values h) ↔ _
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le l
  rw [vals,links_high p o e,← (shape_data s).1,Nat.add_lt_add_iff_left]
  constructor
  · rintro ⟨_,_,g⟩
    simpa using (List.getElem?_eq_some_iff.mp g).choose
  intro a
  exact ⟨_,List.mem_map_of_mem ((c _).mp (List.getElem_mem a)),by rw [List.getElem?_map,List.getElem?_eq_getElem a];rfl⟩
end R5ZTipCompress
