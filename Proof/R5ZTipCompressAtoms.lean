import R5ZTipCompressShape

namespace R5ZTipCompress
open R5ZTipStruct R5Z.Cantor
variable {X K : Type} {key : Tip X → K} {w : List (Packet X)} {ts : List (Named K X)}
  {n : ℕ} {as l : List (Tip X)}

theorem shape_data (e : List.Forall₂ (Shape key) w ts) :
    (collect w).map key = ts.flatMap Named.heads ∧
    ∀ f : X → List ℕ, tails f w = (ts.flatMap Named.values).flatMap f := by
  unfold collect tails
  induction e with
  | nil => simp
  | cons h _ ih =>
    constructor
    · rw [List.flatMap_cons,List.map_append,h.data.1,ih.1,List.flatMap_cons]
    intro f
    rw [List.flatMap_cons,h.data.2,ih.2,List.flatMap_cons,List.flatMap_append]

theorem shape_exec (e : List.Forall₂ (Shape key) w ts) (b : ∀ t ∈ ts, t.height ≤ n) :
    w.mapM (flattenAt key n) = some ts ∧ collectAt n w = collect w := by
  unfold collectAt collect
  induction e with
  | nil => exact ⟨rfl,rfl⟩
  | cons h _ ih =>
    rw [List.forall_mem_cons] at b
    obtain ⟨a,c⟩ := h.exec b.1
    obtain ⟨u,v⟩ := ih b.2
    rw [List.mapM_cons,a,u,List.flatMap_cons,c,v,List.flatMap_cons]; exact ⟨rfl,rfl⟩

theorem shape_exists (h : ts.flatMap Named.heads ⊆ as.map key) :
    ∃ w, List.Forall₂ (Shape key) w ts ∧ collect w ⊆ as := by
  induction ts with
  | nil => exact ⟨[],.nil,List.nil_subset _⟩
  | cons t ts ih =>
    rw [List.flatMap_cons,List.append_subset] at h
    obtain ⟨p,e,a⟩ := rebuild_exists h.1
    obtain ⟨w,g,b⟩ := ih h.2
    exact ⟨p::w,.cons e g,List.append_subset.mpr ⟨a,b⟩⟩

variable [LinearOrder K]
def fetch (key : Tip X → K) (l : List (Tip X)) (i : K) : Option (Tip X) :=
  (l.map fun h => (key h,h)).lookup i

def sorted (xs : List K) := (xs.insertionSort (· ≤ ·)).dedup

def alphabet (key : Tip X → K) (l : List (Tip X)) :=
  (sorted (l.map key)).mapM (fetch key l)

def Separate (key : Tip X → K) (l : List (Tip X)) :=
  ∀ h ∈ l, ∀ u ∈ l, key h = key u → h = u

theorem sorted_spec (xs : List K) : (sorted xs).Pairwise (· < ·) ∧
    ∀ i, i ∈ sorted xs ↔ i ∈ xs := by
  refine ⟨?_,by simp [sorted]⟩
  let s := xs.insertionSort (· ≤ ·)
  have a : s.dedup.Pairwise (· ≤ ·) :=
    (List.pairwise_insertionSort _ _).sublist (List.dedup_sublist s)
  exact List.Pairwise.imp₂ (fun _ _ k q => lt_of_le_of_ne k q) a (List.nodup_dedup s)

theorem fetch_mem (s : Separate key l) {h : Tip X} (m : h ∈ l) : fetch key l (key h) = some h := by
  induction l with
  | nil => contradiction
  | cons a l ih =>
    by_cases e : key h = key a
    · rw [s h m a List.mem_cons_self e]; simp [fetch]
    have b : h ∈ l := (List.mem_cons.mp m).resolve_left (fun g => e (congrArg key g))
    have u := ih (fun x i y j => s x (.tail _ i) y (.tail _ j)) b
    simpa [fetch,List.lookup,show (key h == key a) = false from beq_eq_false_iff_ne.mpr e] using u

theorem separate_sorted (o : (as.map key).Pairwise (· < ·)) : Separate key as := by
  intro h m u a e
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp m
  obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp a
  have v := List.pairwise_iff_getElem.mp (List.pairwise_map.mp o)
  rcases lt_trichotomy i j with k|rfl|k
  · exact ((v i j hi hj k).ne e).elim
  · rfl
  exact ((v j i hj hi k).ne e.symm).elim

theorem alphabet_exists (s : Separate key l) :
    ∃ as, alphabet key l = some as ∧ (as.map key).Pairwise (· < ·) ∧
      ∀ h, h ∈ as ↔ h ∈ l := by
  obtain ⟨o,m⟩ := sorted_spec (l.map key)
  have g (i) (k : i ∈ sorted (l.map key)) : ∃ h ∈ l, key h = i ∧ fetch key l i = some h := by
    obtain ⟨h,b,rfl⟩ := List.mem_map.mp ((m i).mp k)
    exact ⟨h,b,rfl,fetch_mem s b⟩
  obtain ⟨as,a⟩ := Table.map_all.mpr (fun i k => (g i k).imp fun _ b => b.2.2)
  have keys : as.map key = sorted (l.map key) := by
    have q := Table.reverse_map (g:=fun h => some (key h)) a (by
      intro i k h e
      obtain ⟨_,_,rfl,b⟩ := g i k
      rw [← Option.some.inj (b.symm.trans e)])
    rw [show as.mapM (fun h => some (key h)) = some (as.map key) from List.mapM_pure] at q
    exact Option.some.inj q
  refine ⟨as,a,keys.symm ▸ o,fun h => ⟨?_,?_⟩⟩
  · intro i
    obtain ⟨j,k,e⟩ := Table.memberRight (Table.map_iff.mp a) i
    obtain ⟨_,v,_,b⟩ := g j k
    exact Option.some.inj (b.symm.trans e) ▸ v
  intro i
  obtain ⟨_,k,e⟩ := Table.memberLeft (Table.map_iff.mp a) ((m _).mpr (List.mem_map_of_mem i))
  exact Option.some.inj (e.symm.trans (fetch_mem s i)) ▸ k

theorem alphabet_eq (o : (as.map key).Pairwise (· < ·)) (c : ∀ h, h ∈ as ↔ h ∈ l) :
    alphabet key l = some as := by
  have eq : sorted (l.map key) = as.map key := by
    apply (sorted_spec _).1.eq_of_mem_iff o
    intro i; simp only [(sorted_spec _).2,List.mem_map,c]
  have s : Separate key l := fun h m u a => separate_sorted o h ((c _).mpr m) u ((c _).mpr a)
  rw [alphabet,eq,List.mapM_map,Table.map_same (f:=fetch key l ∘ key) (g:=fun h => some (id h))
    (fun h a => fetch_mem s ((c h).mp a))]
  exact (List.mapM_pure (m:=Option) (f:=id)).trans (congrArg some (List.map_id _))

theorem shape_back (e : List.Forall₂ (Shape key) w ts) (b : ∀ t ∈ ts, t.height ≤ n)
    (o : (as.map key).Pairwise (· < ·)) (c : collect w ⊆ as) :
    ts.mapM (rebuildAt (fetch key as) n) = some w := by
  induction e with
  | nil => rfl
  | cons h _ ih =>
    rw [List.forall_mem_cons] at b
    rw [collect,List.flatMap_cons,List.append_subset] at c
    rw [List.mapM_cons,h.back b.1 (fun _ m => fetch_mem (separate_sorted o) (c.1 m)),ih b.2 c.2]
    rfl
end R5ZTipCompress
