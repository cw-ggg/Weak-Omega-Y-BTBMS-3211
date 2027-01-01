import R5ZEvenBTChild
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
namespace R5ZEvenBT
open BTBMS R5Z.PhysBT R5Z.HistStart.Bare R5ZTipCompress
open R5ZStableInflate (BTree BPacket)
open R5ZStableScanY (grade two charged ordinary)
open R5ZRenameBT (least)

abbrev kids (n : ℕ) : List BTree := List.replicate n (leaf two)
abbrev trees (n : ℕ) : List BTree := [.mk (.odd 0 [(0,blank)] (kids n)) blank]

theorem common : trees 1 = [ordinary] := rfl

theorem base : trees 0 = R5ZStableLineBT.bareTrees := rfl

theorem kid_slot {t : BTree} {c : Column} (a : 1 < grade t) (h : putEven [0,1] 1 t = some c) :
    t = leaf two ∧ c = bar 1 2 := by
  obtain ⟨q,m,rfl,k,e,rfl⟩ := even_spec.mp (even_reverse (by decide) h)
  change 1 < k.val at a
  rcases List.mem_cons.mp m with rfl|m
  · change k.val = 0 at e;omega
  rw [List.mem_singleton.mp m] at e ⊢
  exact ⟨congrArg leaf (Subtype.ext e),rfl⟩

variable {ts : List BTree} {R : Stack} {J : Forest}

theorem put_kids (n : ℕ) : writeKids [0,1] 1 (kids n) = some (pairs n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold writeKids kids at ih ⊢
    rw [List.replicate_succ,List.mapM_cons,ih];rfl

theorem kids_range : writeKids [0,1] 1 ts = some R ↔ ∃ n, ts = kids n ∧ R = pairs n := by
  constructor
  · induction ts generalizing R with
    | nil => intro h;cases h;exact ⟨0,rfl,rfl⟩
    | cons t ts ih =>
      rw [writeKids,List.mapM_cons]
      simp only [Option.bind_eq_bind,Option.pure_def,Option.bind_eq_some_iff]
      rintro ⟨c,h,T,w,r⟩
      split at h
      · next a =>
        cases r
        obtain ⟨rfl,rfl⟩ := kid_slot a h
        obtain ⟨n,rfl,rfl⟩ := ih w
        exact ⟨n+1,rfl,rfl⟩
      contradiction
  rintro ⟨n,rfl,rfl⟩;exact put_kids n

theorem read_kids (n : ℕ) : readKids [0,1] 1 2 (pairs n) = some (kids n) :=
  (kids_reverse (by decide) (by decide : 1 < 2) (put_kids n)).1

theorem split (n : ℕ) : [charged 0 [(0,blank)] (.mk (kids n) Tree.empty)] = trees n := by
  have t : ∀ a ∈ kids n, decide (2*0+1 < grade a) = true := by
    intro a h;rw [(List.mem_replicate.mp h).2];rfl
  have l := List.takeWhile_append_of_pos t (l₂:=[])
  have r := List.dropWhile_append_of_pos t (l₂:=[])
  simp only [List.append_nil,List.takeWhile_nil,List.dropWhile_nil] at l r
  rw [R5ZStableScanY.charged,l,r]

/-- 单个空价，两个前置裸槽均已在场。付款、次行父均在祖先栈中取位。 -/
def readBT (J : Forest) : Option (List BTree) :=
  match J.cols with
  | [] :: [(a,h),(q,g),(p,H)] :: T =>
    let path : List ℕ := [0]
    let j := path.idxOf q
    let active := path.take (j+1)
    if a = 0 ∧ h = Tree.empty ∧ g = Tree.empty ∧ H = Tree.empty ∧ q ∈ path ∧ p ∈ active ∧
        body 1 T = forest T ∧ 2*j+1 = 1 then
      (readKids (active ++ [1]) 1 2 T).map fun ks =>
        [charged j [(active.idxOf p,blank)] (.mk ks Tree.empty)]
    else none
  | _ => none

/-- 单空价不触发回删。双裸前缀取 active 末父，实付父从名次反查。 -/
def writeBT : List BTree → Option Forest
  | [.mk (.odd 0 [(i,.mk [] v)] ts) (.mk [] w)] =>
    let active : List ℕ := [0].take 1
    if v = Tree.empty ∧ w = Tree.empty then do
      let q ← active.getLast?
      let p ← active[i]?
      let T ← writeKids (active ++ [1]) 1 ts
      return forest ([] :: [(0,.empty),(q,.empty),(p,.empty)] :: T)
    else none
  | _ => none

theorem read_table (n : ℕ) : readBT (table n) = some (trees n) := by
  change (if _ then (readKids [0,1] 1 2 (pairs n)).map
    (fun ks => [charged 0 [(0,blank)] (.mk ks Tree.empty)]) else none) = _
  rw [if_pos ⟨rfl,rfl,rfl,rfl,by decide,by decide,pair_body n 1 le_rfl,rfl⟩,read_kids,Option.map_some,split]

theorem write_trees (n : ℕ) : writeBT (trees n) = some (table n) := by
  rw [trees,blank,writeBT,if_pos ⟨rfl,rfl⟩]
  change ((writeKids [0,1] 1 (kids n)).bind fun T => some (forest ([] :: bar 0 3 :: T))) = _
  rw [put_kids];rfl

theorem read_packet : readBT J = some ts ↔ ∃ n, J = table n ∧ ts = trees n := by
  constructor
  · cases J with
    | node R =>
      unfold readBT
      rw [Tree.cols]
      split
      · next a h q g p H T =>
        dsimp only
        split
        · next l =>
          obtain ⟨rfl,rfl,rfl,rfl,m,b,_,_⟩ := l
          obtain rfl := List.mem_singleton.mp m
          obtain rfl := List.mem_singleton.mp (show p ∈ [0] from b)
          intro h
          obtain ⟨kids',e,rfl⟩ := Option.map_eq_some_iff.mp h
          obtain ⟨n,rfl,rfl⟩ := kids_range.mp (kids_back e)
          exact ⟨n,rfl,split n⟩
        intro h;contradiction
      intro h;contradiction
  rintro ⟨n,rfl,rfl⟩;exact read_table n

theorem write_packet : writeBT ts = some J ↔ ∃ n, J = table n ∧ ts = trees n := by
  constructor
  · unfold writeBT
    split
    · next i v ts w =>
      dsimp only
      split
      · next e =>
        obtain ⟨rfl,rfl⟩ := e
        intro h
        simp only [Option.bind_eq_bind,Option.pure_def,Option.bind_eq_some_iff] at h
        obtain ⟨q,x,p,y,T,t,r⟩ := h
        change some 0 = some q at x
        cases x
        cases i with
        | zero =>
          change some 0 = some p at y
          cases y;cases r
          obtain ⟨n,rfl,rfl⟩ := kids_range.mp t
          exact ⟨n,rfl,rfl⟩
        | succ i => change ([] : List ℕ)[i]? = _ at y;simp at y
      intro h;contradiction
    intro h;contradiction
  rintro ⟨n,rfl,rfl⟩;exact write_trees n

end R5ZEvenBT
