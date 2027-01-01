import R5ZEvenBodyCore
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 14000
namespace R5ZEvenBody
open BTBMS R5Z.PhysBT R5Z.HistStart.Bare R5ZTipCompress
open R5ZStableInflate (BTree)
open R5ZStableScanY (charged two)
open R5ZEvenBT (blank)

/-- 此分支的保留区是一列三裸带一串双裸同胞。 -/
def fan (z : ℕ) : Stack → Bool
  | [] => false
  | c :: R => decide (c = bar z 3) && R.all (fun r => decide (r = bar (z+1) 2))

theorem fan_iff (T : Stack) : fan 2 T = true ↔ ∃ n, T = kept n := by
  cases T with
  | nil => simp [fan,kept]
  | cons c R =>
    simp only [fan,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,kept,List.cons.injEq]
    constructor
    · rintro ⟨rfl,h⟩;exact ⟨R.length,rfl,List.eq_replicate_length.mpr h⟩
    rintro ⟨n,rfl,rfl⟩;exact ⟨rfl,fun _ m => (List.mem_replicate.mp m).2⟩

/-- 入口 z 后的实列全在 bend 内，未遇低包，且只有实槽。 -/
def readCore (q z : ℕ) (T : Stack) : Option Forest :=
  if body z T = forest T ∧ T.all (keepRow q z) = true ∧ fan z T = true then
    some (core q z T)
  else none

/-- 栈从 q,z 开始，逆映实列后校验初始两列、没有负洞和附高。 -/
def putCore (q z : ℕ) (b : Forest) : Option Stack :=
  let T := inner q z b
  if readCore q z T = some b then some T else none

variable {T : Stack} {b : Forest} {ts : List BTree} {J : Forest}

theorem core_graph : readCore 1 2 T = some b ↔ ∃ n, T = kept n ∧ b = skeleton n := by
  unfold readCore
  constructor
  · split
    · next h =>
      obtain ⟨n,rfl⟩ := (fan_iff T).mp h.2.2
      intro e;exact ⟨n,rfl,(Option.some.inj e).symm.trans (skeleton_eq n).symm⟩
    intro;contradiction
  rintro ⟨n,rfl,rfl⟩
  rw [if_pos ⟨kept_body n,keep_all n,(fan_iff _).mpr ⟨n,rfl⟩⟩,skeleton_eq]

theorem core_back (q z : ℕ) : putCore q z b = some T ↔ readCore q z T = some b := by
  unfold putCore;dsimp only
  constructor
  · split
    · next h => rintro e;cases e;exact h
    intro;contradiction
  intro h
  have e : inner q z b = T := by
    unfold readCore at h;split at h
    · next k => cases h;exact inner_core k.2.1
    contradiction
  rw [e,if_pos h]

def tip (b : Forest) : BTree := .mk (.even two b []) blank
abbrev trees (n : ℕ) : List BTree := [.mk (.odd 0 [(0,blank)] [tip (skeleton n)]) blank]

/-- 只有一个高孩子。第二父必须在栈中，实际名次须给出严格高。 -/
def readKid (path : List ℕ) (u z : ℕ) : Stack → Option BTree
  | [(a,h),(q,g)] :: T =>
    let j := path.idxOf q
    if a = u ∧ h = Tree.empty ∧ g = Tree.empty ∧ q ∈ path ∧ 1 < 2*j then
      if e : 2*j ≠ R5ZTipStruct.doubleHost then
        (readCore q z T).map (fun b => .mk (.even ⟨2*j,by omega,e⟩ b []) blank)
      else none
    else none
  | _ => none

def putKid (path : List ℕ) (u z : ℕ) : BTree → Option Stack
  | .mk (.even k b []) (.mk [] w) =>
    if w = Tree.empty ∧ 1 < k.val then do
      let q ← path[k.val/2]?
      let T ← putCore q z b
      return [(u,.empty),(q,.empty)] :: T
    else none
  | _ => none

theorem read_kid (n : ℕ) : readKid [0,1] 1 2 (child n) = some (tip (skeleton n)) := by
  have h : readCore 1 2 (kept n) = some (skeleton n) := core_graph.mpr ⟨n,rfl,rfl⟩
  change (readCore 1 2 (kept n)).map tip = _
  rw [h];rfl

theorem put_kid (n : ℕ) : putKid [0,1] 1 2 (tip (skeleton n)) = some (child n) := by
  have h : putCore 1 2 (skeleton n) = some (kept n) := (core_back _ _).mpr (core_graph.mpr ⟨n,rfl,rfl⟩)
  change ((putCore 1 2 (skeleton n)).bind fun T => some (bar 1 2 :: T)) = _
  rw [h];rfl

variable {t : BTree}

theorem kid_graph : readKid [0,1] 1 2 T = some t ↔ ∃ n, T = child n ∧ t = tip (skeleton n) := by
  constructor
  · unfold readKid;split
    · next a h q g S =>
      dsimp only;split
      · next k =>
        obtain ⟨rfl,rfl,rfl,m,hi⟩ := k
        rcases List.mem_cons.mp m with rfl|m
        · exact (by decide : ¬1 < 2 * ([0,1] : List ℕ).idxOf 0) hi |>.elim
        obtain rfl := List.mem_singleton.mp m
        split
        · intro e;obtain ⟨b,u,rfl⟩ := Option.map_eq_some_iff.mp e
          obtain ⟨n,rfl,rfl⟩ := core_graph.mp u
          exact ⟨n,rfl,rfl⟩
        intro;contradiction
      intro;contradiction
    intro;contradiction
  rintro ⟨n,rfl,rfl⟩;exact read_kid n

theorem kid_back : putKid [0,1] 1 2 t = some T ↔ readKid [0,1] 1 2 T = some t := by
  rw [kid_graph]
  constructor
  · unfold putKid;split
    · next k b w =>
      split
      · next g =>
        obtain ⟨rfl,hi⟩ := g
        intro h
        simp only [Option.bind_eq_bind,Option.pure_def,Option.bind_eq_some_iff] at h
        obtain ⟨q,e,S,r,d⟩ := h
        have a := (List.getElem?_eq_some_iff.mp e).1
        simp only [List.length_cons,List.length_nil] at a
        have ne := k.property.1
        have ke : k = two := Subtype.ext (show k.val = 2 by omega)
        subst k;change some 1 = some q at e;cases e;cases d
        obtain ⟨n,rfl,rfl⟩ := core_graph.mp ((core_back _ _).mp r)
        exact ⟨n,rfl,rfl⟩
      intro;contradiction
    intro;contradiction
  rintro ⟨n,rfl,rfl⟩;exact put_kid n

/-- 单个空价，两个前置裸槽均已在场。付款、次行父均在祖先栈中取位。 -/
def readBT (J : Forest) : Option (List BTree) :=
  match J.cols with
  | [] :: [(a,h),(q,g),(p,H)] :: T =>
    let path : List ℕ := [0]
    let j := path.idxOf q
    let active := path.take (j+1)
    if a = 0 ∧ h = Tree.empty ∧ g = Tree.empty ∧ H = Tree.empty ∧ q ∈ path ∧ p ∈ active ∧
        body 1 T = forest T ∧ 2*j+1 = 1 then
      (readKid (active ++ [1]) 1 2 T).map fun ks =>
        [charged j [(active.idxOf p,blank)] (.mk [ks] Tree.empty)]
    else none
  | _ => none

/-- 单空价不触发回删。双裸前缀取 active 末父，实付父从名次反查。 -/
def writeBT : List BTree → Option Forest
  | [.mk (.odd 0 [(i,.mk [] v)] [ts]) (.mk [] w)] =>
    let active : List ℕ := [0].take 1
    if v = Tree.empty ∧ w = Tree.empty then do
      let q ← active.getLast?
      let p ← active[i]?
      let T ← putKid (active ++ [1]) 1 2 ts
      return forest ([] :: [(0,.empty),(q,.empty),(p,.empty)] :: T)
    else none
  | _ => none

theorem read_table (n : ℕ) : readBT (table n) = some (trees n) := by
  change (if _ then (readKid [0,1] 1 2 (child n)).map
    (fun ks => [charged 0 [(0,blank)] (.mk [ks] Tree.empty)]) else none) = _
  rw [if_pos ⟨rfl,rfl,rfl,rfl,by decide,by decide,child_body n,rfl⟩,read_kid,Option.map_some];rfl

theorem write_trees (n : ℕ) : writeBT (trees n) = some (table n) := by
  rw [trees,blank,writeBT,if_pos ⟨rfl,rfl⟩]
  change ((putKid [0,1] 1 2 (tip (skeleton n))).bind fun T => some (forest ([] :: bar 0 3 :: T))) = _
  rw [put_kid];rfl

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
          obtain ⟨n,rfl,rfl⟩ := kid_graph.mp e
          exact ⟨n,rfl,rfl⟩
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
          obtain ⟨n,rfl,rfl⟩ := kid_graph.mp (kid_back.mp t)
          exact ⟨n,rfl,rfl⟩
        | succ i => change ([] : List ℕ)[i]? = _ at y;simp at y
      intro h;contradiction
    intro h;contradiction
  rintro ⟨n,rfl,rfl⟩;exact write_trees n

end R5ZEvenBody
