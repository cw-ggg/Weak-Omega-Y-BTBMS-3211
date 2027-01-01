import R5ZEvenBTPasses
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
namespace R5ZEvenBT
open BTBMS R5Z.PhysBT R5Z.HistStart.Bare R5ZTipCompress
open R5ZStableInflate (BTree BPacket)
open R5ZTipStruct (Grade doubleHost)
open R5ZStableScanY (grade two)
open R5ZRenameBT (least)

abbrev blank : BPacket := .mk [] .empty
/-- 进入偶头时重置 0 和 1，空后体不产生任何弱区。 -/
def initial := BT.encode ⟨[[],[(0,.empty),(0,.empty)]]⟩

theorem initial_eq : initial = BT.frame.body least := rfl

def leaf (k : Grade) : BTree := .mk (.even k initial []) blank

def readEven (path : List ℕ) (u : ℕ) : Column → Option BTree
  | [(a,h),(q,g)] =>
    let j := path.idxOf q
    if a = u ∧ h = Tree.empty ∧ g = Tree.empty ∧ q ∈ path then
      if e : 2*j ≠ doubleHost then some (leaf ⟨2*j,by omega,e⟩) else none
    else none
  | _ => none

def putEven (path : List ℕ) (u : ℕ) : BTree → Option Column
  | .mk (.even k b []) (.mk [] v) =>
    if b = initial ∧ v = Tree.empty then
      path[k.val/2]?.map (fun q => [(u,.empty),(q,.empty)])
    else none
  | _ => none

variable {path : List ℕ} {u z : ℕ} {c : Column} {t : BTree} {R : Stack} {ts : List BTree}

theorem even_spec : readEven path u c = some t ↔
    ∃ q ∈ path, c = [(u,Tree.empty),(q,Tree.empty)] ∧
      ∃ k : Grade, k.val = 2 * path.idxOf q ∧ t = leaf k := by
  constructor
  · unfold readEven
    split
    · next a h q g =>
      dsimp only
      split
      · next e =>
        obtain ⟨rfl,rfl,rfl,m⟩ := e
        split
        · intro h;exact ⟨q,m,rfl,_,rfl,(Option.some.inj h).symm⟩
        intro h;contradiction
      intro h;contradiction
    intro h;contradiction
  rintro ⟨q,m,rfl,k,e,rfl⟩
  have ne : 2 * path.idxOf q ≠ doubleHost := e ▸ k.property.2
  rw [readEven,if_pos ⟨rfl,rfl,rfl,m⟩,dif_pos ne]
  exact congrArg (fun v => some (leaf v)) (Subtype.ext e.symm)

theorem even_back (h : readEven path u c = some t) : putEven path u t = some c := by
  obtain ⟨q,m,rfl,k,e,rfl⟩ := even_spec.mp h
  rw [leaf,blank,putEven,if_pos ⟨rfl,rfl⟩,e,Nat.mul_div_cancel_left _ (by decide),List.getElem?_idxOf m]
  rfl

theorem even_reverse (nd : path.Nodup) (h : putEven path u t = some c) :
    readEven path u c = some t := by
  unfold putEven at h
  split at h
  · next k b v =>
    split at h
    · next e =>
      obtain ⟨rfl,rfl⟩ := e
      obtain ⟨q,g,rfl⟩ := Option.map_eq_some_iff.mp h
      refine even_spec.mpr ⟨_,List.mem_of_getElem? g,rfl,k,?_,rfl⟩
      have p := k.property.1
      obtain ⟨lt,rfl⟩ := List.getElem?_eq_some_iff.mp g
      rw [nd.idxOf_getElem _ lt];omega
    contradiction
  contradiction

/-- bend 必须就在下一列停，后续同胞用同一祖先栈。 -/
def readKids (path : List ℕ) (u z : ℕ) (R : Stack) : Option (List BTree) :=
  R.foldr (fun c (next : ℕ → Stack → Option (List BTree)) i S => do
      guard (body i S.tail = Tree.empty)
      let t ← readEven path u c
      guard (1 < grade t)
      let ts ← next (i+1) S.tail
      return t::ts) (fun _ _ => some []) z R

theorem read_cons : readKids path u z (c::R) = (do
    guard (body z R = Tree.empty)
    let t ← readEven path u c
    guard (1 < grade t)
    let ts ← readKids path u (z+1) R
    return t::ts) := rfl

def writeKids (path : List ℕ) (u : ℕ) (ts : List BTree) : Option Stack :=
  ts.mapM (fun t => if 1 < grade t then putEven path u t else none)

theorem kids_back (h : readKids path u z R = some ts) : writeKids path u ts = some R := by
  induction R generalizing z ts with
  | nil => rw [readKids] at h;cases h;rfl
  | cons c R ih =>
    rw [read_cons] at h
    simp only [guard,Option.bind_eq_bind,Option.pure_def,Option.bind_eq_some_iff] at h
    obtain ⟨_,_,t,v,_,g,us,r,p⟩ := h
    split at g
    · next a =>
      cases p
      rw [writeKids,List.mapM_cons,if_pos a,even_back v]
      have k := ih r
      unfold writeKids at k
      rw [k];rfl
    contradiction

theorem kids_reverse (nd : path.Nodup) (lt : u < z) (h : writeKids path u ts = some R) :
    readKids path u z R = some ts ∧ body z R = Tree.empty := by
  induction ts generalizing z R with
  | nil => change some [] = some R at h;cases h;exact ⟨rfl,rfl⟩
  | cons t ts ih =>
    rw [writeKids,List.mapM_cons] at h
    simp only [Option.bind_eq_bind,Option.pure_def,Option.bind_eq_some_iff] at h
    obtain ⟨c,h,T,w,r⟩ := h
    split at h
    · next a =>
      cases r
      have e := even_reverse nd h
      obtain ⟨_,_,rfl,_⟩ := even_spec.mp e
      have k := (ih (Nat.lt_succ_of_lt lt) w).1
      have b := (ih lt w).2
      constructor
      · rw [read_cons,b,e,guard,if_pos rfl]
        simp only [Option.bind_eq_bind,Option.bind_some,Option.pure_def,guard,if_pos a,k]
      rw [body,List.takeWhile_cons,if_neg (by simp [R5Z.PhysBT.below,lt.not_ge])];rfl
    contradiction

end R5ZEvenBT
