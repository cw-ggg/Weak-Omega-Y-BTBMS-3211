import R5ZStableLineYMixed
set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace R5ZStableLineY
open R5Z R5ZStableScanY R5ZHeadWF R5ZStableY

/-- 在扫描成功域作结构判等，不借助任意深原生树的判等程序。 -/
def shape : YTree → Option ((ℕ × ℕ) × ℕ)
  | .mk (.odd 0 [(0,p)] hs) (.mk [] []) =>
    if hs.all evenChild then (split p).map (·,hs.length) else none
  | _ => none

def rebuild (u : (ℕ × ℕ) × ℕ) := tree u.1.1 u.1.2 (List.replicate u.2 evenTree)

theorem even_eq {t : YTree} (v : evenChild t) : t = evenTree := by
  unfold evenChild at v
  split at v
  next k body =>
    obtain ⟨h,rfl⟩ := of_decide_eq_true v
    obtain rfl : k = two := Subtype.ext h
    rfl
  contradiction

theorem shape_spec {t : YTree} {u : (ℕ × ℕ) × ℕ} (h : shape t = some u) : t = rebuild u := by
  unfold shape at h
  split at h
  next p hs =>
    split at h
    next a =>
      obtain ⟨⟨d,n⟩,k,rfl⟩ := Option.map_eq_some_iff.mp h
      have e := uniform hs evenTree (fun _ m => even_eq (List.all_eq_true.mp a _ m))
      rw [split_spec k]
      exact congrArg (fun xs => tree d n xs) e
    contradiction
  contradiction

theorem serial {w : Y} {ts : List YTree} (u : read w = some ts) :
    ∃ l, ts.mapM shape = some l := by
  rw [R5ZStableScanY.read,Cantor.Table.map_iff,Cantor.Table.Parallel] at u
  generalize R5ZStableEntryY.visibleRoots w = xs at u
  induction u with
  | nil => exact ⟨[],rfl⟩
  | cons h _ ih =>
    obtain ⟨l,k⟩ := ih
    simp only [child,Option.bind_eq_bind,Option.pure_def,Option.bind_eq_some_iff,Option.some.injEq] at h
    obtain ⟨⟨d,n⟩,_,p,g,rfl⟩ := h
    have v : p = empty ∨ p = .mk [evenTree] [] := by
      rw [lower] at g
      split at g
      · exact .inl (Option.some.inj g).symm
      split at g
      · exact .inr (Option.some.inj g).symm
      contradiction
    have b (hs : List YTree) (a : hs.all evenChild) :
        shape (tree d n hs) = some ((d,n),hs.length) := by simp [shape,tree,empty,a,split_up]
    rw [List.mapM_cons]
    rcases v with rfl|rfl
    · rw [show shape (charged 0 (charges [(d,n)]) empty) = _ from b [] rfl,
        Option.bind_eq_bind,Option.bind_some,k];exact ⟨_,rfl⟩
    rw [show shape (charged 0 (charges [(d,n)]) (.mk [evenTree] [])) = _ from b [evenTree] rfl,
      Option.bind_eq_bind,Option.bind_some,k];exact ⟨_,rfl⟩

theorem rebuild_all {ts : List YTree} {l : List ((ℕ × ℕ) × ℕ)}
    (u : ts.mapM shape = some l) : ts = l.map rebuild := by
  rw [Cantor.Table.map_iff,Cantor.Table.Parallel] at u
  induction u with
  | nil => rfl
  | cons h _ ih => rw [List.map_cons,shape_spec h,ih]

/-- 可选的双向回验器。writeY 本身不调用 read。 -/
def checkedWrite (ts : List YTree) : Option Y := do
  let w ← writeY ts
  let us ← read w
  let a ← ts.mapM shape
  let b ← us.mapM shape
  if a = b then some w else none

theorem checked_iff {w : Y} {ts : List YTree} : checkedWrite ts = some w ↔
    writeY ts = some w ∧ read w = some ts := by
  constructor
  · intro h
    simp only [checkedWrite,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
    obtain ⟨v,g,us,u,a,e,b,k,l⟩ := h
    split at l
    next eq =>
      obtain rfl := Option.some.inj l
      exact ⟨g,by rw [u,rebuild_all e,rebuild_all k,eq]⟩
    contradiction
  rintro ⟨g,u⟩
  obtain ⟨a,k⟩ := serial u
  simp [checkedWrite,g,u,k]

theorem checked_domain {w : Y} {ts : List YTree} (f : yFace.Fin w) (h : stable w = true) :
    checkedWrite ts = some w ↔ read w = some ts :=
  checked_iff.trans ⟨And.right,fun u => ⟨inverse f h u,u⟩⟩
end R5ZStableLineY
