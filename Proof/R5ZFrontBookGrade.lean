import R5ZFrontBookStock

/-! 原机使用 Tip.k 时，目标字典按名次严格递增，不必另作分离性检查。 -/
set_option autoImplicit false
set_option maxHeartbeats 2800000
namespace R5ZFrontBook
open R5ZTipOrder (Book Valid All)
open R5ZTipStruct (Tip Packet Grade stage batch read_even read_odd)
open R5ZTipCompress (Separate alphabet fetch sorted_spec)
open R5Z.Cantor
variable {X Z : Type}

theorem alphabet_sorted {l as : List (Tip X)} {a : Tip X → ℕ}
    (e : alphabet a l = some as) : (as.map a).Pairwise (· < ·) := by
  have f : as.map a = R5ZTipCompress.sorted (l.map a) := by
    have q := Table.reverse_map (g:=fun t => some (a t)) e (by
      intro i _ h k
      obtain ⟨_,_,g,_⟩ := List.lookup_eq_some_iff.mp k
      have z : (i,h) ∈ l.map (fun v => (a v,v)) := by rw [g];simp
      obtain ⟨u,_,d⟩ := List.mem_map.mp z
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj d
      rfl)
    rw [show as.mapM (fun t => some (a t)) = some (as.map a) from List.mapM_pure] at q
    exact Option.some.inj q
  rw [f];exact (sorted_spec _).1

theorem grade {c : R5ZTipStruct.Codec X} {d : R5ZTipStruct.Codec Z} {p : R5ZTipStruct.Pass X Z}
    {m n} {x : Tip X} {y : Tip Z} {log}
    (r : (stage c d p m n).convertTip x = some (log,y)) : x.k = y.k := by
  cases n with
  | zero => contradiction
  | succ n =>
    cases x with
    | dual => cases r;rfl
    | odd =>
      obtain ⟨_,_,_,_,_,_,q⟩ := read_odd (a:=c) (b:=d) (f:=p) (m:=m) (s:=stage c d p m n) r
      cases q;rfl
    | even =>
      obtain ⟨_,_,_,_,_,_,_,_,_,_,_,q⟩ := read_even (a:=c) (b:=d) (f:=p) (m:=m) (s:=stage c d p m n) r
      cases q;rfl

variable [LinearOrder X] [SizeOf X] {A : Book X} {a : Tip X → ℕ}

def Usable (A : Book X) [LinearOrder Z] [SizeOf Z] (B : Book Z) (a : Tip X → ℕ)
    (e : Row X × Row Z) := Good A B e ∧ (a = Tip.k → (e.2.1.map Tip.k).Pairwise (· < ·))

theorem ordered {d : R5ZTipStruct.Codec Z} {p : R5ZTipStruct.Pass X Z}
    {m n} {j : Grade} {x u : X} {w : List (Packet X)} {as : List (Tip X)} {bs : List (Tip Z)} {log}
    (e : (R5ZFrontTipRoom.code A a).compressTip m j x w = some (u,as))
    (r : batch (stage (R5ZFrontTipRoom.code A a) d p m n).convertTip as = some (log,bs))
    (key : a = Tip.k) : (bs.map Tip.k).Pairwise (· < ·) := by
  have o : (as.map a).Pairwise (· < ·) := by
    change R5ZTipCompress.compressTip A.C A.side.F a A.fuel m j x w = _ at e
    simp only [R5ZTipCompress.compressTip,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.pure_def,Option.some.injEq] at e
    obtain ⟨_,h,_,_,_,_,_,_,_,_,q⟩ := e
    obtain ⟨_,rfl⟩ := Prod.mk.inj q
    exact alphabet_sorted h
  rw [key] at o
  exact List.pairwise_map.mpr (R5ZTipStruct.batch_order r (List.pairwise_map.mp o)
    (fun _ _ _ _ h _ _ _ _ l k => by rw [← grade l,← grade k];exact h))

theorem sorted_iff {l : List (Tip X)} (d : All (Valid A.side).tip l) :
    Sorted A.side Tip.k l ↔ Separate Tip.k l := by
  let I : Stock A := ⟨l,d,0⟩
  constructor
  · intro h
    exact R5ZFrontTipRoom.Keys.separate (A:=I.book) h
  intro h x i y j r
  rcases (R5ZTipOrder.tip_eq _ _ _).mp r with lt|⟨eq,_⟩
  · exact lt
  obtain rfl := h _ i _ j eq
  exact (A.native.sound.lines.tip.ir (d _ i) r).elim
end R5ZFrontBook
