import R5ZTipDepthTrace
import R5ZTipCompress

namespace R5ZTipDepth
open R5ZTipStruct R5ZTipCompress
set_option maxHeartbeats 1800000
variable {X K Y : Type} {a : Codec X} {m n r : ℕ}

theorem low_sub (p : Packet X) (n : ℕ) :
    lowScan (fun t => [t]) (fun _ => []) n p ⊆ p.walk (fun t => [t]) (fun _ => []) := by
  induction n generalizing p with
  | zero => exact List.nil_subset _
  | succ n ih =>
    obtain ⟨l,v⟩ := p
    let get := fun t : Tip X => [t]
    let put := fun _ : X => ([] : List (Tip X))
    change l.flatMap (fun | Tree.mk t q => [t] ++ lowScan get put n q) ++ [] ⊆ _
    rw [Packet.walk,← List.flatMap_def,List.append_nil,List.append_nil]
    intro t i
    obtain ⟨⟨u,q⟩,j,z⟩ := List.mem_flatMap.mp i
    refine List.mem_flatMap.mpr ⟨_,j,?_⟩
    rw [Tree.walk]
    exact List.mem_append.mpr ((List.mem_append.mp z).imp_right (fun i => ih q i))

def Nested (a : Codec X) := ∀ {m k x w h atoms},
  a.compressTip m k x w = some (h,atoms) → atoms ⊆ collect w

/-- 只用成功压名的等式。键碰撞、截短扫描都不会产生来源以外的子头。 -/
theorem nested [LinearOrder X] [LinearOrder K] (C : R5Z.Cantor.Codec X) (F : Frame X)
    (key : Tip X → K) (n : ℕ) : Nested (codec C F key n) := by
  intro m k x w h atoms e t i
  change compressTip C F key n m k x w = _ at e
  simp only [compressTip,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
    Option.some.injEq] at e
  obtain ⟨l,b,_,_,_,_,_,_,_,_,j⟩ := e
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj j
  obtain ⟨u,_,d⟩ := R5Z.Cantor.Table.memberRight (R5Z.Cantor.Table.map_iff.mp b) i
  obtain ⟨l,r,g,_⟩ := List.lookup_eq_some_iff.mp d
  have z : (u,t) ∈ (collectAt n w).map (fun v => (key v,v)) := by rw [g];simp
  obtain ⟨v,p,q⟩ := List.mem_map.mp z
  obtain ⟨_,rfl⟩ := Prod.mk.inj q
  obtain ⟨s,a,c⟩ := List.mem_flatMap.mp p
  exact collect_mem.mpr ⟨_,a,low_sub s n c⟩

theorem batch_eq {U V : Type} {f g : U → Out X Y V} {l : List U}
    (h : ∀ x ∈ l, f x = g x) : batch f l = batch g l := by
  have e : R5Z.Joint.Program.gather f l = R5Z.Joint.Program.gather g l := by
    induction l with
    | nil => rfl
    | cons x l ih =>
      rw [List.forall_mem_cons] at h
      simp only [R5Z.Joint.Program.gather,List.foldr_cons] at ih ⊢
      rw [h.1,ih h.2]
  rw [batch,batch,e]

variable [SizeOf X]

structure Wide (n : ℕ) (s u : Stage X Y) (t v : Scan X) : Prop where
  tip : ∀ x, sizeOf x < n → s.convertTip x = u.convertTip x ∧ t.tip x = v.tip x
  tree : ∀ x, sizeOf x < n → s.cross x = u.cross x ∧ t.tree x = v.tree x
  packet : ∀ x, sizeOf x < n → s.change x = u.change x ∧ t.packet x = v.packet x

theorem wide (sub : Nested a) (b : Codec Y) (f : Pass X Y) (m n r : ℕ) :
    Wide n (stage a b f m n) (stage a b f m (n+r)) (scan a m n) (scan a m (n+r)) := by
  induction n with
  | zero => constructor <;> intros <;> omega
  | succ n ih =>
    rw [Nat.succ_add]
    let s := stage a b f m n
    let u := stage a b f m (n+r)
    let t := scan a m n
    let v := scan a m (n+r)
    constructor
    · intro p l
      change tipStep a b f m s p = tipStep a b f m u p ∧ (next a m t).tip p = (next a m v).tip p
      cases p with
      | dual => exact ⟨rfl,rfl⟩
      | odd j c h =>
        rw [Tip.odd.sizeOf_spec] at l
        have i (p : ℕ × Packet X) (g : p ∈ c) :
            s.price p = u.price p ∧ t.packet p.2 = v.packet p.2 := by
          obtain ⟨y,z⟩ := p
          have k := List.sizeOf_lt_of_mem g
          rw [Prod.mk.sizeOf_spec] at k
          obtain ⟨j,d⟩ := ih.packet z (by omega)
          exact ⟨by simp only [Stage.price,s,u,j],d⟩
        have k (x) (g : x ∈ h) : s.cross x = u.cross x ∧ t.tree x = v.tree x :=
          ih.tree x (by have := List.sizeOf_lt_of_mem g;omega)
        simp only [tipStep,next,batch_eq (fun p m => (i p m).1),batch_eq (fun p m => (k p m).1),
          flat_congr (l:=c) (f:=fun p => t.packet p.2) (g:=fun p => v.packet p.2)
            (fun p m => (i p m).2),flat_congr (fun p m => (k p m).2),and_self]
      | even k x w =>
        rw [Tip.even.sizeOf_spec] at l
        cases e : a.compressTip m k x w with
        | none => simp only [tipStep,next,e,Option.bind_none,and_self]
        | some p =>
          obtain ⟨h,z⟩ := p
          have i (d) (g : d ∈ z) : s.convertTip d = u.convertTip d ∧ t.tip d = v.tip d :=
            ih.tip d (by have := collect_small (sub e g);omega)
          simp only [tipStep,next,e,Option.bind_some,batch_eq (fun p m => (i p m).1),
            flat_congr (fun p m => (i p m).2),and_self]
    · rintro ⟨x,w⟩ l
      rw [Tree.mk.sizeOf_spec] at l
      obtain ⟨i,j⟩ := ih.tip x (by omega)
      obtain ⟨g,k⟩ := ih.packet w (by omega)
      change crossStep s (.mk x w) = crossStep u (.mk x w) ∧ t.tip x ++ t.packet w = v.tip x ++ v.packet w
      simp only [crossStep,s,u,t,v,i,j,g,k,and_self]
    · rintro ⟨xs,x⟩ l
      rw [Packet.mk.sizeOf_spec] at l
      have i (z) (g : z ∈ xs) : s.cross z = u.cross z ∧ t.tree z = v.tree z :=
        ih.tree z (by have := List.sizeOf_lt_of_mem g;omega)
      change changeStep f s (.mk xs x) = changeStep f u (.mk xs x) ∧ xs.flatMap t.tree = xs.flatMap v.tree
      exact ⟨by rw [changeStep,changeStep,batch_eq (fun p m => (i p m).1)],flat_congr (fun p m => (i p m).2)⟩

theorem forest_eq (sub : Nested a) (b : Codec Y) (f : Pass X Y) (m : ℕ) {xs : List (Tree X)}
    (bound : sizeOf xs < n) (l : n ≤ r) :
    forest a b f m n xs = forest a b f m r xs ∧
      xs.flatMap (scan a m n).tree = xs.flatMap (scan a m r).tree := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le l
  have i (x) (g : x ∈ xs) := (wide sub b f m n r).tree x ((List.sizeOf_lt_of_mem g).trans bound)
  exact ⟨batch_eq (fun p m => (i p m).1),flat_congr (fun p m => (i p m).2)⟩
end R5ZTipDepth
