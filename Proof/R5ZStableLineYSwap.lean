import R5ZStableLineYInverse
import R5ZTipTailsAlphabet
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 15000
namespace R5ZStableLineY
open R5Z R5ZStableScanY R5ZTipStruct R5ZHeadWF R5ZStableY
open R5ZRenameBT (least)
open BTBMS (Forest)
open R5Z.Cantor.Codec (words forests)

section
open R5Z.Cantor R5ZTipTails

theorem units_tail (n : ℕ) : Tail Cantor.Y (List.replicate n 1) := by
  obtain ⟨x,h,r⟩ := Weak.one_ok (a:=Sized.nil) Weak.strong_ok CrownThin.crownMap .empty
  have e : [1] = Roots.raw x := h
  have p : (List.range n).Pairwise (fun _ _ => (0 : Ordinal.{0}) ≤ 0) :=
    List.pairwise_lt_range.imp (fun _ => le_rfl)
  obtain ⟨y,g,_,k⟩ := Roots.write (fun _ => [1]) (fun _ => 0) (fun _ _ => ⟨x,e,r⟩) p
  refine ⟨y,?_,?_⟩
  · change Roots.raw y = _
    rw [←g]
    suffices ∀ l : List ℕ, l.flatMap (fun _ => [1]) = List.replicate l.length 1 by simpa using this (List.range n)
    intro l;induction l with
    | nil => rfl
    | cons i l ih => rw [List.flatMap_cons,List.length_cons,List.replicate_succ,ih];rfl
  change OmegaY.PTO.rho y < _
  rw [k,List.map_const',List.sum_replicate,Ordinal.opow_zero,nsmul_one]
  have b : 1 ≤ Small.score 0 := by
    simpa only [Ordinal.opow_zero,Small.epsilon] using
      (Ordinal.opow_le_opow_right Ordinal.omega0_pos (show (0 : Ordinal.{0}) ≤ Small.score 0 from bot_le))
  have v := Ordinal.opow_le_opow_right Ordinal.omega0_pos b
  rw [Ordinal.opow_one,Small.epsilon] at v
  exact (Ordinal.natCast_lt_omega0 _).trans (v.trans_lt ((Small.range (Small.epsilon 0)).mp ⟨0,rfl⟩))
end

variable (r : Y → Option Forest) (q : Forest → Option Y) (m n : ℕ)

def Pair (t : YTree) (log : List (Y × Forest)) (b : Tree Forest) :=
  (stage yCodec bCodec (go r) m 5).cross t = some (log,b) ∧
  (stage bCodec yCodec (back q) n 5).cross b = some (log.map Prod.swap,t)

theorem single_price (d k : ℕ) : ∃ b, Pair r q m n (tree d k) [] b := by
  obtain ⟨z,e,h,_⟩ := R5ZTipTails.change Cantor.Codec.word_ready Cantor.Codec.forest_ready (units_tail k)
  exact ⟨unitTree .empty z d,run_units yCodec bCodec (go r) m d (x:=[]) (z:=.empty) rfl e,
    run_units bCodec yCodec (back q) n d (x:=.empty) (z:=[]) rfl h⟩

def hits : YTree → List (Y × Forest)
  | .mk (.odd _ _ (_::_)) _ => [([4],least)]
  | _ => []

theorem one_child {w : Y} {x : ℕ} {t : YTree} (u : child w x = some t) :
    ∃ b, Pair r q m n t (hits t) b := by
  simp only [child,Option.bind_eq_bind,Option.pure_def,Option.bind_eq_some_iff,Option.some.injEq] at u
  obtain ⟨⟨d,k⟩,g,p,h,rfl⟩ := u
  rw [lower] at h
  split at h
  · obtain rfl := (Option.some.inj h).symm
    obtain ⟨b,l⟩ := single_price r q m n d k
    exact ⟨b,l⟩
  split at h
  next a =>
    obtain rfl := (Option.some.inj h).symm
    rw [amount,if_pos a.1] at g
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj g).symm
    exact ⟨ordinary,rfl,rfl⟩
  contradiction

theorem exchange_all {w : Y} {xs : List ℕ} {ts : List YTree} (u : xs.mapM (child w) = some ts) :
    ∃ bs, forest yCodec bCodec (go r) m 5 ts = some (ts.flatMap hits,bs) ∧
      forest bCodec yCodec (back q) n 5 bs = some ((ts.flatMap hits).map Prod.swap,ts) := by
  rw [Cantor.Table.map_iff,Cantor.Table.Parallel] at u
  induction u with
  | nil => exact ⟨[],rfl,rfl⟩
  | cons h _ ih =>
    obtain ⟨b,k,l⟩ := one_child r q m n h
    obtain ⟨bs,e,f⟩ := ih
    refine ⟨b::bs,?_,?_⟩
    · rw [List.flatMap_cons];exact batch_cons k e
    rw [List.flatMap_cons,List.map_append];exact batch_cons l f

theorem round_all {w : Y} {ts : List YTree} (f : yFace.Fin w) (h : stable w = true)
    (u : read w = some ts) : ∃ bs,
    resolveTrees yCodec bCodec (go r) w 5 ts = some (ts.flatMap hits,bs) ∧
    forest bCodec yCodec (back q) n 5 bs = some ((ts.flatMap hits).map Prod.swap,ts) ∧
    (forest bCodec yCodec (back q) n 5 bs).bind (fun z => writeY z.2) = some w := by
  obtain ⟨bs,e,k⟩ := exchange_all r q (fresh (yCodec.headLeaves w)) n (w:=R5ZZoneYRun.fullHead w)
    (xs:=R5ZStableEntryY.visibleRoots w) u
  exact ⟨bs,e,k,by rw [k];exact inverse f h u⟩
end R5ZStableLineY
