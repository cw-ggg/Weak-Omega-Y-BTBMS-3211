import R5ZFrontPaySourcePhysical
import R5ZFullTowerPacket
import R5ZFullTowerBT
set_option autoImplicit false
set_option maxHeartbeats 3600000
namespace R5ZFrontPaySource
open OmegaY.Normalization.Scale Table
open OmegaY.Expansion.Dynamics (Expr)
open R5Z R5Z.OY R5Z.OY.Projection R5Z.OY.Physical R5Z.Failure R5Z.Failure.FeeStar R5Z.Fee R5Z.Outer
open R5Z.Fee.Pieces R5Z.Fee.Pieces.Forest R5Z.Fee.Pieces.Forest.Relative
open R5Z.Fee.Pieces.Forest.Relative.Boundary Tree Tree.Mixed Positive
open R5ZFrontYReturn (Live Written)
open R5ZFrontRetreat
open OneY.Normalization (push)
variable {A : Table} {x q d m i j n : ℕ} {g h H : Addr} {σ : Atlas}

open R5ZStableScanY (Y bCodec yCodec back)
open R5ZFullReadY (forestY forestB)
open R5ZFullTowerPacket (readBT table read_table)
open R5ZFullTowerBT (inflateHead inflate_head)
open R5ZFullPairRank (headB)
open R5ZTipStruct (resolveTrees)
open R5Z.Cantor R5Z.Cantor.Queries R5Z.Cantor.Queries.LiftRun
open R5ZTipDepth (Port backward)

/-- Actual BT head, inflation, packet read, dictionary traversal, allocation,
    filling and decoding. No output-side permission test. -/
def convert (g : BTBMS.Forest → Option Y) (x : BTBMS.Forest) : Option Y := do
  let J ← inflateHead x
  let ts ← readBT J
  let out ← resolveTrees bCodec yCodec (back g) x (2*J.cols.tail.length+3) ts
  R5ZFullRealY.writeY out.2

/-- The actual edge determines the entire strict record. -/
theorem spine {n : ℕ} (a : A.n = n+3) (h : R5ZFullReadY.Chain A n) : Run A (fun _ => .own 1) := by
  constructor
  intro i l v
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le' l
  have e := h i (by omega)
  apply one_record
  refine ⟨direct_paid e.bit,?_⟩
  intro j g u
  rcases (Nat.lt_succ_iff.mp (Table.lt u)).eq_or_lt with rfl|k
  · exact e.high u
  exact (R5ZFullReadY.before u k).le.trans ((bare_mono _).monotone (by decide : 0 ≤ 1))

structure Settled (w : Expr) (H : Y) : Prop where
  written : Written w H
  pays : Payments w
  ledger : ∀ σ, Fee.Retained (priceBook (code w) (Relative.cost σ (code w))) (code w)
  access : ∀ q n, n+1 < (code w).n → OpenAt (code w) q n
  entries : ∀ P, R5ZFrontYReturn.Entries w P

theorem Run.settled {w : Expr} {H : Y} {f : ℕ → Grant} (a : Written w H) (r : Run (code w) f)
    (t : Step (code w) f) : Settled w H := by
  have s := relative a.input.first
  have o := code_order w
  exact ⟨a,r.payments s o t rfl,r.kept s o,fun _ _ h => r.access s o h,r.entries s o rfl⟩

theorem tower (k : ℕ) : ∃ H w, (∀ g, convert g (headB k true) = some H) ∧
    R5ZFullRealY.render (forestY (k+2)) = some (after (code w) 2) ∧
    R5ZFullReadY.read H = some (forestY (k+2)) ∧ LetterRun.entry (R5ZYLiftPosition.b (k+2)) = [H] ∧ Settled w H := by
  obtain ⟨H,j,_,fin,st,_,re,_,sw⟩ := R5ZFullReadY.roundtrip (n:=k+2) (by omega)
  obtain ⟨w,e,a,l,h⟩ := R5ZFullReadY.chain (by omega : 1 ≤ k+2) j
  have u := (code_n w).trans l
  have r := spine u h
  have t : Step (code w) (fun _ => .own 1) := fun ⦃_⦄ _ _ => le_rfl
  refine ⟨H,w,?_,?_,re,j,Run.settled ⟨e,R5ZFrontGate.of_real fin.1 st⟩ r t⟩
  · intro g
    have i : inflateHead (headB k true) = some (table k) := inflate_head k
    have b : (table k).cols.tail.length = k+2 := R5ZFullTowerPacket.rows_length 0 (k+1)
    rw [convert,i,Option.bind_eq_bind,Option.bind_some,read_table,Option.bind_eq_bind,
      Option.bind_some,b,sw,Option.bind_eq_bind,Option.bind_some]
    exact R5ZFullRealY.write_all (by omega) j
  rw [R5ZFullRealY.rows_all (by omega),after,u,show k+2+3-(2+1)=k+2 by omega]
  congr 1
  apply List.ext_getElem (by simp)
  intro i v _
  simp only [List.length_map,List.length_range] at v
  rw [List.getElem_map,List.getElem_map,List.getElem_range,List.getElem_range'_1,
    show 2+1+i=i+2+1 by omega,r.rows (by omega) (by omega)]
  rfl

theorem success {g : BTBMS.Forest → Option Y} {x : BTBMS.Forest} {H : Y}
    (c : convert g x = some H) : ∃ w, Settled w H := by
  obtain ⟨_,i,_⟩ := Option.bind_eq_some_iff.mp c
  obtain ⟨k,rfl,_⟩ := R5ZFullTowerBT.head_range.mp i
  obtain ⟨_,w,e,_,_,_,h⟩ := tower k
  obtain rfl := Option.some.inj ((e g).symm.trans c)
  exact ⟨w,h⟩

theorem issued {g : BTBMS.Forest → Option Y} {x : BTBMS.Forest} {H : Y}
    (c : convert g x = some H) (p : Port Weak.Word) (q : Port BTBMS.Forest) :
    Frontier.OutY (backward q p) x H := by
  obtain ⟨_,h⟩ := success c
  exact Frontier.paymentsY h.written (h.entries _) h.pays

end R5ZFrontPaySource
