import R5ZCheckOuter
import R5GlobalFactor

/-! 普通弱词按 1 独立分根。所有判断和求和只用原生生成词。 -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace R5Z.Roots
open OmegaY.Expansion.Dynamics (GeneratedExpr)
open OmegaY.PTO (rho)
open R5Global (Atom)
open R5ZCheck.Outer (chunks divided)
open Ordinal
open scoped Ordinal
variable {a : GeneratedExpr} {xs : List GeneratedExpr}

abbrev raw (x : GeneratedExpr) : List ℕ := x.val.val

theorem raw_injective : Function.Injective raw := fun _ _ h => Subtype.ext (Subtype.ext h)

theorem chunks_append (h : Atom (raw a)) (v : GeneratedExpr) :
    chunks 1 (raw a ++ raw v) = raw a :: chunks 1 (raw v) := by
  obtain ⟨l,e⟩ := R5Global.first_one (s:=a) h.1
  have k := h.2
  rw [raw,e,List.tail_cons] at k
  rw [raw,e]
  exact divided _ k (or_iff_not_imp_left.mpr (fun b => R5Global.first_one (s:=v) b))

theorem decompose (x : GeneratedExpr) : ∃ xs : List GeneratedExpr,
    xs.map raw = chunks 1 (raw x) ∧ (∀ a ∈ xs, Atom (raw a)) ∧
    xs.Pairwise (fun a b => rho b ≤ rho a) ∧ rho x = (xs.map rho).sum := by
  induction x using (measure (fun x : GeneratedExpr => (raw x).length)).wf.induction with
  | h x ih =>
    by_cases e : raw x = []
    · exact ⟨[],by rw [e];rfl,by simp,.nil,OmegaY.PTO.rho_empty e⟩
    obtain ⟨a,v,h⟩ := R5Global.factor (y:=x) e
    obtain ⟨xs,k,c,g,r⟩ := ih v h.short
    have t : raw x = raw a ++ raw v := h.raw
    refine ⟨a :: xs,by rw [List.map_cons,k,t,chunks_append h.atom],
      List.forall_mem_cons.mpr ⟨h.atom,c⟩,List.pairwise_cons.mpr ⟨?_,g⟩,?_⟩
    · intro b m
      have z : rho b ≤ rho v := by rw [r];exact List.le_sum_of_mem (List.mem_map_of_mem m)
      exact le_of_not_gt fun l => h.small.not_ge ((R5Global.cap_le h.atom (c b m) l).trans z)
    rw [List.map_cons,List.sum_cons,← r,h.rank]

theorem bounded_sum (u : 0 < rho a) (h : ∀ b ∈ xs, rho b ≤ rho a) :
    (xs.map rho).sum < rho a * ω := by
  have t := (mul_one (rho a)).symm.trans_lt ((isNormal_mul_right u).strictMono one_lt_omega0)
  induction xs with
  | nil => exact u.trans t
  | cons b xs ih =>
    rw [List.map_cons,List.sum_cons]
    exact R5Global.cap_principal _ u ((h b (.head _)).trans_lt t) (ih (fun i m => h i (.tail _ m)))

theorem assemble (c : ∀ a ∈ xs, Atom (raw a)) (g : xs.Pairwise (fun a b => rho b ≤ rho a)) :
    ∃ x : GeneratedExpr, xs.flatMap raw = raw x ∧ chunks 1 (raw x) = xs.map raw ∧
      rho x = (xs.map rho).sum := by
  induction xs with
  | nil =>
    let z : GeneratedExpr := ⟨_,(OmegaY.PTO.root 0).property.take 0⟩
    exact ⟨z,rfl,rfl,OmegaY.PTO.rho_empty rfl⟩
  | cons a xs ih =>
    obtain ⟨h,k⟩ := List.forall_mem_cons.mp c
    obtain ⟨m,d⟩ := List.pairwise_cons.mp g
    obtain ⟨v,e,i,r⟩ := ih k d
    obtain ⟨y,p⟩ := R5Global.atom_room (s:=a) h
    have b : rho v < rho y := r.trans_lt ((bounded_sum (R5Global.positive (s:=a) h.1) m).trans_eq p.rank.symm)
    obtain ⟨x,w,f⟩ := p.add b
    change raw x = raw a ++ raw v at w
    exact ⟨x,by rw [List.flatMap_cons,e,w],by rw [w,chunks_append h,i,List.map_cons],
      by rw [f,r,List.map_cons,List.sum_cons]⟩

theorem flatten_chunks (x : GeneratedExpr) : (chunks 1 (raw x)).flatten = raw x := by
  obtain ⟨xs,k,c,g,r⟩ := decompose x
  obtain ⟨y,e,_,s⟩ := assemble c g
  obtain rfl := (typein_inj OmegaY.PTO.Before).mp (s.trans r.symm)
  rw [← k];exact e

theorem chunks_flatMap (c : ∀ a ∈ xs, Atom (raw a)) : chunks 1 (xs.flatMap raw) = xs.map raw := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    obtain ⟨u,k⟩ := List.forall_mem_cons.mp c
    obtain ⟨l,e⟩ := R5Global.first_one (s:=a) u.1
    have p := u.2
    rw [raw,e,List.tail_cons] at p
    have q : xs.flatMap raw = [] ∨ ∃ ys, xs.flatMap raw = 1 :: ys := by
      cases xs with
      | nil => exact .inl rfl
      | cons b ys =>
        obtain ⟨_,t⟩ := R5Global.first_one (s:=b) (k _ (.head _)).1
        rw [List.flatMap_cons,raw,t];exact .inr ⟨_,rfl⟩
    rw [List.flatMap_cons,List.map_cons,raw,e,divided _ p q,ih k]

/-- 已生成的各根可以独立拼接成生成词，当且仅当秩非增。 -/
theorem generated_iff (c : ∀ a ∈ xs, Atom (raw a)) :
    (∃ x : GeneratedExpr, xs.flatMap raw = raw x) ↔ xs.Pairwise (fun a b => rho b ≤ rho a) := by
  refine ⟨?_,fun g => (assemble c g).imp (fun _ h => h.1)⟩
  rintro ⟨x,h⟩
  obtain ⟨ys,j,_,g,_⟩ := decompose x
  rw [← h,chunks_flatMap c] at j
  rwa [← List.map_injective_iff.mpr raw_injective j]
end R5Z.Roots
