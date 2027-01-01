import R5ZHZYCoreCompile
import R5ZHZYScanBuild
set_option autoImplicit false
set_option maxHeartbeats 3600000
namespace R5ZHZYCore
open OmegaY.PTO.Gap Thin Reduct Function HeadClock HullTriangle BoundedDef
open OneY.PairPTO.ACA Second R5ZHZYTrace R5WLogic R5WDescent R5ZHZYScan
open R5HighFuse (Tables Form All mask)
noncomputable section
variable {U E : Type} {V : ℕ → U → U → Prop} {H : HeadData V} {r : ℕ}
  [LinearOrder E] {C : Events V E} {L : E → Prop}

structure Schedule (H : HeadData V) (C : Events V E) (L : E → Prop) (r : ℕ) where
  block : E → Fin r
  tick : E → O H
  lt : ∀ t e, L t → L e → t < e → atTime (block t) (tick t) < atTime (block e) (tick e)
  read : ∀ {Y : Type} {Δ : Set (Y → U)} (i : Fin r) (e : Y → E) (q : Y → O H),
    Term Δ (C.code ∘ e) → Term Δ (mark ∘ q) →
    Def V Δ (fun y => L (e y) ∧ block (e y) = i ∧ tick (e y) = q y)

namespace Schedule
variable (D : Schedule H C L r)

abbrev name (e : E) := address (D.block e) (D.tick e)
def bits (B : Tab H r) : Bits V := fun t x =>
  ∃ e, C.code e = t ∧ L e ∧ B (D.block e) (D.tick e) x

theorem injective (stamp : Stamped C) : Injective C.code := by
  intro e t h
  rcases lt_trichotomy e t with l|q|l
  · have w := (stamp e t).mpr l
    rw [h] at w
    exact ((stamp t t).mp w).false.elim
  · exact q
  have w := (stamp t e).mpr l
  rw [h] at w
  exact ((stamp t t).mp w).false.elim

theorem bits_at (stamp : Stamped C) (B : Tab H r) (e : E) (h : L e) (x : Old V) :
    D.bits B (C.code e) x ↔ B (D.block e) (D.tick e) x := by
  constructor
  · rintro ⟨t,w,_,b⟩
    obtain rfl := injective stamp w
    exact b
  exact fun p => ⟨_,rfl,h,p⟩

theorem known {B : Tab H r} (d : R5ZHZYTrace.Readable B) :
    Known V {C.code} (fun _ => D.bits B) := by
  intro Y Δ π w i x t v
  let S := fun (z : Y × E) => L z.2 ∧ B (D.block z.2) (D.tick z.2) (x z.1)
  have e : Def V (up Δ C.code) S := by
    let P := fun (j : Fin r) (z : Y × E) => ∃ q,
      (L z.2 ∧ D.block z.2 = j ∧ D.tick z.2 = q) ∧ B j q (x z.1)
    have p (j : Fin r) : Def V (up Δ C.code) (P j) := by
      refine exOrd ?_
      intro Z Θ ρ m q a
      exact (D.read j (Prod.snd ∘ ρ) q (m.term (Term.snd _ _)) a).and
        (d j a (m.term (v.fst _)))
    apply (Def.any H.height p).congr
    intro z
    constructor
    · rintro ⟨_,_,⟨h,rfl,rfl⟩,b⟩
      exact ⟨h,b⟩
    exact fun h => ⟨_,_,⟨h.1,rfl,rfl⟩,h.2⟩
  exact ((Def.eq (Term.snd _ _) (t.fst _)).and e).ex C.cover

abbrev rows (B : Tab H r) := Plan.unpack H C (D.bits B)

theorem visible {B : Tab H r} (d : R5ZHZYTrace.Readable B) : Plan.Visible C (D.rows B) := by
  have t : Term {C.code} C.code := .inl rfl
  have v := Plan.known (H:=H) (C:=C) (Γ:={C.code}) (W:=fun _ => D.bits B) (D.known d)
  exact ⟨v.keep Prod.fst (Map.fst {C.code} mark) Prod.fst Prod.snd (t.fst _) (Term.snd _ _),
    v.take Prod.fst (Map.fst {C.code} old) Prod.fst Prod.snd (t.fst _) (Term.snd _ _)⟩

abbrev oracle (S : Tables V 1 1) : Bits V := fun i x =>
  ∃ e, C.code e = i ∧ S 0 (fun _ => D.name e) x
abbrev unpack (S : Tables V 1 1) := Plan.unpack H C (D.oracle S)
abbrev past (B : Tab H r) (e : E) := pack H (mask (spread B) (D.block e) (vec (D.tick e)))

theorem oracle_at (stamp : Stamped C) (S : Tables V 1 1) (e : E) (x : Old V) :
    D.oracle S (C.code e) x ↔ S 0 (fun _ => D.name e) x := by
  constructor
  · rintro ⟨t,w,b⟩
    obtain rfl := injective stamp w
    exact b
  exact fun p => ⟨_,rfl,p⟩

theorem previous (stamp : Stamped C) (B : Tab H r) {t e : E} (u : L t) (v : L e) (l : t < e) :
    D.unpack (D.past B e) t = D.rows B t := by
  have same : D.oracle (D.past B e) (C.code t) = D.bits B (C.code t) := by
    funext x
    apply propext
    rw [D.oracle_at stamp,D.bits_at stamp B t u]
    exact (packed B _ _ _ _ _).trans (and_iff_right (D.lt _ _ u v l))
  simp only [unpack,rows,Plan.unpack,show ∀ x, D.oracle (D.past B e) (C.code t) x = D.bits B (C.code t) x from congrFun same]
end Schedule
end
end R5ZHZYCore
